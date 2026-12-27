import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33674 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 85770967089180) (lf 909828290939273254) (lf 155659)) (node (lf 35736342749213) (lf 1143997876692238360) (lf 35736342749213) (lf 35736342749213)) (node (lf 99739700883462732043010058) (lf 1008926169741606964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775456473) (lf 5903633720499123699724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 614411) (lf 4832264203) (lf 127557308973160) (lf 614411)) (node (lf 22542605918217) (lf 9150503880653881835548) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531287650685190164) (lf 1116998268757917760) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211535) (lf 1044949472155336716) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 1035940071326973963) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 126450682888232) (lf 12416508055) (lf 12416508055)) (node (lf 193520556818464) (lf 1144050653250650198) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 999913476418420756) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 83568655400984) (lf 1269787) (lf 1269787)) (node (lf 21475368992) (lf 1008918473160097836) (lf 21475368992) (lf 21475368992)) (node (lf 16644907238) (lf 5682263782215928414216) (lf 16644907238) (lf 16644907238)) (node (lf 3506545) (lf 118759068221466) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597587) (lf 1008892084880637963) (lf 101166882308138) (lf 1597587)) (node (lf 123705863954589) (lf 1008892084880736284) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724082885) (lf 102260219117626) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105565) (lf 7305631306099873546252) (lf 2105565) (lf 2105565))) (node (node (lf 918820095555379338) (lf 139647037456436) (lf 1044949476047650886) (lf 918820095555379338)) (node (lf 59926403915789) (lf 9150593952646429409308) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 136347495596104) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 8191048004439824875540) (lf 3522841) (lf 3522841))) (node (node (lf 86321931657363) (lf 126452897726550) (lf 86321931657363) (lf 86321931657363)) (node (lf 136352328261784) (lf 139646433148968) (lf 136352328261784) (lf 136352328261784)) (node (lf 141302345441441) (lf 1071933685383413772) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227975) (lf 936836693489877014) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539877081226) (lf 1143997876691894296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933327044768) (lf 1144034160575987756) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114718415) (lf 972859992011096072) (lf 17114718415) (lf 17114718415)) (node (lf 3219847) (lf 7305658338692754096160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 123151745089547) (lf 114362364067908) (lf 10000375941)) (node (lf 2617548835) (lf 864776894657495068) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 1144016568389894202) (lf 6375989323) (lf 6375989323)) (node (lf 140203773386943) (lf 792727002301153292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302663) (lf 1116994971229945914) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 102258474123304) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253867210) (lf 1117004865827668044) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 936839991890591764) (lf 3277089) (lf 3277089))) (node (node (lf 10671562903) (lf 1035951066443415563) (lf 10671562903) (lf 10671562903)) (node (lf 846779546229620890) (lf 119852807651372) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15570862244) (lf 101166210834470) (lf 15570862244) (lf 15570862244)) (node (lf 3424597) (lf 909828289865531414) (lf 3424597) (lf 3424597))) (node (node (lf 121506572230797) (lf 837753099346460696) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336097181763) (lf 105558888153140) (lf 42336097181763) (lf 42336097181763)) (node (lf 1007699) (lf 936839991085285384) (lf 1007699) (lf 1007699)) (node (lf 702645113813434392) (lf 7305766425083811184672) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 40133852209157) (lf 9328820268) (lf 891820490707484740) (lf 40133852209157)) (node (lf 29140078370853) (lf 9371783744745506291740) (lf 29140078370853) (lf 29140078370853)) (node (lf 123159329751244) (lf 981890277923422272) (lf 123159329751244) (lf 123159329751244)) (node (lf 3260675) (lf 909828289194442764) (lf 3260675) (lf 3260675))) (node (node (lf 14026940553) (lf 1144019867529101376) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 1008908577555300392) (lf 3557187603) (lf 3557187603)) (node (lf 105785658228184424664121374) (lf 1008926169741606996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506477) (lf 114361558532116) (lf 3506477) (lf 3506477))) (node (node (lf 88520954912905) (lf 7084252369413516525592) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117051) (lf 105558888153132) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805189808295) (lf 118760544362566) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 828750302701420570) (lf 3375457) (lf 3375457))) (node (node (lf 2080595991) (lf 1116976278525247512) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 981896874993221684) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147479) (lf 972886380290555912) (lf 8121147479) (lf 8121147479)) (node (lf 918817891967762443) (lf 1044931881579905060) (lf 918817891967762443) (lf 918817891967762443))))) (node (node (node (node (lf 1106053) (lf 837755301926486044) (lf 1044936279760633894) (lf 1106053)) (node (lf 53328528777241) (lf 9371927857734559154200) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758980291) (lf 1035951066443415604) (lf 13758980291) (lf 13758980291)) (node (lf 141303956185273) (lf 936831195260567564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1663115) (lf 5637570571) (lf 1071984267011932264) (lf 1663115)) (node (lf 1333122667058085924) (lf 1035913683047972892) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 52232641372183) (lf 9150566950839874437184) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 828744804740546580) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 5772050443) (lf 1220629) (lf 1220629)) (node (lf 12819259543) (lf 1117004865827602472) (lf 12819259543) (lf 12819259543)) (node (lf 123710025212065) (lf 9371981937213971415130) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 1071975468502990868) (lf 3408193) (lf 3408193))) (node (node (lf 85232590957989897410068490) (lf 1116976278524985368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 123151745450028) (lf 106115691323553) (lf 106115691323553)) (node (lf 1654954) (lf 828743704423596040) (lf 1654954) (lf 1654954)) (node (lf 3424627) (lf 909828290133966874) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 2953117707) (lf 909828291207708714) (lf 1409359877)) (node (lf 106113677893785) (lf 85765396987932) (lf 106113677893785) (lf 106113677893785)) (node (lf 112713566560397) (lf 1035930175722291258) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089087) (lf 792723703766220812) (lf 2089087) (lf 2089087))) (node (node (lf 253963) (lf 102263641669690) (lf 8560289158177139441734) (lf 253963)) (node (lf 1351139264859291660) (lf 3490021416) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12765696389844703002650) (lf 136347495612488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277083) (lf 7231844334202947633172) (lf 3277083) (lf 3277083))) (node (node (lf 85772108734610) (lf 136347495612427) (lf 85772108734610) (lf 85772108734610)) (node (lf 11585104751532957909018) (lf 1144034160575987752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005191840) (lf 114359276576790) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457353) (lf 936838892513165334) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 918817891967991832) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1144050653250650156) (lf 5033730115) (lf 5033730115)) (node (lf 1144045712428351662) (lf 7453178234893030866952) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3441021) (lf 101166882226208) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 136347495235595) (lf 118760544796742) (lf 13221666949)) (node (lf 2886000675) (lf 1008892084880834588) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 1116994970223034426) (lf 14027448523) (lf 14027448523)) (node (lf 1153061708313116862) (lf 972870987395973132) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1695903) (lf 105562176553024) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 5637570600) (lf 12819226791) (lf 12819226791)) (node (lf 999919527894007962) (lf 1117004865827684428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 936842190913880084) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 1144037459983581280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 139646432870444) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616103) (lf 111062486573130) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 1044936278686892054) (lf 3359063) (lf 3359063))) (node (node (lf 121506840682637) (lf 9150422813661565763608) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 1116998268757737524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 679987) (lf 118759068073992) (lf 679987) (lf 679987)) (node (lf 83565568262155) (lf 936857584882204704) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 79790579942186610048679940) (lf 119856096297004) (lf 999906881764573252) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 123159329751184) (lf 1144019866924679232) (lf 123159329751184) (lf 123159329751184)) (node (lf 3514795) (lf 1044936278015803404) (lf 3514795) (lf 3514795))) (node (node (lf 7674638256168252833928) (lf 119852807815179) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 105557948629032) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862863) (lf 1117015860944044116) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 1071957876316946452) (lf 3424565) (lf 3424565))) (node (node (lf 119307280490633) (lf 8043483061248158040088) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117039) (lf 1144019866924613676) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108013067185733798) (lf 122059750285406) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490145) (lf 972865490777276442) (lf 3490145) (lf 3490145))) (node (node (lf 6375596055) (lf 9150503878454858579992) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 1144026463994478644) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114800375) (lf 118761215557640) (lf 17114800375) (lf 17114800375)) (node (lf 83572212531224) (lf 999913477492162596) (lf 83572212531224) (lf 83572212531224))))) (node (node (node (node (lf 1597573) (lf 85770967351324) (lf 8191246172719034187814) (lf 1597573)) (node (lf 53330676293657) (lf 9372062965723380514840) (lf 53330676293657) (lf 53330676293657)) (node (lf 8043708269824413548682) (lf 1144040757645852724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153058410315186360) (lf 7231817308207136849932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 80999653353768227677749252) (lf 119852807651339) (lf 936859786321412164) (lf 80999653353768227677749252)) (node (lf 25841543503907) (lf 1008892084881113116) (lf 25841543503907) (lf 25841543503907)) (node (lf 12618104419007622332438) (lf 9150620994035402981440) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211543) (lf 8191029990041315360788) (lf 3211543) (lf 3211543))) (node (node (lf 29139004497941) (lf 136348502523988) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 123151745450024) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 141302345490641) (lf 9372063005305799114848) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 7305604289999667413014) (lf 3522881) (lf 3522881))) (node (node (lf 120407060603027) (lf 864774695634173976) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557105825) (lf 119852807929900) (lf 106115557105825) (lf 106115557105825)) (node (lf 1957999) (lf 972858892499451912) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 936856484967907354) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 105557411561483) (lf 108864000622662) (lf 2483134469)) (node (lf 123708011454621) (lf 918820090991181852) (lf 123708011454621) (lf 123708011454621)) (node (lf 121509793800333) (lf 8265060181606887161914) (lf 121509793800333) (lf 121509793800333)) (node (lf 14093884496544902398014) (lf 828753600296828940) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 102263641767994) (lf 122060287901790) (lf 1187979)) (node (lf 3154468903) (lf 112155286667304) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350219) (lf 1117012562409111624) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391773) (lf 8191075026037589147668) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1117019159478976552) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913024067) (lf 114359545012250) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 101166882144278) (lf 3342667) (lf 3342667))) (node (node (lf 1279039888305635340) (lf 1008889885857579032) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 102260353220660) (lf 13356277955) (lf 13356277955)) (node (lf 24696963176) (lf 828750301493461000) (lf 24696963176) (lf 24696963176)) (node (lf 3359103) (lf 118759068270624) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 9328558124) (lf 14497218736) (lf 188423)) (node (lf 11476967587) (lf 837755297430192156) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 9371927876426256826426) (lf 13893198023) (lf 13893198023)) (node (lf 17249067201) (lf 882802293383659532) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214731789) (lf 105562445086784) (lf 2214731789) (lf 2214731789)) (node (lf 12886352046) (lf 126450682724392) (lf 12886352046) (lf 12886352046)) (node (lf 15101305037) (lf 9150566957436944203852) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 909823891684802580) (lf 3457321) (lf 3457321))) (node (node (lf 1261021641035644936) (lf 1144040758250029158) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956091) (lf 102260353220652) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798918) (lf 127555160940648) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 8191246163922941165590) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939732) (lf 8043645190834743672856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112163408068740) (lf 5771952180) (lf 112163408068740) (lf 112163408068740)) (node (lf 1728691) (lf 909828288926007304) (lf 1728691) (lf 1728691)) (node (lf 83572212269080) (lf 1044949473497514016) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 684626317392527492) (lf 136347495268363) (lf 118760544862278) (lf 684626317392527492)) (node (lf 10846892702916925472774) (lf 85767678918684) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107603027) (lf 105558888316992) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 8191210129628363997196) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 136348502523976) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1008911876090232872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1144037465621479582) (lf 1008926169741606998) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3359035) (lf 8560172037099036901396) (lf 3359035) (lf 3359035))) (node (node (lf 119309428072601) (lf 9371648634557661675544) (lf 119309428072601) (lf 119309428072601)) (node (lf 140200551866527) (lf 119852807815212) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274569) (lf 5682227753418909384712) (lf 7047274569) (lf 7047274569)) (node (lf 3424615) (lf 7453232287984164061210) (lf 3424615) (lf 3424615))) (node (node (lf 14966595743) (lf 1008889885857841176) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 126450682986548) (lf 57729259987013) (lf 57729259987013)) (node (lf 2089207) (lf 1044953869933412360) (lf 2089207) (lf 2089207)) (node (lf 1116976279532273688) (lf 101166882275366) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1597575) (lf 85767678558219) (lf 1071971071664439334) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 85766739132444) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 59928551710733) (lf 864793388808405050) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007707) (lf 972862191302819852) (lf 1007707) (lf 1007707))) (node (node (lf 112710479093893) (lf 126450682724363) (lf 999917877686157380) (lf 112710479093893)) (node (lf 12550791339) (lf 8486484144393913319452) (lf 12550791339) (lf 12550791339)) (node (lf 136354476007576) (lf 1144026463994478664) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326231) (lf 7305604288900155785236) (lf 3326231) (lf 3326231))) (node (node (lf 46732801187861) (lf 119855827861590) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 119852807929896) (lf 12953526425) (lf 12953526425)) (node (lf 123709890961569) (lf 96766419443724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195205) (lf 792721505414021142) (lf 3195205) (lf 3195205))) (node (node (lf 6862900449933387776138) (lf 981868287690637336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197630113) (lf 139646433148972) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523735087) (lf 792716006916276232) (lf 8523735087) (lf 8523735087)) (node (lf 3473785) (lf 7305649331493499338784) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 5637472267) (lf 122058140155998) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 1008892084880769052) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 990904631520952460) (lf 981886979388637242) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141304358887615) (lf 936839991353720844) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695889) (lf 102260353220619) (lf 1071984268622545000) (lf 1695889)) (node (lf 7449468967) (lf 123151745122344) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066955) (lf 1117019159478976584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 972867689397911572) (lf 3522845) (lf 3522845))) (node (node (lf 84023517438318590189256710) (lf 1117012563684425818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 4832264236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1900740) (lf 118757994176544) (lf 1900740) (lf 1900740)) (node (lf 3490125) (lf 999895884366594070) (lf 3490125) (lf 3490125))) (node (node (lf 88521223397517) (lf 7084387477402337886232) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1116994970222805044) (lf 14161600707) (lf 14161600707)) (node (lf 1007735) (lf 792723703497785352) (lf 1007735) (lf 1007735)) (node (lf 3506559) (lf 114361558630432) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 9060286508) (lf 130856380661870) (lf 1237127)) (node (lf 12013887651) (lf 8043618171436002656284) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 9150620990736868098106) (lf 16040714439) (lf 16040714439)) (node (lf 1157564758855778496) (lf 118759068106764) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 11879456909) (lf 11879456909)) (node (lf 12886352016) (lf 102259413696552) (lf 12886352016) (lf 12886352016)) (node (lf 53332690034775) (lf 9372062994310682837068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 855785094202769428) (lf 3375405) (lf 3375405))) (node (node (lf 119307280507029) (lf 702645107438092312) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216705567) (lf 1116994970222805036) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 14497022075) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 1044949472826425366) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 83568521445400) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 136347495497780) (lf 47834058006599) (lf 47834058006599)) (node (lf 958517) (lf 1071957875511640072) (lf 958517) (lf 958517)) (node (lf 864774700399067160) (lf 101166882258980) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 1138699) (lf 102258474123275) (lf 114362766786634) (lf 1138699)) (node (lf 11745419427) (lf 1116978477548503068) (lf 11745419427) (lf 11745419427)) (node (lf 119860928987282) (lf 1116998268757901376) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244301) (lf 8781541968785162420236) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 112155823800331) (lf 12013707411) (lf 12013707411)) (node (lf 12416606359) (lf 5637734440) (lf 12416606359) (lf 12416606359)) (node (lf 1843297) (lf 1035951066443415638) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 8560181044298291658772) (lf 3506491) (lf 3506491))) (node (node (lf 7969822190145161576596) (lf 864774695634141208) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 139646433034284) (lf 1581121) (lf 1581121)) (node (lf 8121032745) (lf 792710509358055432) (lf 8121032745) (lf 8121032745)) (node (lf 3408241) (lf 7453250302382673575962) (lf 3408241) (lf 3408241))) (node (node (lf 12819095703) (lf 981868287690981400) (lf 12819095703) (lf 12819095703)) (node (lf 1477237857281687620) (lf 123151745466420) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1693419988264583272) (lf 7305577262904345001996) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1143997876691730443) (lf 1044931881714122790) (lf 1143997876691730443) (lf 1143997876691730443)))))) (node (node (node (node (node (lf 286731) (lf 85765396856843) (lf 114361558679590) (lf 286731)) (node (lf 53328528793629) (lf 8265123213309972791320) (lf 53328528793629) (lf 53328528793629)) (node (lf 12175202411205714526218) (lf 1035947767908483124) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136905775456441) (lf 792716007184711692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1155211) (lf 9328721972) (lf 122060287705182) (lf 1155211)) (node (lf 57727112241189) (lf 85767679016988) (lf 57727112241189) (lf 57727112241189)) (node (lf 52232641470535) (lf 1144019866924793920) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244303) (lf 1071971069919608844) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 1117004865827602443) (lf 12013756563) (lf 12013756563)) (node (lf 16577405095) (lf 136347495497768) (lf 16577405095) (lf 16577405095)) (node (lf 23623114784) (lf 9150593986731289870426) (lf 23623114784) (lf 23623114784)) (node (lf 3309887) (lf 1044949472692207636) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 981868287690604568) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421881) (lf 1117004865827602476) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040681643) (lf 5903624711100845686792) (lf 16040681643) (lf 16040681643)) (node (lf 3539313) (lf 1044931880908816410) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597603) (lf 1035913683047514123) (lf 909823893161197610) (lf 1597603)) (node (lf 106113677910169) (lf 1035913683047612444) (lf 106113677910169) (lf 106113677910169)) (node (lf 121510062301387) (lf 102260353335354) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105533) (lf 936836692818788364) (lf 2105533) (lf 2105533))) (node (node (lf 918820095354028164) (lf 139646432870411) (lf 1071971073811923014) (lf 918820095354028164)) (node (lf 1351104630041640972) (lf 9371954881531346681884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232909905995) (lf 139646433132616) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 6125039689778361270292) (lf 3162395) (lf 3162395))) (node (node (lf 86321931657349) (lf 126450683002891) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 1008926169741606952) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 96766956363796) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342663) (lf 972865490508840982) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 837753097467363352) (lf 1286173) (lf 1286173)) (node (lf 9445602263833815416992) (lf 1117015860944044076) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114718383) (lf 8559964864919107715080) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 936839992695898144) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 123154631229480) (lf 118760410579012) (lf 11074117765)) (node (lf 2885984291) (lf 85766739230748) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 981886979388653626) (lf 7449731147) (lf 7449731147)) (node (lf 1153061708850118878) (lf 828755799320117260) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1433735) (lf 1116994970222805003) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 105557411659816) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867162) (lf 1144026463994544204) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 972868788909555732) (lf 3195173) (lf 3195173))) (node (node (lf 711652314142883974) (lf 1117015860944044043) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855786745484361882) (lf 123151745187884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 12349472885) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 114361558548502) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 8043618169236979400728) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692867) (lf 981890277923356724) (lf 46734143692867) (lf 46734143692867)) (node (lf 1007667) (lf 101166882029576) (lf 1007667) (lf 1007667)) (node (lf 702645106632753163) (lf 7453340377673756033056) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 40133852274697) (lf 9060401196) (lf 909834889216999492) (lf 40133852274697)) (node (lf 29139809902597) (lf 864776895194464284) (lf 29139809902597) (lf 29139809902597)) (node (lf 1008921229322190992) (lf 1008911876090298432) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 114361558466572) (lf 3293443) (lf 3293443))) (node (node (lf 11879587985) (lf 1144019866924613643) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 1035930175722176552) (lf 1532083) (lf 1532083)) (node (lf 123710025195727) (lf 1035947767908483156) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 118759605043220) (lf 3522861) (lf 3522861))) (node (node (lf 101715631349909) (lf 702645109585575960) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575599) (lf 981890277923356716) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365787996358) (lf 114362766237770) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3408225) (lf 7231844337501482516506) (lf 3408225) (lf 3408225))) (node (node (lf 4228112411) (lf 1143997876692123672) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1008918473160097844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800679) (lf 8191246156226359771144) (lf 8523800679) (lf 8523800679)) (node (lf 83568521052167) (lf 891813892295540772) (lf 83568521052167) (lf 83568521052167))))) (node (node (node (node (lf 1138821) (lf 864776894657298443) (lf 1071957877524906022) (lf 1138821)) (node (lf 35736342732817) (lf 9150593950447406153752) (lf 35736342732817) (lf 35736342732817)) (node (lf 14698520779) (lf 1117015860944044084) (lf 14698520779) (lf 14698520779)) (node (lf 141303956054201) (lf 6272586616372495335436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1155085) (lf 9328820276) (lf 8191237178713918963774) (lf 1155085)) (node (lf 1333122667058085896) (lf 1116978477548601372) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 65426780905495) (lf 9371927879724791709760) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195157) (lf 7305586274501646270484) (lf 3195157) (lf 3195157))) (node (node (lf 29138736029715) (lf 119852807913483) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577454231) (lf 1144026463994478632) (lf 16577454231) (lf 16577454231)) (node (lf 123710025179345) (lf 9372063002007264231514) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 8560289130689348747284) (lf 3440961) (lf 3440961))) (node (node (lf 102815008792731) (lf 1143997876691861528) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744801) (lf 126450682986540) (lf 141300197744801) (lf 141300197744801)) (node (lf 893005) (lf 7305577260705321746440) (lf 893005) (lf 893005)) (node (lf 3506547) (lf 114361558581274) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483101701) (lf 9328492584) (lf 114361558712362) (lf 2483101701)) (node (lf 123705863938201) (lf 837755296490553372) (lf 123705863938201) (lf 123705863938201)) (node (lf 121510062301381) (lf 1116994970222919738) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438225983) (lf 936838891842076684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385035) (lf 102259413696523) (lf 8781650087062056714310) (lf 385035)) (node (lf 11068532857727317475340) (lf 102258474057768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696389844702937114) (lf 139646433149000) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293467) (lf 7305631310497920057364) (lf 3293467) (lf 3293467))) (node (node (lf 83572884127876) (lf 139647037456470) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957843482) (lf 1035951066443415592) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9445746397716005126304) (lf 765696607303057434) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162443) (lf 828753600967917590) (lf 3162443) (lf 3162443))) (node (node (lf 18143888187405) (lf 83568521281560) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644342851) (lf 102259413696564) (lf 6644342851) (lf 6644342851)) (node (lf 202317522370664) (lf 936833394015420424) (lf 202317522370664) (lf 202317522370664)) (node (lf 3473789) (lf 882802294725836832) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 139647037456424) (lf 999907980739330118) (lf 13221798021)) (node (lf 3422871587) (lf 1035913683047710748) (lf 3422871587) (lf 3422871587)) (node (lf 14027448519) (lf 8265123232001670463546) (lf 14027448519) (lf 14027448519)) (node (lf 1148553160883421374) (lf 8191120057635816423436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1695919) (lf 918839882200645643) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 5771788328) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 1144026463994560588) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 8191120062033862934548) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 1117019160485757030) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565801365660) (lf 102259413696556) (lf 105565801365660) (lf 105565801365660)) (node (lf 57731273252903) (lf 13960085627) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7305766419586253045782) (lf 3408215) (lf 3408215))) (node (node (lf 103914386137229) (lf 9371783742546483036184) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953832472922519257092) (lf 1144019866924613684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 111830139851395718072385586) (lf 1044931879700856840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 83571943768088) (lf 8191246169420499304480) (lf 83571943768088) (lf 83571943768088)))) (node (node (node (lf 79791760533807327459983364) (lf 123151745122315) (lf 1044942878038360132) (lf 79791760533807327459983364)) (node (lf 25841275035683) (lf 9150449837458353291292) (lf 25841275035683) (lf 25841275035683)) (node (lf 123159329734800) (lf 918839882871832640) (lf 123159329734800) (lf 123159329734800)) (node (lf 3383707) (lf 7305766414088694906892) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 119856096297032) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 105558753935400) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862815) (lf 1144037459110920276) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473717) (lf 936856484565254164) (lf 3473717) (lf 3473717))) (node (node (lf 119309428007061) (lf 8264843990133075312664) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819325103) (lf 112155286896684) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720617126) (lf 127557308473448) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 7453223280784909303834) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 9371864807339775852568) (lf 10805829787) (lf 10805829787)) (node (lf 126457193447558) (lf 5772050484) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130791) (lf 999913475613114376) (lf 16712130791) (lf 16712130791)) (node (lf 83571944112152) (lf 1044949473765949476) (lf 83571944112152) (lf 83571944112152))))) (node (node (node (node (lf 1138823) (lf 85767544340491) (lf 118761215803430) (lf 1138823)) (node (lf 53330676293649) (lf 85764860084252) (lf 53330676293649) (lf 53330676293649)) (node (lf 1679437) (lf 1144050653250650164) (lf 1679437) (lf 1679437)) (node (lf 1153058410315055288) (lf 7305604284502109274124) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81000833945388945089052676) (lf 119856096297012) (lf 118761216049220) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1116978477548617756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 136904298930329) (lf 9372062987713613070400) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 8559964871516177481748) (lf 3227927) (lf 3227927))) (node (node (lf 46731190542357) (lf 136347495596043) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 126450682986536) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025113761) (lf 9372063008604333998182) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 7453178242589612261398) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 83567715909656) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288670369) (lf 123151745466412) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735143) (lf 8191020976244990836744) (lf 8523735143) (lf 8523735143)) (node (lf 3408249) (lf 8191264180520473935898) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 9060286504) (lf 111063023878218) (lf 4630618117)) (node (lf 123708011454617) (lf 85767544471580) (lf 123708011454617) (lf 123708011454617)) (node (lf 990906280989769924) (lf 9150503897146556252218) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 14093884496544365527102) (lf 7231871351402665394188) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187975) (lf 102260219002891) (lf 127557846040680) (lf 1187975)) (node (lf 4228243499) (lf 5637505064) (lf 4228243499) (lf 4228243499)) (node (lf 122610379350171) (lf 1144034160575987784) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 8560009907512451268628) (lf 3440925) (lf 3440925))) (node (node (lf 47830433718291) (lf 1035947770123173978) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916399648939) (lf 1144040757645852712) (lf 103916399648939) (lf 103916399648939)) (node (lf 6913024035) (lf 96767761621024) (lf 6913024035) (lf 6913024035)) (node (lf 3391821) (lf 882802294054748182) (lf 3391821) (lf 3391821))) (node (node (lf 1279038238836817932) (lf 1035911484024455192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 981886979388424244) (lf 13624713411) (lf 13624713411)) (node (lf 24696946792) (lf 7305631303900850290696) (lf 24696946792) (lf 24696946792)) (node (lf 3383707) (lf 1044931881311469600) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 102258474057739) (lf 127557308907624) (lf 319495)) (node (lf 12013838499) (lf 7527109337371195686940) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 8486511182484352008250) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 891809492638416908) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 105562176667712) (lf 2214731785) (lf 2214731785)) (node (lf 11879694480) (lf 136347495333928) (lf 11879694480) (lf 11879694480)) (node (lf 15101304989) (lf 9150593979034708475980) (lf 15101304989) (lf 15101304989)) (node (lf 3522857) (lf 114361021661204) (lf 3522857) (lf 3522857))) (node (node (lf 1261025489527685128) (lf 1144040757645852683) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956079) (lf 981886979388424236) (lf 69823350956079) (lf 69823350956079)) (node (lf 108203214782563847118798886) (lf 108864000188486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 936859783234404374) (lf 3391835) (lf 3391835))) (node (node (lf 8117414157133615939724) (lf 8486367048604578218008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 119852807815220) (lf 1630279) (lf 1630279)) (node (lf 16510501042) (lf 114361558433800) (lf 16510501042) (lf 16510501042)) (node (lf 837753097467133959) (lf 999917875270238240) (lf 837753097467133959) (lf 837753097467133959)))) (node (node (node (lf 79174032212100) (lf 136348770959404) (lf 999907981276201030) (lf 79174032212100)) (node (lf 88859811084653856798556166) (lf 981870486714122268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 981890277923520576) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681))) (node (node (lf 5570224147) (lf 139647037456456) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461588500) (lf 1116998268757737512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9371954918371161129118) (lf 1035947767908483158) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391803) (lf 936857584076898324) (lf 3391803) (lf 3391803))) (node (node (lf 119309428007049) (lf 83565836828696) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325167) (lf 123151745351724) (lf 17114325167) (lf 17114325167)) (node (lf 7047274537) (lf 5903588682303826657288) (lf 7047274537) (lf 7047274537)) (node (lf 3457383) (lf 792727003240677402) (lf 3457383) (lf 3457383))) (node (node (lf 10671579287) (lf 1035911484024717336) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 136347495596084) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 1071975467697684488) (lf 2023655) (lf 2023655)) (node (lf 1116976278524854283) (lf 891809494383247398) (lf 1116976278524854283) (lf 1116976278524854283))))) (node (node (node (node (lf 1335435) (lf 85771235803164) (lf 999917875672891430) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 85767544438812) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495254455082893380) (lf 8043645209526441345082) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1007675) (lf 792721504742932492) (lf 1007675) (lf 1007675))) (node (node (lf 702640716170477700) (lf 136348502523956) (lf 1044953873959944260) (lf 702640716170477700)) (node (lf 12550758563) (lf 9150566931048665137180) (lf 12550758563) (lf 12550758563)) (node (lf 16644776088) (lf 119852807913544) (lf 16644776088) (lf 16644776088)) (node (lf 3408153) (lf 7453178241490100633620) (lf 3408153) (lf 3408153))) (node (node (lf 46732801122309) (lf 119852807929867) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711688377) (lf 123151745466408) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 96766419492876) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227973) (lf 828750302432985110) (lf 3227973) (lf 3227973))) (node (node (lf 8043492070650799079562) (lf 1008889885857513496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7121298999747529801888) (lf 1008926169741606956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114718439) (lf 828744803935240200) (lf 17114718439) (lf 17114718439)) (node (lf 3506553) (lf 936838893184253984) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 9060401192) (lf 127555698294888) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 1035913683047645212) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 990906280989720716) (lf 1008908577555513402) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141304358756543) (lf 8191102043237306908684) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1302667) (lf 981886979388424203) (lf 8781695136252470034526) (lf 1302667)) (node (lf 7449600047) (lf 126450682658856) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066907) (lf 1144040757645852744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 8191093040436098662420) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044749778950) (lf 1144034160575987719) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 855787295844221098) (lf 112155286732844) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1900708) (lf 96768030056484) (lf 1900708) (lf 1900708)) (node (lf 3539277) (lf 1044931880640380950) (lf 3539277) (lf 3539277))) (node (node (lf 86322065875085) (lf 837753098406936600) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1144016568389681204) (lf 14161633475) (lf 14161633475)) (node (lf 974947) (lf 8560027915313891016712) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 118759605141536) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 9328721964) (lf 909831590682116158) (lf 1368199)) (node (lf 801734203301724323) (lf 8264979100320919928860) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 16040845519) (lf 9372062984415078187066) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 999895883695505420) (lf 3162371) (lf 3162371))) (node (node (lf 14026940557) (lf 1035933474257109003) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 102260219002920) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 119852807929940) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 882806691967041556) (lf 3391789) (lf 3391789))) (node (node (lf 119307817394327) (lf 702645107706527768) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732417495893935505438) (lf 105557948629036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805324288199) (lf 114362363633732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 999917874599149590) (lf 3539291) (lf 3539291))) (node (node (lf 2214846487) (lf 981868287690866712) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 139646433034292) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023543) (lf 936856483759947784) (lf 2023543) (lf 2023543)) (node (lf 83571943997464) (lf 891809494249029668) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 106507) (lf 102263909990452) (lf 1044946176573243466) (lf 106507)) (node (lf 15503515811) (lf 1144000075715379228) (lf 15503515811) (lf 15503515811)) (node (lf 1531287650685304900) (lf 1144019866924777536) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260685) (lf 972888579582279692) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 112155958018059) (lf 14161191059) (lf 14161191059)) (node (lf 12819308711) (lf 5771952168) (lf 12819308711) (lf 12819308711)) (node (lf 23623114846) (lf 1117015860944044118) (lf 23623114846) (lf 23623114846)) (node (lf 3522875) (lf 936859783100186644) (lf 3522875) (lf 3522875))) (node (node (lf 7969822186296669536392) (lf 83567715876888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 21475369022) (lf 112155823800364) (lf 21475369022) (lf 21475369022)) (node (lf 7047028777) (lf 828739306377019400) (lf 7047028777) (lf 7047028777)) (node (lf 3441009) (lf 936842191316533274) (lf 3441009) (lf 3441009))) (node (node (lf 14966579351) (lf 1008889885857857560) (lf 14966579351) (lf 14966579351)) (node (lf 1477237857281687560) (lf 126450683002932) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 206716307161204) (lf 936830095748923404) (lf 206716307161204) (lf 206716307161204)) (node (lf 85764591550475) (lf 855785095410728998) (lf 85764591550475) (lf 85764591550475)))))) (node (node (node (node (node (lf 548883) (lf 85771235524636) (lf 118759605190694) (lf 548883)) (node (lf 53330676293663) (lf 8486484142194890063896) (lf 53330676293663) (lf 53330676293663)) (node (lf 12175256455500754599946) (lf 1117012562409111604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775325369) (lf 828744804203675660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269899) (lf 112155286732811) (lf 127557845844072) (lf 1269899)) (node (lf 57727112241161) (lf 981870486714220572) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 8265123235300205346880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 8781695091172493295628) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 1144026463994478599) (lf 14161240211) (lf 14161240211)) (node (lf 16577405079) (lf 139646433034280) (lf 16577405079) (lf 16577405079)) (node (lf 123710025212121) (lf 9371954915616207143002) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 999917874464931860) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1008889885857480728) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 5772050476) (lf 106115691389105) (lf 106115691389105)) (node (lf 1949898) (lf 6124985639985762959368) (lf 1949898) (lf 1949898)) (node (lf 3359091) (lf 882806692369694746) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 118759068352554) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 1116978477548240924) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082829) (lf 981886979388538938) (lf 114912724082829) (lf 114912724082829)) (node (lf 1810621) (lf 972865489837752332) (lf 1810621) (lf 1810621))) (node (node (lf 139275) (lf 864793392096739386) (lf 999917877820375110) (lf 139275)) (node (lf 1351139264859291684) (lf 9150620974244193681436) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 52232909840411) (lf 119852807929928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 792721505279803412) (lf 3195163) (lf 3195163))) (node (node (lf 702645114753925252) (lf 126453166162006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638576050203) (lf 1035947767908483112) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005191888) (lf 118757188919316) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408201) (lf 8560009908611962896406) (lf 3408201) (lf 3408201))) (node (node (lf 18143888236565) (lf 864774695634239512) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1144037459110920236) (lf 1597507) (lf 1597507)) (node (lf 140203773452495) (lf 5903651732698609958920) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391869) (lf 8191102054232423186464) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 126450682626059) (lf 999906881227702340) (lf 13221601413)) (node (lf 3422855203) (lf 85767544537116) (lf 3422855203) (lf 3422855203)) (node (lf 6375989319) (lf 1008908577555529786) (lf 6375989319) (lf 6375989319)) (node (lf 1153061708850118846) (lf 7305676342096147333132) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1695879) (lf 1144016568994218042) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 4832264232) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253801626) (lf 981896874993303628) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162407) (lf 8191102047635353419796) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 1144037459715145824) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 126450682724396) (lf 12953559227) (lf 12953559227)) (node (lf 57731273482311) (lf 12349472891) (lf 57731273482311) (lf 57731273482311)) (node (lf 3490133) (lf 118759605059606) (lf 3490133) (lf 3490133))) (node (node (lf 103914654638229) (lf 8264979098121896673304) (lf 103914654638229) (lf 103914654638229)) (node (lf 46734412161093) (lf 1008911876090232884) (lf 46734412161093) (lf 46734412161093)) (node (lf 811091) (lf 891809492369981448) (lf 811091) (lf 811091)) (node (lf 702645114081869848) (lf 7305793446681575456800) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 40134926016521) (lf 5771722763) (lf 114362364133444) (lf 40134926016521)) (node (lf 10773096719422698307588) (lf 864776895999770652) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912791199888) (lf 1035933474257174592) (lf 114912791199888) (lf 114912791199888)) (node (lf 3449251) (lf 118759604977676) (lf 3449251) (lf 3449251))) (node (node (lf 14027071633) (lf 9060384840) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 1116994970222805032) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 1117012562409111636) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375413) (lf 999900282278887444) (lf 3375413) (lf 3375413))) (node (node (lf 119307817394325) (lf 702645110390882328) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575583) (lf 1008911876090232876) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365787996326) (lf 114362766286922) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440993) (lf 7305631313796454940698) (lf 3440993) (lf 3440993))) (node (node (lf 6375596059) (lf 918817892505059352) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1035940071326974004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800663) (lf 8560181037701221892104) (lf 8523800663) (lf 8523800663)) (node (lf 83571944095768) (lf 114361558663204) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 1204357) (lf 85770967253020) (lf 8191210143922015158310) (lf 1204357)) (node (lf 53328528777233) (lf 9371954879332323426328) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698537163) (lf 1144037459110920244) (lf 14698537163) (lf 14698537163)) (node (lf 136904835801273) (lf 792718206208000012) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 42333143965709) (lf 9060401204) (lf 936857587298123844) (lf 42333143965709)) (node (lf 1333122667058069512) (lf 1144000075715477532) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12618104422856248672326) (lf 9150593972437638709312) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227925) (lf 936831195797438484) (lf 3227925) (lf 3227925))) (node (node (lf 29139004465171) (lf 126452897726548) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096216887446) (lf 5772050472) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 141302345490649) (lf 9150621011627589025888) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473729) (lf 6272586621870053474326) (lf 3473729) (lf 3473729))) (node (node (lf 120407194837147) (lf 83566373732376) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171377) (lf 136347495596076) (lf 106115557171377) (lf 106115557171377)) (node (lf 892973) (lf 7453151213295266594824) (lf 892973) (lf 892973)) (node (lf 3539315) (lf 999900282681540634) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 3489988619) (lf 999900283755282474) (lf 4630585349)) (node (lf 106113677893777) (lf 864776894657429532) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912724033677) (lf 1144016568389795898) (lf 114912724033677) (lf 114912724033677)) (node (lf 14093884496544902529118) (lf 8560027917512914272268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 385055) (lf 102263910105146) (lf 999913480042299466) (lf 385055)) (node (lf 1351139264859242508) (lf 105557411594280) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12765696388194831515674) (lf 1008926169741606984) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326235) (lf 936836693355659284) (lf 3326235) (lf 3326235))) (node (node (lf 85771907383428) (lf 139646433148939) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104749883086422042) (lf 1117015860944044072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9445746397715736690848) (lf 909811794976522266) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195211) (lf 936839992024809494) (lf 3195211) (lf 3195211))) (node (node (lf 10477894764999764770828) (lf 83568655499288) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 918836583665713204) (lf 5033746499) (lf 5033746499)) (node (lf 202317522370664) (lf 6125039683181291503624) (lf 202317522370664) (lf 202317522370664)) (node (lf 3506557) (lf 891809493980594208) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 139646432772107) (lf 1044943977013116998) (lf 1105927)) (node (lf 6644097059) (lf 1116978477548339228) (lf 6644097059) (lf 6644097059)) (node (lf 14966989007) (lf 8486484160886587736122) (lf 14966989007) (lf 14966989007)) (node (lf 17249067257) (lf 8560054939110678544396) (lf 17249067257) (lf 17249067257))) (node (node (lf 7600842271574581133446) (lf 105562176651328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 119852807651368) (lf 16040583343) (lf 16040583343)) (node (lf 14832853197) (lf 8265123241897275113548) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 101166882127892) (lf 3408169) (lf 3408169))) (node (node (lf 18143619751945) (lf 1117019159478976523) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 918836583665713196) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 14496956533) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 936856484699471894) (lf 3424599) (lf 3424599))) (node (node (lf 6936696433977169445004) (lf 864774696171208728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13758931139) (lf 112155286896692) (lf 13758931139) (lf 13758931139)) (node (lf 2023635) (lf 882806691161735176) (lf 2023635) (lf 2023635)) (node (lf 83565836697611) (lf 936859783905493024) (lf 83565836697611) (lf 83565836697611)))) (node (node (node (lf 79791760605864921497911300) (lf 126450682658827) (lf 909835988728627270) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 918820090991411228) (lf 56627600613411) (lf 56627600613411)) (node (lf 1728595) (lf 9150503900445091135552) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7453340366678639755276) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 123154362794056) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703204) (lf 105558888153128) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1144037465621479630) (lf 1117019159478976596) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506485) (lf 972885281584218132) (lf 3506485) (lf 3506485))) (node (node (lf 101715631349897) (lf 8486204919017992585240) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325087) (lf 5637734444) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 122060287156318) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 6272640667264605274138) (lf 3539297) (lf 3539297))) (node (node (lf 10805829783) (lf 83568655761432) (lf 10805829783) (lf 10805829783)) (node (lf 126457663250566) (lf 119852807913524) (lf 126457663250566) (lf 126457663250566)) (node (lf 2040055) (lf 1044949471886901256) (lf 2040055) (lf 2040055)) (node (lf 981868287690473483) (lf 999917875538673700) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 1204359) (lf 85771235786780) (lf 999913477626380326) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 85765396955164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 59928551710789) (lf 864793387868880954) (lf 59928551710789) (lf 59928551710789)) (node (lf 1121531562716496056) (lf 7453178237092054122508) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 112709673787525) (lf 123154631229492) (lf 999913479639646276) (lf 112709673787525)) (node (lf 10994520702000933650442) (lf 1144000075715493916) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16644833497) (lf 112155958018120) (lf 16644833497) (lf 16644833497)) (node (lf 3277079) (lf 828747003763834900) (lf 3277079) (lf 3277079))) (node (node (lf 29138736029701) (lf 139647037456468) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107989974287171734) (lf 136347495596072) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 141302345490593) (lf 747674511809495052) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359043) (lf 936833394954944534) (lf 3359043) (lf 3359043))) (node (node (lf 120409073901723) (lf 918817891967926296) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 126450683002924) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927727) (lf 8559955857719852957704) (lf 7449927727) (lf 7449927727)) (node (lf 3424633) (lf 1044949473094860826) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 112155286634507) (lf 13960151216) (lf 2483200005)) (node (lf 7084274890716363292816) (lf 85767678689308) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 936861435992506508) (lf 9371864826031473524794) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141304358953199) (lf 7305658327697637818380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302673) (lf 102263910203450) (lf 130856380924014) (lf 1302673)) (node (lf 7449468971) (lf 5771722792) (lf 7449468971) (lf 7449468971)) (node (lf 121510733439179) (lf 1035951066443415624) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473693) (lf 792723704303091732) (lf 3473693) (lf 3473693))) (node (node (lf 47830836387863) (lf 1035947767908483083) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399583387) (lf 1144050653250650152) (lf 103916399583387) (lf 103916399583387)) (node (lf 1594330349826490402) (lf 96767761670176) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3440973) (lf 114361021677590) (lf 3440973) (lf 3440973))) (node (node (lf 1279039888305586188) (lf 1116976278525083672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1008908577555300404) (lf 14161584323) (lf 14161584323)) (node (lf 958547) (lf 972865489569316872) (lf 958547) (lf 958547)) (node (lf 3408255) (lf 882806692772347936) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 105557411594251) (lf 122060287639646) (lf 581639)) (node (lf 11476983971) (lf 837755298235498524) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 9150593969139103825978) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 909823891147931660) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731940489) (lf 105558888153099) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 139646432870440) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832738461) (lf 9371954907919625748556) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 118759068172308) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527668744) (lf 1144050653854679160) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823350956063) (lf 1008908577555300396) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118569510) (lf 13960151157) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440987) (lf 118761215672342) (lf 3440987) (lf 3440987))) (node (node (lf 8117414155484147122316) (lf 9150449835259330035736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47833655337027) (lf 123151745351732) (lf 47833655337027) (lf 47833655337027)) (node (lf 991349) (lf 118759604944904) (lf 991349) (lf 991349)) (node (lf 837753102634795032) (lf 792724804888477732) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 83572078723204) (lf 139647037456428) (lf 1044943977549987910) (lf 83572078723204)) (node (lf 10847144904496058220550) (lf 1008892084880998428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698569923) (lf 1008911876090396736) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 936857583540027404) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 139646433034251) (lf 10134659219) (lf 10134659219)) (node (lf 12819308723) (lf 1144019866924613672) (lf 12819308723) (lf 12819308723)) (node (lf 1144037465621381278) (lf 1117012562409111638) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440955) (lf 972886381095862292) (lf 3440955) (lf 3440955))) (node (node (lf 6789122479188201341064) (lf 83566373699608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 126450682888236) (lf 17114325151) (lf 17114325151)) (node (lf 57731273269289) (lf 6051162634893771505672) (lf 57731273269289) (lf 57731273269289)) (node (lf 3285391) (lf 828755800259641370) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 1116976278525345816) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 139646433132596) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 792714907673067532) (lf 2039929) (lf 2039929)) (node (lf 1116976279800709144) (lf 114361021808678) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 1597579) (lf 981870486713761803) (lf 8560289140584953397286) (lf 1597579)) (node (lf 88521357631641) (lf 85767678656540) (lf 88521357631641) (lf 88521357631641)) (node (lf 1495254455082893324) (lf 9150449853951027707962) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1007725) (lf 828750301761896460) (lf 1007725) (lf 1007725))) (node (node (lf 7526974222789667537028) (lf 136347495333899) (lf 118761216065606) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 9371927859933582409756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 136354476007576) (lf 123151745450056) (lf 136354476007576) (lf 136354476007576)) (node (lf 3424537) (lf 936833394820726804) (lf 3424537) (lf 3424537))) (node (node (lf 83417800140907063963435012) (lf 123154362794070) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 126450683002920) (lf 16711622809) (lf 16711622809)) (node (lf 141302345441489) (lf 114358605537292) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162439) (lf 7231844335302459260950) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539944263818) (lf 1035911484024389656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602264933595545776) (lf 1035947767908483116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911055) (lf 7305586267904576503816) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 792724804620042272) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 119855827861544) (lf 130854233178222) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1116978477548273692) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1695823) (lf 1035930175722389562) (lf 1695823) (lf 1695823)) (node (lf 140204310388959) (lf 8560036924712169029644) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433739) (lf 1008908580172857402) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 136347495268392) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 1144050653250650184) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 792724803814735892) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 1144034161180262490) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 5637570604) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15570862244) (lf 96768030105636) (lf 15570862244) (lf 15570862244)) (node (lf 3375445) (lf 882806692101259286) (lf 3375445) (lf 3375445))) (node (node (lf 103914386186389) (lf 7527109335172172431384) (lf 103914386186389) (lf 103914386186389)) (node (lf 945866985711370435) (lf 105557948629044) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 974931) (lf 792724803009429512) (lf 974931) (lf 974931)) (node (lf 126452897726475) (lf 999900283084193824) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1630343) (lf 112155286667275) (lf 114361961480254) (lf 1630343)) (node (lf 1351717) (lf 8486340029205837201436) (lf 1351717) (lf 1351717)) (node (lf 123709085573325) (lf 105558754000960) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 1044931879969292300) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 1116998269764829248) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 102260353220648) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701911) (lf 136347495612500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 891813891221798932) (lf 3440941) (lf 3440941))) (node (node (lf 119307280507017) (lf 702645108243398680) (lf 119307280507017) (lf 119307280507017)) (node (lf 11732696719070832476190) (lf 918839882200645676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 128108608413863) (lf 114362497802310) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 8560289131788860375062) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1008889885857742872) (lf 4228128799) (lf 4228128799)) (node (lf 47834057990211) (lf 112155823800372) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523817079) (lf 972885280778911752) (lf 8523817079) (lf 8523817079)) (node (lf 83567715745803) (lf 114361021792292) (lf 83567715745803) (lf 83567715745803)))) (node (node (node (lf 221195) (lf 105557411659787) (lf 14497218744) (lf 221195)) (node (lf 15503581351) (lf 8043699236229295472668) (lf 15503581351) (lf 15503581351)) (node (lf 1531287650685304852) (lf 981890277923536960) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3326221) (lf 8560199054298754662412) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 981896874993221643) (lf 10403111059) (lf 10403111059)) (node (lf 12819308695) (lf 119852807815208) (lf 12819308695) (lf 12819308695)) (node (lf 193520556818464) (lf 1117019159478976598) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162431) (lf 8191264177221939052564) (lf 3162431) (lf 3162431))) (node (node (lf 7969822190145161576584) (lf 918817891967893528) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028256) (lf 112155958018092) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500509225) (lf 936825697433911304) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457393) (lf 909823892087455770) (lf 3457393) (lf 3457393))) (node (node (lf 14966841503) (lf 1035911484024733720) (lf 14966841503) (lf 14966841503)) (node (lf 1477237857281671176) (lf 136347495612468) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 206716307144808) (lf 972858892767887372) (lf 206716307144808) (lf 206716307144808)) (node (lf 85764859985931) (lf 882806693175001126) (lf 85764859985931) (lf 85764859985931)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490422283) (lf 999900283486847014) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 9150566928849641881624) (lf 35736342732825) (lf 35736342732825)) (node (lf 13893214411) (lf 1144034160575987764) (lf 13893214411) (lf 13893214411)) (node (lf 141303956185305) (lf 7010438364923710062604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1400971) (lf 9060384820) (lf 1044957171689521246) (lf 1400971)) (node (lf 57727112224777) (lf 1008892084881096732) (lf 57727112224777) (lf 57727112224777)) (node (lf 65427317907527) (lf 8486484164185122619456) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 792716007721582612) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 9060401236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259559) (lf 1008918473160097832) (lf 12819259559) (lf 12819259559)) (node (lf 123710025212113) (lf 9150621008329054142554) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 1044953870738718740) (lf 3375425) (lf 3375425))) (node (node (lf 85232590831888008332066826) (lf 1035911484024356888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 119852807913516) (lf 106115691389089) (lf 106115691389089)) (node (lf 1949866) (lf 792714907404632072) (lf 1949866) (lf 1949866)) (node (lf 3391859) (lf 891813891624452122) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 1144000076319801372) (lf 1044931881982558250) (lf 872488965)) (node (lf 88521223381137) (lf 1144000075715117084) (lf 88521223381137) (lf 88521223381137)) (node (lf 121509793849541) (lf 1008908577555415098) (lf 121509793849541) (lf 121509793849541)) (node (lf 17181671612) (lf 6125057699778824273932) (lf 17181671612) (lf 17181671612))) (node (node (lf 385041) (lf 864793387331960843) (lf 1044953874094161990) (lf 385041)) (node (lf 11068532857727317475340) (lf 9372062967922403770396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696389844703002698) (lf 126450683002952) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315))) (node (node (lf 702645114753925252) (lf 136348502523990) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957909034) (lf 1117012562409111592) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8302034753247350751392) (lf 720658412006014998) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424585) (lf 828752501456273430) (lf 3424585) (lf 3424585))) (node (node (lf 18143888236557) (lf 83567715975192) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1117019159478976556) (lf 4765294659) (lf 4765294659)) (node (lf 140203773452463) (lf 828747002958528520) (lf 140203773452463) (lf 140203773452463)) (node (lf 3416479) (lf 8191120068630932701216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 114362498285638) (lf 11074183301)) (node (lf 6644080675) (lf 981870486713958428) (lf 6644080675) (lf 6644080675)) (node (lf 7449862223) (lf 1035930175722405946) (lf 7449862223) (lf 7449862223)) (node (lf 1153061708849987774) (lf 7453250294686092181516) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1433759) (lf 1144016568389681163) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 112155286732840) (lf 16040452267) (lf 16040452267)) (node (lf 990912328639266970) (lf 1008918473160179788) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211559) (lf 828755799856988180) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 1144037459110920203) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107357) (lf 136347495333932) (lf 12685107357) (lf 12685107357)) (node (lf 61029942616135) (lf 108863463317574) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 999900282413105174) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638221) (lf 8486340027006813945880) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734143692805) (lf 1035933474257109044) (lf 46734143692805) (lf 46734143692805)) (node (lf 811059) (lf 114361021562888) (lf 811059) (lf 811059)) (node (lf 83571943735320) (lf 936856485370560544) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 40134926082057) (lf 119852807585803) (lf 118760410644548) (lf 40134926082057)) (node (lf 11074289796) (lf 864776896133988380) (lf 11074289796) (lf 11074289796)) (node (lf 1008921229322190992) (lf 1116998268757803072) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3482023) (lf 999900281742016524) (lf 3482023) (lf 3482023))) (node (node (lf 14027202705) (lf 9060401224) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 1144016568389681192) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 1144034160575987796) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 1044936278552674324) (lf 3391797) (lf 3391797))) (node (node (lf 101715094446217) (lf 702645110525100056) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 1116998268757737516) (lf 17114341567) (lf 17114341567)) (node (lf 1071984270166769830) (lf 14497218683) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3473761) (lf 7453205266386399789082) (lf 3473761) (lf 3473761))) (node (node (lf 4228112407) (lf 8043699234030272217112) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 1117004865827602484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798679) (lf 936859782294880264) (lf 7986798679) (lf 7986798679)) (node (lf 83568521052171) (lf 118761215787044) (lf 83568521052171) (lf 83568521052171))))) (node (node (node (node (lf 1335429) (lf 85766739034123) (lf 8191237165519779430438) (lf 1335429)) (node (lf 53330676293661) (lf 9150620972045170425880) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698504387) (lf 1117019159478976564) (lf 14698504387) (lf 14698504387)) (node (lf 1153058410315186392) (lf 828747003226963980) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 42334217805837) (lf 5771788299) (lf 972886384317087812) (lf 42334217805837)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 9371954901322555981888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162391) (lf 972859992816402452) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122323) (lf 126450682986507) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974287270054) (lf 119852807913512) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025179297) (lf 9371981940512506298464) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506497) (lf 828747003898052630) (lf 3506497) (lf 3506497))) (node (node (lf 102814874558611) (lf 837753097467297816) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171361) (lf 139646433132588) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315497005) (lf 936830095480487944) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 7453340374375221149722) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 102258474024971) (lf 107764488994884) (lf 1409392645)) (node (lf 123705863938193) (lf 85766739165212) (lf 123705863938193) (lf 123705863938193)) (node (lf 121510062301325) (lf 918836584202731578) (lf 121510062301325) (lf 121510062301325)) (node (lf 14093884496544902529086) (lf 6272640659568023879692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590002182) (lf 918836583665713163) (lf 1044949476316086346) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 4832198696) (lf 1433647) (lf 1433647)) (node (lf 104576584825607806998102042) (lf 1035947767908483144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375389) (lf 972865490374623252) (lf 3375389) (lf 3375389))) (node (node (lf 85772108734596) (lf 1008926169741606923) (lf 85772108734596) (lf 85772108734596)) (node (lf 105016045559979) (lf 1144037459110920232) (lf 105016045559979) (lf 105016045559979)) (node (lf 9445746396616225063072) (lf 909811795379175450) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244363) (lf 8191102048734865047574) (lf 3244363) (lf 3244363))) (node (node (lf 1279039888305635348) (lf 981868287690702872) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97322144410151951708749891) (lf 102260219002932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 24696963180) (lf 792721504474497032) (lf 24696963180) (lf 24696963180)) (node (lf 3539325) (lf 114361021759520) (lf 3539325) (lf 3539325)))) (node (node (node (lf 73735) (lf 3490021387) (lf 114362766721098) (lf 73735)) (node (lf 11208532131) (lf 1144000075715215388) (lf 11208532131) (lf 11208532131)) (node (lf 16040730831) (lf 9150566947541339553850) (lf 16040730831) (lf 16040730831)) (node (lf 17249067233) (lf 101166882062348) (lf 17249067233) (lf 17249067233))) (node (node (lf 1140957193) (lf 105558753935371) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 123151745187880) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832853149) (lf 8486484170782192386124) (lf 14832853149) (lf 14832853149)) (node (lf 3424553) (lf 891809493175287828) (lf 3424553) (lf 3424553))) (node (node (lf 1261025489527685140) (lf 1117019160754192486) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356244527) (lf 102260219002924) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 14496956539) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 936857584211116054) (lf 3490135) (lf 3490135))) (node (node (lf 8117288054694580748428) (lf 864774696976515096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931077) (lf 5637734452) (lf 13758931077) (lf 13758931077)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603)) (node (lf 83571943833624) (lf 118761215754272) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 684626317392527492) (lf 136347495268359) (lf 114362498351174) (lf 684626317392527492)) (node (lf 56628003282983) (lf 85767544700956) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839167571) (lf 9371864829330008408128) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 936853185493450764) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 126450682888203) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703188) (lf 981890277923356712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008928926708908190) (lf 1144050653250650196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 8191237155624174780436) (lf 3522869) (lf 3522869))) (node (node (lf 119307817394313) (lf 9150287705672744402968) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325179) (lf 5771952172) (lf 17114325179) (lf 17114325179)) (node (lf 8121032807) (lf 5460866824533992112136) (lf 8121032807) (lf 8121032807)) (node (lf 3309923) (lf 828753601236353050) (lf 3309923) (lf 3309923))) (node (node (lf 12819112095) (lf 981868287690965016) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 123151745450036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114783975) (lf 999917873659625480) (lf 17114783975) (lf 17114783975)) (node (lf 1035911486239457304) (lf 828755801064947750) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1335431) (lf 85770967367708) (lf 1044949473900167206) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 864776894657396764) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336231399437) (lf 864793388674187322) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040507) (lf 936833394283855884) (lf 1040507) (lf 1040507))) (node (node (lf 112710479126669) (lf 126452897726516) (lf 1044949475913433156) (lf 112710479126669)) (node (lf 11745452195) (lf 8265123215508996046876) (lf 11745452195) (lf 11745452195)) (node (lf 15034163352) (lf 1035940071326974024) (lf 15034163352) (lf 15034163352)) (node (lf 3293463) (lf 7231817312605183361044) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 139646433132555) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989973884518550) (lf 139646433132584) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709890961617) (lf 747674512212148236) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178821) (lf 6125039690877872898070) (lf 3178821) (lf 3178821))) (node (node (lf 120409073868947) (lf 83568521216024) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 136347495612460) (lf 141300197695649) (lf 141300197695649)) (node (lf 8523735119) (lf 5903633718300100444168) (lf 8523735119) (lf 8523735119)) (node (lf 3449251) (lf 792723705108398112) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 9060384808) (lf 14497022128) (lf 4630683653)) (node (lf 8264866511433774596240) (lf 981870486713892892) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 990906280989769868) (lf 102260353433658) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 141304358887647) (lf 7453232280287582666764) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1433745) (lf 102263641784378) (lf 1044957173300133982) (lf 1433745)) (node (lf 4228243495) (lf 119852807585832) (lf 4228243495) (lf 4228243495)) (node (lf 121510733439131) (lf 1144037459110920264) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 936838892378947604) (lf 3490077) (lf 3490077))) (node (node (lf 10256524826167014998022) (lf 1117012562409111563) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 105557411659820) (lf 105015911211163) (lf 105015911211163)) (node (lf 15637979301) (lf 114359947665440) (lf 15637979301) (lf 15637979301)) (node (lf 3457357) (lf 118759068188694) (lf 3457357) (lf 3457357))) (node (node (lf 88521223397525) (lf 1143997876691959832) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 1035930175722176564) (lf 13624729795) (lf 13624729795)) (node (lf 958515) (lf 8560009900915381501960) (lf 958515) (lf 958515)) (node (lf 3441023) (lf 891813892027105312) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 4832198663) (lf 127557845778536) (lf 1122439)) (node (lf 12013854883) (lf 837755298369716252) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 9371954898024021098554) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 114361021595660) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805715085) (lf 981890277923356683) (lf 10805715085) (lf 10805715085)) (node (lf 105564995960976) (lf 864793387331960872) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 9150621000632472748108) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 1044931880506163220) (lf 3195179) (lf 3195179))) (node (node (lf 84122774184073) (lf 1144050653250650123) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705583) (lf 1035930175722176556) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 13960151163) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 999913476552638486) (lf 3473755) (lf 3473755))) (node (node (lf 8117414157133615890572) (lf 9371810764144247308312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56629748359235) (lf 126450682888244) (lf 56629748359235) (lf 56629748359235)) (node (lf 958549) (lf 999900281473581064) (lf 958549) (lf 958549)) (node (lf 837753097467133963) (lf 828753601907441700) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 83572548509830) (lf 139646432804875) (lf 1071965575314260038) (lf 83572548509830)) (node (lf 10847144907794593103878) (lf 1035913683047874588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569875) (lf 1035933474257272896) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 8560181039900245147660) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 139647305891912) (lf 10403094675) (lf 10403094675)) (node (lf 12416606375) (lf 112155286896680) (lf 12416606375) (lf 12416606375)) (node (lf 1144036915530023070) (lf 1144034160575987798) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473723) (lf 8191246162823429537812) (lf 3473723) (lf 3473723))) (node (node (lf 7969714099905612644488) (lf 837753097467265048) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9371810785588751483038) (lf 136347495497772) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8121032777) (lf 6124949611188743929864) (lf 8121032777) (lf 8121032777)) (node (lf 3375473) (lf 7010528444612839030810) (lf 3375473) (lf 3375473))) (node (node (lf 14966579355) (lf 1143997876692221976) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 119852807929908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693419988264583272) (lf 828743704692031500) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1143997877296545816) (lf 118759068319782) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 1335443) (lf 981870490002604060) (lf 8781650069469870669862) (lf 1335443)) (node (lf 106113677910173) (lf 981870486713860124) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495254455082844172) (lf 918836583665827898) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 208915397509228) (lf 7231844329804901122060) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 918813498284261508) (lf 136348770959412) (lf 999913479773864006) (lf 918813498284261508)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007576) (lf 126450682986568) (lf 136354476007576) (lf 136354476007576)) (node (lf 3490073) (lf 972862191839690772) (lf 3490073) (lf 3490073))) (node (node (lf 83418980732527781374738436) (lf 123151745466379) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184537) (lf 136347495612456) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709622460577) (lf 1071933684980760588) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211591) (lf 7305631311597431685142) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 1116976278525018136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 1117012562409111596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911023) (lf 936831194992132104) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 123154362794024) (lf 1044939578966605886) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 1144000075715149852) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5302214727) (lf 1116994970223018042) (lf 5302214727) (lf 5302214727)) (node (lf 140204310257855) (lf 8781397853597086302220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695883) (lf 1035930175722176523) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 139646432804904) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 1035940071327039564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 828753600833699860) (lf 3244321) (lf 3244321))) (node (node (lf 10268893331) (lf 1144034160575987723) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844155546) (lf 5771788332) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1605796) (lf 101166210785318) (lf 1605796) (lf 1605796)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829))) (node (node (lf 103914386186381) (lf 837753099212242968) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 105558753935412) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899)) (node (lf 136348502523915) (lf 1044936279357980704) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122313) (lf 5637505035) (lf 1044939579503476798) (lf 1122313)) (node (lf 29140078338083) (lf 9150422815860589019164) (lf 29140078338083) (lf 29140078338083)) (node (lf 123709085556881) (lf 105558888218688) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 891813890684928012) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 1116998268757737483) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 981886979388424232) (lf 3557187619) (lf 3557187619)) (node (lf 69825364451415) (lf 139646433149012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 909828289731313684) (lf 3457325) (lf 3457325))) (node (node (lf 119309428007063) (lf 6862891440528599253016) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575611) (lf 105558753935404) (lf 12953575611) (lf 12953575611)) (node (lf 135805726941351) (lf 114362497851462) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 6272613645666841002010) (lf 3342687) (lf 3342687))) (node (node (lf 6375612447) (lf 1035911484024619032) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 112155958018100) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147495) (lf 936857583271591944) (lf 8121147495) (lf 8121147495)) (node (lf 83572212432920) (lf 118759068303396) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 352267) (lf 9060286516) (lf 122059750834270) (lf 352267)) (node (lf 1035923583015338118) (lf 8486421093999130017820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308434414017740820) (lf 1008911876090413120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162383) (lf 999913475881549836) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 981896878281670732) (lf 12013723795) (lf 12013723795)) (node (lf 16577454265) (lf 123151745351720) (lf 16577454265) (lf 16577454265)) (node (lf 193520556818464) (lf 1144040757645852758) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244351) (lf 118761215655956) (lf 3244351) (lf 3244351))) (node (node (lf 7969822190145161560200) (lf 83568521183256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028256) (lf 981896874993221676) (lf 175926223028256) (lf 175926223028256)) (node (lf 16712016103) (lf 8559919828922833928200) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 114361021710362) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 1116976278525362200) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 139646433148980) (lf 1663051) (lf 1663051)) (node (lf 141303956299993) (lf 8191020978444014092300) (lf 141303956299993) (lf 141303956299993)) (node (lf 85771235459100) (lf 891813892429758502) (lf 85771235459100) (lf 85771235459100)))))))
set_option maxRecDepth 524288 in
private def p33674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c40289186a423035401c9184a35f17648d751d18c324742318c6170c6144be043912ea23f021c88f50e580ba4392907c0e121d943ee07290fa8823022420840a38106028a04fc083013d09fe02d827e853b021c14e50d9810e436203bc05700ed0276041809c8137020c04d40a1810602820a1c0590285431e04290c6833702140cd4199810a06620cfc085033d0fae02e83ea87db01741f6510d876e4432039c03d00e548360709192a417193c31346df8dd6073e3bf86de839b073c31281cca31300e406a80572311441e2899106a413147c11c520783860104097520583e2143c11b43ef80ba0fba88cc1f109e91c0e88c84f48d931d7438143a18d921e3c37f439b8742188c1cd520389ba2e42398c7050e6101be01d806e8d471e7c35150e9889e10da09bc0eb028e04da342c03f21d102be34280ae82db00f40b6415781ce1134066406f82ae01ba900c2c105ad47fe5568aab06a22afa8fec71d0cd947ee3c191f98e261c441c051f78e3e1cb63d0872ca31b02bc8c68138a3eb02e48f9c0cb05a547c605c82d68d0f1a1c05751ef82ca125a8f6c04f029604e28f5c0b5018e0b4a8e2c14b238919fe33f80ae8f0f1e9c3c385caa3d30d3418b51e78a3e11a28f2c3b107a1478e0278281005601a28f0c37905ad1c063ba8700a2ef02bc8bb821aa307001c05791830cb9477e02c814303f20c3a8eec0cb08d11c8e02c81fb0285078e0898111175d06160f1807d03091c6e3c7871a8d571c14391418586b60614381875d0d55476e02191d984a2099a340c681015d475e8de8380a3ab011c8d551d38ce219e28e8c47309b212a28e7c1f5057e0dda365c0c70d950a4e03f8292a39b46dc8e5c2890da21e628dbc5d5236d47261a8837aa38f1ed4379c7a70de5471602780d303b6085409b86930d7d470e306832087d3017422583b107d14706023812aa37f036416751bd8f2a1c2a2fcc5f92377187c3c987a70f4946e637586d18efe1b42334c6690e8946de2ee85f8a36b1ed43a9c7a70ea51e563cb8794a3671d3c3b587b88e7f1e9c39f51b18bb20b7417746318bca137431851af85ba0bb23d8c7b30f6245728d6c44f0199466606a9198a357093c13351a38bb20b748d146d58f3e1b528d4c03d00e9469e35f86718f1e19c28d2c051026d468e176914106511bc63d986f0a343039428f823ca33f1764176915b0bf119de3d08676a33b19ac31846d78f421b5a8cdc23107454666041803901351a0e34180ae8e431e3c3905197875a12241f3519581e2462a8c9c03d21ed4646044918f889203328c5d18b015d1a4e3c78692a31b1a4c3c78682a3171a1488a81368d1f1e7c3475189828a01ba354c7750d51461e0f081368d8b1e7c362518580ae01ba352c7a10d491c763cf871ca3071e8434051818d76085a8bbd1770d750676042819c8d9702d416746958d2a1dd4365517f8d1e1e7c336517d8d7a1a2e3d0868aa2f70afc8bcc0d905a5068604280fd034145de3cf867ea2eb016c164824f04fd1df62d686678cce1df28b9c5dd0c5e45c686685f6a2df01741d883eaa2db00448b5c02304cd43ae01f90ea8cd71ec433587a38f46187a8b4c0df05a5459e04281a0a2cb03241bb51298aee44a28a0d1410de1095e12b85d28cd319a43cd5163841213f28b0c0970875457e0c181aea2bb17748a1515b8f261b9e3d386e68ccb1e54332870b06f545662eb846f08f9455e2f383db0919451630f84ff228a1e928aac5ed0caa0c6c30951538ed219a4387837ca28f451c27e5151a21e00928a7c21109f945362eb846f0eca1d0423e514b84220df28a4c4fb228f1cfc8a2c7a70ec5450e30b8630a2831ecc372511185de1ba630f91110dd117ee2ea85fa8f131e242e5513f8d661d063cb87408ea31d443d986aea27b17a4322469f8cd21a7a89dc73d22731ecc3a85137891a1cf43a4c7b30e9144d635991338f2e1ba2898c3490c4d44be162829ca25b13342058432a257185c31685ab0f621ecc3bb51298bee11ae27d87950f2e1d92230c461017211aa893c64d0c2144962eb846f08f5448e006802107a1448612982510681447e128829ca23b0d8419e407580ae01d2877c3b721dd446e05a80b909dd1bf63cf86fca23302e40648236a22f01741f451158eea1a52889c0bf018a0092888c7970f51443e12985d2a21b017422883e8893f18340b8849e80e3015c0728070a21703ec23c510989a210da883c44d220b07c42775103804204b20b6c0dd00ae05b4037510181ba015c038c16f00e143fe268843a847f02cc060823a847308fc05a8238a1fb17a430950fb8a2643e6226846880e7015c06f8072a1ef015c03950f581c60b52879c0e307260b5a878c2c10b5143be04484510821148e291851b0c4d439e28885070c4d13c604483b321cd13b627880c909d943b62258468a1d7015c0708072a1d3015c0708070a1cf10842248410a1cb112c1f450e38c3e0dec3d287a70e1143861a490df89aa189a86ec4a721b7187c3a887b30f45436612a829ca1af0a9486ac61f0dbe1dfc3d550d389a2189a868c0fb020a0742867c5d50bba185c2b4856b0ada16442fc862f219b1e44865c7b30f6143262ea85e10bf5431e082819aa18b17542fd85bf05d9430e2c685b2a183186426c8473094d106e2c5841aa17f163415245f78baa17da85ec3db07f1) (ReplayFast.packedGroup 6 0x20423684ad0eb24a4c3c6473b83fe140a39ac6b50c9a253432789410ca2236c31087bd00f2020403d873b08da248c48785e10e6a240420584c50b12161416385a11a561acc9458823031a033404b84951cf534ae35a864d24fa253239ac6b50c9a2534040807b0b164a0c39a841c8e771ad4326894d0baa193c4a0865111b61884040807b0982130c20589010b16107439d87370d721e14945861b1a554a7e2e684c08d6b1ad43ab81cf252601ec03f82a910d94a762f085fb237a0df294ac22f04420332695c8bf0326208a35ac6b512824a7c94a893509ca243c2eb92a3120234ac26085cd0c8e162c2c48627065e22fc30d929c9a574a8c480858b121e175c35a894109ca4a9c32386430b06189c695929ca54304640d94d2b80fa01fc30d92a11a554a9e2c5808100f6176c2f4894d0bf61e4c395841ca5471ad44a084e525464a9620584c0a547102c35a894109ca1ef403c84c50b9a191c0fa8643059a168431380cd0662117c92c822f0a554a8619888bea52b01f40409294a53f01f404084cb252a24d294cc34d06f91ad635a92938b1a21b2696c32d117d1ad6696929911b64a4c45f86b50c4d4a260b581d09133187c2dc85fa8d6b01ec03f92890d6a21b4422c899039e0aac1308844a5274a4c30d807d00fe4a7a94cc07d00fe4a6445f861b1132176494d529f91324a6e3d182dd0de20cb294ccd2d252f0d143135295a4f2243a696cd2d2532208a696cd2d11b601f4040928b0d6a1abc35c873722724a5c49a8619095a16d430f4d2d8be201f40409295117e0d8432384d7253624d426684b3096224046978d2d253b1ce4947529b80fa020430c84ab0eb24a4c3c6529980fa020426784d5121e24d44809279251e1cdc3ab52958c3617c403e808100fe4a54195832d069a16dc32387850f46135c39b9139095624d494bd28f099a240294ac6fb0c3e4a4e2eb890ea5230b74196528f810201ec20e528da37617ea31fc63f06794a2e03e807b250d4a2603e807b068e208c943c20f03614a168e8927d0ea94a0e3ca87410bee11ec2b69281877e14e293fc1ff073d49f63ca85faa4f7195c313527988e212b293bc081088619fa93ac08301ae0332939c00d04cd49c626684c6a4df011404e526d805e01440688091026e49ae3478674812306ac048526989a6075a933c02d07e60f948fe806aa4cb4124931c3f3208549860f980fd033114b625d90c68a4f14b43108526a4bf037c92ec03f21ed496e0f391a4a4b306640ce81050981495e16980cb08c94956020812aa4a712842775251889a13d2927c5f10c8549361dc85d2a497147c2305249857e0e1491e52478f520f42922c3990722189a921c44b07dd490623884a6a47f136410b5173848245cc8f1523d81ce0b5a91dc05903f2033291cc38d0c4d474e8e98092a46f168432151818d1e4602918c377068e48c291ac2c105a548ce0658462a4630b8c1a04157857e07f40ab522f80960f42916c1430042445a915c217012619dc35e521d88b64872185c30b0612174a914c45707dd489e22b83eca44b1a3433c522383f21e5a8d3d1a7042d48861d8921f88ae445a90ec6412345486e00f812a9cfb0b741934e739ce6152c73e52198d2a09da90bd1150cc148562258462a427150c2c051ed8762445a8e2c67f2301468e16685a8a33b142c2345197a242099a8c2c01704cd45ce33686c504e1440e1a481d0838f071c04d50fd86f247123d9c2ff0ba51ebe33c869323491eb630f871106f91eae268823a8f530ed42e947a78c9a43f2335c66b0c59058606e81610f4b00ec8c247a18f1a1e7e3af84fa8e731ce43c6479781ea050a18ac14b230d0c3618685cf06291e3e00891028f17185c8ce47898882465a09bc1db026d1dfe0ed91ec8eeb186c8d14773808e099a3b8c61722e501b6027806c80d3013c034406b809e01aa257c619095d12ae30c84aa894f1864253427180a609c20c3c07d030d062603e818887cb01541f2409180f60242201c08108050f8e02a83e287cf01541f3427580a609d213bc05304ed09ce0298272827b014409e413980a204e209dc051027510060408400812701ec04942f18bb20bc2177c5d905dd0bce2ec82f28903175c240447f8bae11fa23ec5d708f90bb62ec82ec852b01fc14a440581021012316c6170c590c9e30d8326895b186425644a98c3212a2196c61b06590cae30d832a8653186c19445fd8baa17f223dc5d708f518be30b862e8c67185c319406f80b201ba3b5c7970f111da63cb87708e9b1e5c3a647278f2e1c9a367c7970d9d1a763cb869c8e671e9c3c5472b8f4e1cca36dc7a70db51ac63d386b08cbf1e3c32f468d8f1e1a3233fc79f0cfd196e3cf865a8e271e7c39547118e261c4237dc7130df51bbe38986ee8dc71c4c37146d38e261b4a35cc7130d711a8638986a08ebf1dac3b447598ed61d623a7c76b0e9d1d163b587448e731dac39c46b78ed61ada3aec77f0ee51cde3bf87368e531dfc39446638f66198a1d7c7b3075d1c16382875e8a6b1d7429a46c18eea1b0232ec7a10cb91c663d087188d871e84361461f8f5e187a3c6c7ad0c3d1e2e3d2861e8f0b1eac30f476f8f52187a2e5c78d0b951c563c585ca8cc71e142e545358ede14d21d7c715075d001e33180068cc31984003465f8cbe001a32ec65d000d196e32d8006a30f)) (q (ReplayFast.packedGroup 6 0x102c2c253cfa6ee12529e6c17104794f2e0b5849c9b4b0d1c1bb4d81875a10026b9c0c1002a066c9ac91669ae31e4c37382ec9adf35c46c18d6f034e36026b8cd711ae606a46d24d71835606946b853c9818202cc0a2823d275148960499225023d449e2f49126a78f07fc0ba5399868e4e629e2c34d0f6d4f0e2379156a783239408c880ca74b4e9447253a980b2015c9d44ec38bda0c6c9994eb99d860a0475c53bf8dce4ef63848380a4cf0e9c93353bb80ba016c7f953b980b63fd29dbc2811b914eb63cf8780a6ef4eb49bb80c301664dc416b9050a76b015c9d9d3711bd14ec691e9054a75b0c6c9d653af80ae37ba9d6d3772106031406093ad0c9a13d29d6c0c50182184c2f484f4a7531a549d48d8900b2015c9d5c1471b354ea602c869500ae36c234ac6950296053474446959d4e052478d413d84ee1a5409e53a7802a002409550bb82923d0a855c31b047942a606080b3047a0d2411b501f8292052c7585011a15240748088547203d42a685d90a90a9242aa85dc54b0a9e42ea9d2c80d023221fa9d1c05d20e54e869ce9142a73f164c316539d8f3e1ee29cdc37b0f771c443dd5399899e064c0e85397829605347465395a6f21fba9c9c0c301660b5a443c2851f3920464088886a723133c313538f80b6015c7598ea3050a360a9c6ced71b0e0a1475e538b822e4dbc9c4d31323614e1e02d805906de4e161718316a707017402c80571e7e373c0a58fb6a7031fbc3ed83db0fd54dde9bb8496a6ff016c7f8537d85023f629bdc05900ae3d0c6e9814b1f714dde18e9376a6f3017402d8568a6ef03140598469018602cc1699034a6eb11bc8ab937389f61d243b05371818a02cc234536f822e45629b6c5830ac5089602b90f700ee002c11280cca6d7174412d5369899e075a15cc241057209ca9b3c03f00e94d9622c83eea6c716742b15361876610429afc5f10c894d7625d9166a6b7026c04f9359868e437a9abc1e101e204f29aac0b301620ecc0248024a6a70ac413b535181aa43da9a7c7410e154af61a292bca69b016402b823302ed221e3e087e502321f3a408c8871002045c408488782260444443534b80b609fc00d80cca69317bc32153478bbe17da9a2c03b00e94d0e2de85bf262d4d06269852aa61b17c41b3930ca55f16249578584a67f102c21c48458a7614e40258844a67b163c04787850e6e107a99dc4db094d1ce639c841aa673011405146e98bb21ba299bcdbf1ffa0fcc7ff53358bd64cce32a8610a66302240419108a65f044c8ac532d869a1912995d217026d4ca6865862ea64f3a9c74a81a71bed4c76265931ca64b1b9c8d84869811202142368471098e21a2991c2ef26431bbc3ce85fa902b0d24041808510294a9e953861e8dd31ba48d7531f8f261b9c8d7531b8baa4c6a98ec089010a1394262531ba3764c662bc85f6902b134c11881d2900b15b429d47e988e211f23e2c7c5100a1f4408c87e8900b044c088888a8f8b1f14402811710294c5e23e931585de4c4e3778746a62309843ba530f8016006c133530d8ca2191a985c77d0f094c263c286670b5d4c1e04480870b114c1630d8732a607162c3c65301875a4b2297fc469086d4bf616e9110a5f708a41cf52f98cd211f243dc11910f54bde05e80b105a522fe45f876ea5eb4a4c23d52f38c4a0e8a712c1a91c491716161825504fd16ee2dd85c509190a862ec86e70e660a8417952f184b2174a977c7530ec613f2976c24f04fd119e27a80b508cd47de8fb8404a5d7039c233405380a6090432d52e98102110433f52e783ea0cdc0cc52e58bc618ba971c1ef01994b8607181f101994b7e22c83eca5bb0af416952db889611923d8c7b10f214b6623884a8a5af16b496ac6670f3146d68da84a8a5a7129420052d18d5219ec04952cf8ebe1e32966c087058a0332965c10322cd4b2632e866ea31b01448c6429380960092121c243053e0a4a963c64f0c854b162f985d2a587032c05c827f001e43da954c45125514b0627d87630eca1cfc3ca848108fa0fc42de85f685b30d34147833a85a30b6405b82d0a57f44cc38552bd86be0b8c19d52bba5760e8a93fc34d24fd4aee0ab852e8f6f11bc3db52b989ba18c495bc4fd256b1d7c3dc47b78c6211f43a087b6825f19543134129825e003409452b389ba13ea958c3bf08f5248e3a98922a55f0b1c88f52ad8bae1e12955c31f0c254aa61db83eea54f1ae40d952a58bb21e12487c42508c121b63c286670b651ad648786b510d94a8e06d809e92a70114214884587660f4235ac6b512a6175c30b807b00fe16344228784a5271d143c6528f89b613f2941c46f0e7e11ea93ec351065539ee2c5928e9a5f064c0ea4d2d8a7614e402583b507a134ae37a9133236123be477847c929b08c41cf4941899a4a92480c4cf120124d639f84dd12471d8c27d49018326130a477c7450f3617ea46dc07d010249e42388755117f1d0423e48238bba17ea3dec2c506ed1cd610885028d6b020403d87350dee1cdc35a8901083b162c20e46b58d6a194446d864f12821cd437c86b72516208c378864d129a17543de92930f451ef603e80810c32186c49a88bf0816064c69747358d6a193c4a0864d129a1cd449185e109ae44a447747358e6a24d43de85f10ba601f403f82db05c634b23dec6b50c3219344a685d500fa) (ReplayFast.packedGroup 6 0x1224234851f02ea4ea43f5413b894a3a52015c057038a090c02d80591e0e3b846e98f4320060fd40f48489210214dc7768fe526f63ee4015828101a601a4336868f02753c1e02e906e9ddb05949d3438d803200241e884d5085600540968ee0838b071400c801500120e3426884d307a204b4776438d871a071406280b308c610ac7838eed80ba015c6c88ef507e63bb2783c1c5071a0314059906b08c5364e107850290c703c46c9438d8486017484e8f0b00b6016482283f32126404c7aa853709123f9c140883a838b0e34828838d00b23cdc1c68f07211e0fd482b8243211e0e347c093711daa122426b81c510c5423e1c6805d209140562fb915b05dd3e061c690369e0f0e34783486390c6189c2b686090c9e249c4958eb1a1864b548db41c58c46071429445238cae189c1c78528871b090c2918eb1071a41f2758c62309ae031406180b308d214a4922923c8a47090c02b8eb11baa41f406280b300ba11a4838907d00b2015c7a284890a4605f49ee87ea9e1709948224eb18c4e0e549c94837a11e0fdc853466387e60fd484d433580ba015c6f0426587ea42ca121c0c304ca198c7588f0b233a4c841f98335048620dc83e90f30a5d20de1f98335233a030c059805900ae00540048627276a20dc0be93e705a920de0618fe88dab030c9d89066866b407c84c85072125090e13286631d6246749d9824320fa071429742439d623c2c99092631d623c2c99083f520ae198c75893b300b23cdc13286631d623c2c9da883700b63fdc7d8853701a6052c0ed8fdf23c619b433986d50d82085c10d83790346016c7fb90150696396419181a71f020cd481282b104854ed628981c521054ece8ce8626a6433ac4990805d21394c863318eb12642467402e850720e2189c824838d871a4e4a9d8cfe90c4d45ce1409172a70f0054004812ca6430174852519d8cae030c845851121634e4c828508ba76242c2785ceb11e16411602b8de8838b058c00a8009038a049280fc019001213441e84f0b9d62015c7858dd4a02b02cc00493d89fd30e3491e4f578bd2183a785c6631d624ebc02b8f0b21ce0e346e44f0b9d62030c91e8f0780ae3722780c72907f93b262cd86449d63198c13280571d623b242858eb91bad3bf606180b305a53b2675880571d92099277bc19305c60cf2764ceb91ba53b062f893869d63198c1328eb107e60efc02e8ec90a163b02764c05d002a002475b93da9d63198c132883700ba016c02c804d1d423ac4285850f0a0a143476480d31dee05ac832862727ae41bc7a18f8b20060fd403e80f1210214dc7f2802b0482478c336868f0cb60f543bf4ef7a74e0992777d32123613b2675c8fb89d633ac49d3816b02ca3ef2760ceb920e53ac602e801500123ac48398eb782d604aa758cea107ea3ac428b851d1d6d3aee845924920893ade75b90691d7305ac9d34eb781a6016400c800907a2104c21693a70c4e05ac9eb8f8d1e8e399c07881e11b253ac6069805b00b20054004909520fe3d5c80a90b702d6076c29b81271fd2068c8d391e29d430054004814502551b0e832850b20d1198e9e78057276620dc33180c501660fd475093e1018a02cc02d853708d2404c3618fe69d430fcc06280b308d2424a331c0c5016601749e793ea84cb099402e86631de53a463c9873f090137fe00c800907a1198e02e82651dee4dc42858ef484cb0314059866307ea09947838f03233a3c2a132c663106e09949b883f31dd637fc29b8eb69bff016c76086c3850220fa132c66307e620dc059805b00b200246ff8e911d1a3b047758eff0a1e14142868ead01a6076c9cb85371d6e189c01582410502478c33786730d861b0413282170436068c1bc809b069637ec0d3829f1d3a0cd47644e9180b2015c28585131dda3a3c75781770296016c29b8eb90f8d37fe02d80591e0a3c047628e911dde147c28e8eb1203e034c9128413084237fc77e8ea1087e0eb46b984a108021cbc29b867123c63aea912c0c5016611926ffc0f103b6034c209842d1bfe364e0d392248cc7015c6c993ed0cc64ddc24e8d908cc7015c9da8d90849b09341258662a7db015c6c493ed1b0605c46c853ed80ae364c02c81ff02ee4f3c9dac50b1b1d20de06280b300ae13e441b93b527d311a46c753b589f24ed29f3c34902494f2e1f88ddaa76b4ed49bb8837018a02cc02b8469093a37a29dac837018a02cc02b93b508d2374a9dac16b106e4ed2835c015001213540964837906e4f9c9bb93cb20d54f9e9f3856d27d211ac2fe53e9a7d20fcc9f39377018a02cc02d84692026424c29b8fe70502211a9f4c0c5016601749f553e7906e41ac06280b300ba4f9c9f493eb88d242729f4d37727954f9e1fa883720d64ddc06280b327964f8623490b2906f0314059883727c20fd49f2c4691e054f8e37382f2a7c30314059805d27c120de06280b300ba20dc9f0c4691de54f3606080b3279920de1f993711dd6016c76093770a6e3adc1408836a7bf41c41fa9084a7bb3d140a58fbaa0d7031405993cf08d241f2830d06107ee0fcc83a5061a0c20fd483553dba0de4dfe1f99064a5834df49bf4837908e4b0441b53d98396026a9ebc015001206f40965225804e1ebc0494f6583564892709ce131eca06a47104e138356069470953d580ba016478f81491d554f4e2ee862ca7a3))) (q (q (ReplayFast.packedGroup 6 0xf42135c0c3016600243e382d704520e641c8809d0862189a11fc33507ea017402d823f04d64f6c801908123c63812135c33507e6030c059826b05a640ba135c02b005208fc034826b1dfa14dc960426b866a0fd406280b304d641ec1c4c42108c909ae19a83f5047e00ac81d80591e9203ac02e93df005201a40268081087e0eb41358691107a04dc7df426b80b23d2402d9009018602cc026865d04d6462c0ed81e7059e3efc1c4905e847f0cd41fa80c5016601743368713047e41849ef90810a3a147c2318413084241ec1e0c43f075a100a11fc66d0d1e19bc19a802b00b21b0c28e87ab20fa3d0c075925b20ba3c4411f850f1cea41fa11fc02b0cee00a400c800907a2030400a8413084e10a47318093034606a411f8f8b07160f02788c02b066a01647a180eb00b6400c336802920f202041d680531c0b14dc7f247ab8d86147406280b300b21eac8f38f448f57031405991e700ae0cd4015810900b205ec9b88513071a420a28ec66d0d1e00ac02c804d0f5614747dd81371e891eae01580590cda1a3c0268fb9026e3d0a28ec0570056042402c81750cde19dc01480c5016614742318413085a38143d58ed189ae12769bb849c9c0b3c6c75c8e048a3b19cc360802b00b213e428e85170a16189c3d58f1b1e8e077c10b81ab034a38147688f0e8f5700ac336868f066a03ac3d58fbd1ceb07a424481388f5700ac336868f009a04da361c66d0d1e0cd41f9802b00b2419c8328f3d01d61eac28f86c31f6a12243bf47ab866a0fcc9b8906487834a5c0cc43358f5601741e08335107a41ba710c34d06191eae02e907107830cd402e838307824122364c009085a4a8a34bc1e923490f0619a805d107a0e0c8234385a11a0fdc850438387264e4a1adc0c1016613543d54335866a00ac02e83831f6e3eb41ad83850166002404e805d018a127c26984631f910e1602e849f085e3f221adc05d00b23c7c075805b1f4204249ea8029009a00640048e2100f6033c1ad83850cf2024c2098d8d1f32478c120866f0cba0f041e88fc4870b017402c8f1f01d604249ea869324b63f049248fc886b7017402c8f1f01d6016c7d0810927aa030c06080b3002a068c709819906460e147e081e7056e496c34b86c923c20d6a1c1c3831cea01748234e759cea0e0c19a802b00ba01647a780eb21fa4e4a73ac383005602cc02e8009034606ac04d8e749e0f133421b4ed181660024729c1bf01350e0e06280c3018202cc02e80591ca6076c0ec81dd03be3cfc7888f4b1ea23b4472f838306620ddc27284689da3394c0ed805900ba077c7a890e726e1394e06280b308d20cd4015814d01a6394c35f8671018602cc02e8009002e0b4c1338ed09d6f145c75b4ed1a776478c7ed4e5389f20cd4015814d01a6030c059805d042e086c0d583791da20b3c7294ed18166068c004809a9d7306ac06880928d1b1a34353433580ae017419a8dde9b3b194c8694847835648aa19aceb900ae017402c8d9d00563b446d981471e0e0cd47a0849300ba015c6f2857700ba015c6f2857b108d3d0602b805d1bca373c7a087f10c0a15c49ca4f4180ba015c2bb8de49e0f015c02e8eb91da236cc7838de09e4f00bc0688f649e0f15b4015805700ba01646ce81471b9e030c30683fb0e521e642fe87f1063248f46e24ed180ae017428f8de09d73015c02e93711bbd3ade28e86269d23016402b8d9e805700ac746c53f1b1b00248c24d858296469c034483d8a3e4dc21c6c4890fd5090e1a38626838b147c7da402b803200241e8802b038a00540048eb7048620f401581c5018602cc1c684d11d1a3a446c283f51dae0e5416a4d858826111402d8057009a363c6c28d950842152c6c68789075a1c7c74ec72d08053a46121883d038a00ac1c68e8d09120efc2b6860d1d220ff439487990bfa249a748c1c50056090c41e838d09a2127c7488df5085a3b4a748c4d11d1a183424f8ed30842147c06785810a6e150c02d804d1d7a3a947688eb502961e248fe91e29d1b134406180591d1a14743138fe91d0d0e36121883d0056071402c8e9107ea3ae49b88e8d03d20e346fd8431093e3b4a1c6d3711da60e3424fd393072b0e5491c438d80b23a3420980c1002a1354266849f03363ab41c68e9c9d73031405993e49d23015c06280b327d120f602e883d1d223bca1c2c38527253a460158eb903893a2e33485fc907b00ac0e2824326e23ae428b805d0a3a189c28f801900123aac41e83d09cbf030400a916710c70d1c0cd483d80ae01746c580591d16052c06981e909f2135c0608413084210b46fc8027071a3a6441e9259034648aa41ec05d018602cc1a282d51d9d0e360a580d310c500ae0e28243018a02cc02e8059003200241c6802b07a2104c216883d1dba3cfc72f81e91d2211a2776c6ef05e53a4602b805d1b9e033c02c8f3f0a3e14749c18fb70c4e4f5c4318f86907b00ac00c800907a210841c68057038a090c26b8059107a36246cd8dd109124dc428e862727ae369c26284a5123120f6121802b038a0314059805907ea3bb441e8f4909123a44234483d9dda0fd4015801900120f44210838d038a090c26b805b00b214dc9b8851d1d22189c24493d71e823cac7878f27098a1294140883c9d230efc9d38493120e249c74885fc9ddb00ac02b81c50486031405980591d12) (ReplayFast.packedGroup 6 0x144c355cefd1e31144e1f980590a261aac361cefd1e651aae02c86c91dfa380a289c14d01a600a427c8847082648921e0c06900ae016477e8d98870701a4748833500d20d6c02c81c50056042402d8019001200a41fa8f591e5a0e0c790939701a60f4429b84131e52478c336866f0e2619dc75c8e0912a60f047a9438380b20e0c79a435b80b23a441f98f4c857311b423d406986b6071415c80688a2311c423d406980d20d6c0e283350056144c28881490d564de4302849a8d57016c02b86ab0d86152c6e0883d1b591b0e4868117112d1aae02b8ded107a36da34cc73f0a371d8c28145138056051c288c06906b6071419a85110c0a4de49c0451180d2126c1ad44a38c5a43342fd448b805e211a15cc60d00d2126a135c397279901a61ad802b038a01a41358e8c80a719d41d6805284d70ae40b881451bfe104c77e826a87af4b3c281426b80ae09ac6d742b980ae0ae43648efd1af10ae602b8d7d0722127c6e34273897a066a123c42525450916197911e815b3adc234406986b607140b88335018a02cc1f98069048a02b43648fab048e127a056c24506b607140b8805b015a3bf47ce40ad80d20d6c0e280c5018602cc056923d08d2145c1ca40ad848a0d6c0e28171066a00ac13980ad019e386a056c171028a0fd401480eb009a386c7d980ad0a6e3e5a139c245066a0fcc1ad81c502e23eaa123c51708d10916034833507ea0fcc015835b038a0314059824508d2076c0698029028a03ac0618019001213e4285824704e60f442098847057239d492d8e712492396a15cc0d3018602cc34991150d7e19cc10d91e306f20b5c72e85371c5109ce0ed80eb04e61a4c35f8217043606ac1bc923d1ca1091e27c81db01a602cc00486c9048e09ce73a925b1d7509160ed80d300d20cd41fa83f3005600a40a2835b01d6016c9b8850b092609141398e750d92403a139c4f901a602cc00482478d261afc10b81a3013509161ad850b09f2076c01580eb066a016c1228e33201e06ac8c08e74848b0d6c28584f903b600ac075833500b6013400c800907a2104c2108273057214dc4238d171a2a38dc71d8e27087e0eb42448e75124e1a4434c85fd0e5a197435587930802091c12287890946177c3c342b981d638f480e8eb924d639d2139c07b010238da034c33500560d6c0e28171028a122c034827305720f5c24f93b887af034c1f9851307ae146c28843d7a3c60f5a28dc02901d619b4347877f1bfe0f54214849f209e3f7404080528a270fd4289849f20a5144e1f985370a23127c82042b99b1a034c1fa802901d6016c02682b90a22405c0568fea8573034c06280c100b638e4715828123c619b434786c51cea1dfc92d8e7f07b639bc27a82b90c823a0a1ebc49f1fb902b603d8241015a478c1ea92c884e7127c7d740ad84820a0403d80cf23c619b434786c500a604e41eb80ad04e501a60158335038a0d6c24583f507e600a40b8814501d6016c0268019001201a47e38fa31fa20e4429b83d11c463e6c213807b019e478c12093011f9901a619a83f506b600ac0758513072201a473a93ce80d3006400483d10826034c014805b0d22445433b86731d7201a471c8e81050214dc715451386b6071419a83f307ea425c288c60d0929122e27c83f307ea05c418c9393005202cc02d80091f5e414c8208ff501a6076c29b8fdd050236140d181ab0136395a1c6c4790ba50d6e015810906b6122c1c6934d21610e361ad83350d860fcc2459093203e00ac0a481c5071a4674297838320a1122e1ad802b0d86052419a8057021201642458177071a144c283851107e61b5419a835b00561b0c0a48057021201642458177071a144c06186c921ce146c3ec87af247a3ec23d7c057021201640bb84f9029200a43d78e5f09ca1fdc3e087d5068e20423e0c18103b6034c0608015064606640d18d850f9e1f2c1a893108f5f015c084805902ee07343e085238356069470c451b80ae042402c817706922042289c33507e6071484c901f0a461eba245c35b066a1b0c0158149038a146c289848b0a461fac24487ae8dab1b54931448b805604241ad934d0a2607fc19a86c307ea07143d784890916234c8eb85fc8f5f030c845448b89121eba1adc02b0d86052419a81c509160d6c24487af0fd50d6e19a848b0d860fcc0158149038a042402c805726ee1fc40bb9371212620fc1ad849f20a120fe1c9905086b70064004835b07a1122e06280b308d20cd436183f32126016c8098f0b07ea2474244848b0bee1e6c3af85371fce0a0427d883e923b00ac3618149066a0fd4084805900ae24743f585fd02ee1e6c0ff87c78ebe140a3d7c31d124d1eae08c89068d87015c06180b305a6372228ec3810a060e663af870e847f17342e88316838b00ac02b81c5047e0e640a48dd4873308fc02c8f44847f00ac08481c52752015c02c823f1b3620f485d423f80ae0714015814902124ea441e8dd2838b015c0e28dd3018a02cc11f846884d700bc07581db0f5e3ae211fc23f038a015c28f8dd4847f015c02c81c51b360cd4015810902ea1fac6ea84890a16375a0e2c23f019e0cd41f981c5206a40bc3648e4e838b08fc06980cf066a0fcc06280b304d611942348399085a071483343999c3a147c732426b80ba4f6c11f80cf1cc6034c7dc806504d50e4600c80090862)) (q (ReplayFast.packedGroup 6 0x4fde0428087067d0bae17482eb00494fd611e81d2a223176488853f386c20e7a9f8c1d103aa035c11e48998f3a22629f7c43927db036c23453eb8b223d528bec11f22fa085a9f4c65106c2191a9f3c5d10b9a0dbc18853e585d2174a9f0c4d9124643028cac0512329396e72d84a8a7bf137463e53dd85b60bb29edd39b0c5d4c061af82e326014f6613082eca7af137c9e953d5a5ae46da9e7c5690aca4f2e22c9116a777443c133501f88e6407a7d5cfab05e14ee60c993b0a76b42fc9d9c1cf0e1a0dea9d8c2e306de0cf29d3c2e306de0cea9cfc5771219498e30c9262a72f1ccc9de53958b2216b29c9c34d21c54e0e26e9162a7031934833537b8e9a1d5287ec64d21f93ca679485b90b864c8a9bcc04101354dc610481aea6bb176435986b92266187c2e182eea6a711cc67e4cfb89be136c67d53478b9a4d1a794c5d51e514d462ea928ca69f17742f08cf6a69b177c2f08cfea68f09ec2b545f98baa17e2943c08f250d4cfe1308b2e9e53417c3b785bf1e514cee8868566a6430b8c1b5833a8aa71da42a9531185c617b42e953019a2a0c5c18c8142a5fb11cc5c252f58cca17da972c46b236d4b3e1718342a58311cc66e52b388de33d2953c6250875458626a9160a537175c3995299822e11f2924c6ef2491498e2389170a49f44cc924c5bf05d948e608989b6a4574c542405225851e4af28f1c4dd0c5947862378faaa3af07fc94c51bb8ebe4aca8d5c5f30625469e12e853aa33b1c2c34e8154a30b12fc2e9517f818e08d28b8c5d725e944f62eb913d0f19456e08b8962a28344cc3a08fad05e144f63a2936ea2774c549b7511d841e081c4d850fd8bd2190a879c043014543661dd85d2a1773bb430f50b1868a04ba853c34505c60d7c19e509b88da11f284cc1191f674d0c7d9508f892a4012845c25d05d941ee23b8197098541ae37686ef0e8a187c2e0847ea0cf0dbc2f88646a0c3396c23f505f8bb24a3282ec2e3209f0db419d5045a27e4562820c44908d13d3e7a785faa03f137c253501d8c9a3992478c01911e1232600c88c8a02f17542ec889aa0270b140fa837687330e641c0500f804200440954ff5803e459a7f4c6530c4d3f9e8eb85fa843b08740664fc986de3f227eec7591fb71ee43164fcd8ca2190a7e4c5f10c953f1e30d85d925f93f1686d92789f8317bc2b5491d8b2224727dec56f268d3ee61888fb783e603f40cd4fb584ba14fa7d9c5fb1f5f1e4c373873f1cbd3eb62e4847c9f574c4c23e4fa384ba3e761df853e9f33430489d91589f2f03942344d719ae217f27aac57f1ea93e06741847c9ed315fc29c4f65a52611fa7acc5e3273d3d5e1b683109eab17ac2b14f53a2660bca4b8c119022e25c27a7d3e30f253d36238933a9e9711c493c913b08f53d0608c811712c13cfe89c876091df11bc4774f3da52245048d747b18f6217ea79cc3db0aa13cd608c91588d330464107869922b13cce061802491df17844774f2da69e456276cced91dd218ac7724f29a2660bba790c5d50bae2fca78ec59325c93c561e7843a9e23152c24f4f0b8ade164c24f4efd86320c3275dc6170e661e4c8db4eb9803221fa748c1191d19203600c880c9d1b1204741d31305e5239600c88e492bb08444ae4e6f8232083c7574e658bd2191a731c0f70259397e23e8e5b8b920bba728c61b253538ee2eb8119254d38e630b85dd251938ce8dd85fc862b034c18a448b81a2122a112c0dd0449221e4438fb288cf1134233483787ea4f2a331c663106d38ae266933e812300bc0484dc1899e3702714c16f07050cd60fb833484e707dc1394e2581b201a270dc02f1d71386616090f2826f014409b4e09868a4472580c65116011aae0fb86aa848b0b141224e058c9a3d5a701c03926a114b60fb852c9bff193489e42c3858643626e0c193098936b603e807f2521367e22d82c7019936162ec861b0f0919a633490c89afb1e542fb4d7984624d026b9c57f0c220bec2b24d17a1aa0aa268ac2e3061d2c061b3935e923b0d349af41c781ae071a486c5b325aa17f2423c5d1062520fe8bf806a907b00f48d547cb81b602823e0c45b03fa190427947af84924d4a3c4c64f0c8d1dfe023812c8a47148c7128f688dab179c2f085e51a251b0e2b78579160109966f4826521391aae082935c8a270574908449f8bba45c431643c18aae4d921c8c105097e459a1c1c0dd00ed0c560f0814b23020c521add24f06ed0cd622984bd09e509ae2048584838b08a41a48651073d01a6022809a80a7037c03b402b80ee01d405c8011222d006600c806900b23bf479b401980b2015c03481c5066a0e0c289802b0032365c41e8d9e80330314059801900121b5406280b308d20fcc02980591e4209ac3134053818202cc02c84d500a63c840b8823680a7016441e842b1e3900ae1c1805900d2071419a802b0d5600a41f983f50efe0e441e080590c4213346b9805308561b0a029c41300b601641ad8f2d1eb2382478a84270a6e01ec75c80ed1ea6014c79443918efe127c1c8842f06b51dfe06280b30032002436ac46307a20d6a364c4d503ad1aae02b806900b20e0c9b88d9e8a2707141c180690a25100e33a87130805144e312849f80b20f069b8849f1e690e0e034833500560e0c1e0850b0a3e016428986ab03be3bf479c46ab80b21aaa289c51f00b2) (q (ReplayFast.packedGroup 6 0x1374479553992aa1374493553782fa05ec114812caa6b4b542fb553380ba016ca98cfff2a5f12248034db78292051c6db52c9a59201b297cd2f90bed54b6941879291db006447653d58af216349ea552b828e54aa9f9c65127e5526626794989af3195c6bc409181a20242732c64d1cc906462678190aa0b185ca82551f8bda194c18e951ea31701448c54d738bd635caa95c1db1b6954a630e82a185424ef2295c64f099614aa923c049248d549e0249123024d39962f48643059a3992a92d1232979169e2f785a70c89548e08c91b0aa43193c2f4951f8926184aa8ec04907a1457e07291aca26b457c89a91b0a94b15bca52551b873a4b8616092e08a57139429553f3868a4fcaa73c20f09f93b8e7718dd502923d129fac587058615aa6f8c08501064fd26eec35127b5198e3318ddd29ce37c2a8cc441094a3602a8bc13f062548c6353869326ad004e1a38085010e02ec05e92310025027e06a809ea9fb02d411394fcaa2b0d445d54f33817a3cca6ccc14d028e3662352c6a50cdd157e2af85d2aa270d241189268aa2317cc2b4550f83d6459aa86c1d703a603dc8e0550b83de0732a50c025031e4fe28f4d1e925e91b5636a94a0aa1313743d053ab860a174a34ac6951b624eac6c454a985ba52a2563cac9158a0f1456354e984c253a2a83c61b1775541630c861b18a1540e0428087068154061a894e8a9ff188c0eb4ff59fea0a729fac0b101764fd2a7ed16703a53c8e0448f22a9f707f419e5025a04a396414f8fdea9530d441944191832252a2a7cc4f5098953de15e82c10b0d53d615e829ca89f02d4a2754f383e6050aa67c53b299e514e025853884a7094ca2954f183ea459a939c01f24e53c8e1d980249d77175475d4e8f9b423abc6c8814b1d1d36d607581389b4336d46d0814d1e4536d60a381491b6900d601a811e87770eec20851dfa3be0c4a790c5d91e4153be187815f82be0c5aa76c2c904fd53ae1a8837ca9d30dec95f91aea9cf0fc46f052b3a5824acc67254e58b9a4f3aa71c5f3299a174a56bcad715855386014806aa9bf163c15654dd84c23cf2a6dc2610511536613091aea9af31e41a88c3ea9ab0c4ca69c1010ba5534605b80b506ed533e2c491d90a75533617282e70049532e2268462a993006441954c7859609fa317c5dd0c5d128e2ee84a2a38f0d448a191c7065525164a2893d09b224aaa62c47309be455a728c5d91ca1530e4d784df1359519e0a68dc29407519c50184df13f5530650494bf89b228029becff126fa370aa5ec049025552ee2698fe895af46bc56b40f981f203ec2e954b98a421962a5bc0b9019208f2a5ac1050ba552ce173830e843b089c10e54b19fe20a146e154af863a0c3aa56c351117b22f426e88b6a63f4c7c8db54ab86a23c72491c4db124552a623b84c2a7c74f8c3bc54a78b1621b2a52c58b0bf1528e1909402a69b17dc8db934ca943177c67f549f8b164c6aa4ec5e111cd526e00c8858a933064c2635497829245caa4ac5250a5e13a494a54938be61592a48c47108de31f2a20d4410f45523e2f294870c5946d62f284df08e646d431652ab8ca6124c9554371868e0dc40c5833ca5fb11c497e52c188e24b02a46c45f08ba0332a23d4472191522e04581d6a913064c19e5487a366123aa23c7930f221e6c39f87490ebe511a3d8c5dd0f61521626b9424a907064c85354818db61c22a3fc7130ce951f626b85910c95493e927876ea8f75104372547987a6158aa0cd419083d4dee239937b09514ca69948776a8ef0d34a3ac5e508e6137c8da9142a8e71934732945d09dd51c604c86c8a56f4adc8a1546f863a1842a36c5bd09513eb63b791110e823eb2a35c117217551a68e884d904224bba901c4db2405519e26d84dd13f14f7e26d93dea3f747ec2d95465a186518ea28837aa72b1ccc1a68779272a37faa30c2110f8d517e06e81d6a8bb19346ff845b1cc9486e007921aa6f74dec247545b88a613baa2cc19327e1515e26c84fc9d1b045c7465455822e48aaa29c5392773012c13350cd868e4ee2317c5fb219a18baa28c6670e194a162f09284a89f032423152eba5d6039c06582d4a89b08444cc544b8bde1912a24c591069a37faa23d159091e51160a384fc9c73175471c49239246129aa21c5791219510689c84a8926b24d4892543fa2921442a1ec60f063e125aa1dc75f0f0150e6a0b9437808a0752a1ac3c522e150ce18e8614a2d745ac1e8543185f60cea9fed3fd098d50be00f802308f144ee08b913aa51305c494453e580464f92a16c11705e550ae05c84f4a8531ccc3da8632a84f0f1489254258b22190aa11c1170fd11c5e32d87170795508626b8646a83f164426b93d2a83b135c321541b84220e02a0cc7370e854b6623585faa1b7436c96c541783a2075406b809ea82b003c01183d0a51b16f48b8489991321bbc17685c30b7e4a32a09ccd5078a32daa08c5810a71503e1e6853ea81b16342fc4f1589aa026478a52ff8106022405880bf25fd502e00c87da8027021400993f8a7cb007c23c93e4a8130bac19d4567a22e159aa03c65926b150160729160a807050c1865401a3a2136449153ff88a6115487e44ab89f63cfc25553fd88a613d29fdd3fb180e13645ff53fb89ba136c5fb53f1868e4fc419e81ef03a138ce2ea8e32a7f30cf419f808705d5) (ReplayFast.packedGroup 6 0x4e8446e805b069a0d440af82e311811efe0f388ed00b2015c0ba81ff090a54e44aa805b00b213f43b090cb1c4218c2242c8ed2a7e4dda0f3c7bf11d9058e06280c109ea23b40b181e709091efe3f8953d26ed121602c805702f63b8ca9e908283cf058c06280c109ea23b402e805b00b21f1c30b87bf0baa177441187912196204426e8631275e429480d8f5b1e0a0adc2428f1101d6079c0a491a5049a48623dfc7c702c6031406084f500b2015c3df8927063a1fac74780c1016642aa3dfc8ed00ba016c02c8057009a13749bb93af214a406c7ad8f051ada1efc014814901d61fc40bb81ff122212142f284dd0c2e13f43b187610e7e432c12691250c620e9c90b925a8f8f006447947398b161ce20b1c16312560424476805900ae00540048915025645643a2873f0f361d8c3f7817d03fe1f1c27e47ef9256432418e8954836f064c2e8833c82c7042406280c109ea23b402d80150012005c0958145036e13749d793772036420c0b18fd301a61fbc15b917304ce3fb23f7c4dd0f621dae3db8910836f0054004812b025a23b408480c5018213d40c2888d120e1fbc3b58fb32a720c74267805b00b2015c0be81b7108e130a3f7c9190ed74ddc7d989268e2b1eeca7541858be2061231fc5cf0b9a064c48083470c7d06163fb87150fde4ddc47685db030a24441f0c46f26e612320c2c7f70fde4ddc38a81850ed6031406084f510ea17cc4a583e100b60164797882712aa226c3df88ed00ae2444aa2814512420d341a98355061a4f340b58fa51d8a084c087918a92434ae43db900d03fe042417f817490eb1fdc3f793770e2a255444d901711da244423786170f7e176c02685f312960f7c2a7854d0c5a523c3da87b90e7e1e1c3af915901e60b7c27e811b2655209e06280c109ea4ddc4aa954711d91fde38a87ef26ee249a3f7c5ed0e2a23b42f895388f8f017402c907109123d123b5c8ed11ba4ddc2f488e109ba234a38ac1850e2a1dac47688d309ba17c447047158ed61c542f889188e2b1fdc3b588ed0e2a133c2ed85fb0f261b9c3e39099120e13742f889148f8f135c3f788168e2b23b43fb876b09ae173426181810f8e083c47684d70bb617ec3c986f30dce1c543f7c4dd0be21fbc41347158b9a1c54194883a8e2b173438a835110751fbe3f7884a9077205c48088b68f8f176c47685fb0f8e1e6a3fbc76b11da17c4aa4888c8ed71dac47647ef8b9a240446294d910e91dae2ed92d88a031e6c3af82130a011c562f8892a8a8b133ca2c44a383260e4e1a3833c830b176c4769543072620ec2f8876b0a8a0614495893d0fee11cc86492850f261e443cd81810dce1d243af848f09fa051c85391b1118906162a2876b10760e4c4769543030a128c2f985931241061638a85f30f62128c15d83790bb606142c98932830b43243cd875f22c61e443a487930dce11cc94284fd091e04cc0a391b103091c562f98f0b0fdd16ee1ff85848a8b1dac2f8883b0726550c6f785db0be60c646f1834d06be54143d885f50baa24ac48a8951118a11bc7e582dd0e7a1d1438a87490f3616ec2a285f69bdf016402b801500120c64a9b48118032239a3b5c8110302031406085f109ea20ec1c988ed2a86176c02c8057002a1dac2f98def0632378c1a6835f228606643da82290de605d41948109116e1edc4584def8bea017402d805900ae0054004812b0932406c7ad8def214a3c140a48f110fdd1dae2ed892b122a1dac2378de3288e1fda3b5c46f0baa176c1a685f306be2544462861b05ba0ca437a87950e9a1dac2fb854509192046aa185f51076031406085f109ea173426184cf10220054004812d072623b402c80571bc60d3418c81751ea207fc27e87630ec21cfc865915d1f9624aa6f1c05b00b23bf2408c015001204b440884991e0922f60c191d0907717c441d40f381e603ac23e432985ba0ca241dc39311da550c2ed93a3125620ec45e82dd1d4654f46f193229d470b742ed805900ae4c8c08487ab2a82205a41dd3a31232135c1c995430bb61734480881711da0304059805b00b2015c00a800906be0c3418c883b2a7a049411b81110412360c7a782811d454e8e47684dd2a860e4c86487930dce1cfc9d188c5235e097448a95339f3a44929d1d54311da43243c9873f09ba246426b83930b9a240441393a322b224529d1c1191229412e9b789149f97016402b8499122a4564084811902ea08a44134f5180b2015c00a80092a6d378e08b8906912f11bc24643938be223b444680c50182017402c805709ea228426e88971ea2378ca9987cf2746052c7e58393209554ce02e831920e5225e476888d1142137406280c109ea550c2fa88972a96016c02c8f2f111a0c64a99554b91da223445084dd00b6031406084f50932406a44bcf110be6225a788c54f1e21550e4769543113622349bb85e92a93137445055438be2550aaa3c05d00b6406c852954723761ee2aa2c8ed2a72031406084f51222005400487f10256126408b8f04aa8723b42f689552a72031406084f51222249c02e805b2a8a406c85295470f6a550c39f936f0fe1551e2ed862d0a9e17cc4a555458bda1252aa0c2292a81550e02c80570f6a1ee439f875f22b213f408481ff2a830c640ba494587e6425a48cc8ed128a137426d8918aa7f0064a9d553d8fee13743f5553b91ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c0664dbd82e620026dcc1030331365e6cb8dbd1e3636e2852c0f92979427e07087a49b7b365c14382831b79412e2c782aaa037185c30d8c2ca02f17b4a37500d84223fe61cc84fc9fdb0c741864fd588260d3a7e9c0df02e601da7e5c49309d93e966f583f5213d38761a88e1c9f430464888491188e2044c23e45238a462442794c1111e513d8e269920a9ec3135c9864f5d89b21e827adc0bf0176022404294f89ea318843118df09e8b45642eb92929e5f11e49884f1f8b1a438a78ec08f083d0e162b683f507093c6e14282871fa9384e1719502916b384c45a4f17810e02141b792ce9e23069c10b4f0b810e02141a2833e9bfb17bc6fe4f0582e64d9a086c2e1021a0bba77ec5c50b0d3bbe16685869da311548d14ec582b60c42125c4bd22090906120824b05d93b068fe84829d5708c42944ea9993a046453a4ea3885a49ba550caa1023233a2750ca8b022e293274fc11914413a6606c81d69d2f26b44b3811913d9280e50194c114193a1e2f983169c430d84a2e901d1bfe0d14328951b27e5387e2cd85869c3b186c8714e11861e0c4c0fc94d50285382e1bd8591265938062e983070ad537f62cd85629bf3166c5804def8c321dba6b9c64d1ae637fa6f1c5911601375622d92e09b67102c6e04da183ee53ea6ccc5ef0b3615926cbcdcb1ff20a047f04d6d83c207947ae4d2785be0bba0abd0fd02ae37fa4aac4db27a525462f294872285252e07581db22f9027e26584d3033500e601c809e927b44942379136925746141a048e18bae17644d548dd92562374470493381ee03ec261492b83562382493c44b07d9248626d90cb227251b431649198a4a039429448ed91da06a40d28e1e91db38440d58f62916b23b46fc487b90f622d248ad0e5002243da488cdfd1d3e069c75749079d2e069c75448ed9d56069c74c48e19c3a069470748dd83523d82469d5350b65233601e93ba918b163443648c19baa052c7a248b79b92052c79b430384fe0c0c12b48b181e204e2452c0f9024922861a481d291374bc414e488d83ea0cdc92c48758942066a425d2f1225d0f961d6843f07c920fe013806a907702d40648464904f07dc0cc427184e236646c3481780fe01f47054031834e00c4049480181c201da3fbc9b1135a13744db47f18ca614ba3f7c57f0a751fae07e94f28fcb00ec09547d981ba08f23ead39b1e391f3e16091f121e11f1e20592708f7f132c27284c28f6309ec13346a18d421d1a111c22306ca0e6a3d5c40f09811dae18c822907351c1e0258f228d8b54b441146a5894a3dba34ec54f0a9241d2280c1eb010a03948c7449d8376066a243c02901da069406981870d4a01aa242c0dd0a5d120e21f83ad07c50e1e07681d9030d0d3e70d926b026d09d6070850b2995027606d8449084a0274008841084e305340a58e86849b0f6c6af41858e7e1c92026c04d102104560849398821747848d8406d869a5082026c15f018202cc02684d726ee01b411e8499018a3b0408540c580b2015c00a8009070d01b602684d701820314277815f00da19449bb88ed1d82042c08a889b21921e6c3af91631002058e1a49390822b3b040858115118243243c9873f26de22c208acec1021619449c58911018202cc02c8057069e36848549391046d042e3e787f1030a1f52036ced1009b057c986815f281623b475c804d042201b2026c15f28163ae4026806d9d8222949c588cc809b058c05980c1047a502c02e8057002a002428081630166030411e849d02be502c242805900ae3c6c6cb804d050a0c843068f24809b058c05980c1047a017402c8f1f0906121c02b8d971a4e23b40af940b090a3ae424e85d9003201343b5914b0e161c1c34e824d029e045408587ab00da19b4362827104ea02ac1ef92c88f57016402b8d970186033c78c91bf1c011dae0af834d203a1262280c4891b6605240958eaa893b017402d80591e2e12247d04485a61a0304059805900ae0054004823d070f04ac747434f8bc23bba0c2d0c90f261b9c39f91af0fca0974a99416382be23b49bb81630fe21f3c864930d1d821e4c3ce87d90faa1b9c3888501235e126402d93af203645cc1a7837a82c7057c0c280c10166016424e9083275e3d6c0a58fd3047a0e5c1c3864682bf057c0b188ed0f8e079e0f390c888d7034c09b8029107d079e26e846a82c7057c0c2888d02c604240f3892b0bba030402d80151dde4c0445b4163830a057c446816303cf24ac46988230f3a1c4406280c109ea241c84c81e7090a0dec469805b00b20d349c294ac890b016c02c87b1069a0d4418b85d11075079e49588ed10461e6c3af891909f5058e0c2816302be223449588ed03ce11ac41141e78bea246424c89071f661eac40b81e7099e08a488141e78182016c02c8057002a0c649808175045206620afc15f090a249a0afc8ed02be226c45084dd26ed057e0f3815f028a058c0c29545028a031406084f511da02cc9bb891909ba1dac11e88e127920844306884b271e045c48a476b91da4ddc26e8145018202cc18d93a9046e133c3df86f50e82412a0f3cea102bf058c476805b00b2079c0af810902d61fac9bb8955061a0d343b547ebaa7e23b23dfc05b00b20c34189834d0ba20b8c26188c503020ca20afc1e702c6061447687bf0032057ca9d937682bf2554a9c83190bca) (ReplayFast.packedGroup 6 0x554623984df09193c460ec8f10aa9f16342d6525b81ca496a243c1d9090d478e2f291e2806303440184d81887e3602aa6c0e729a53aae32b8eaa8f4b05a43d2520181ce480209ec1ed027937ee0f68dfa907f033c41f4387834a0e1a111c3190445004e00e80128dab17d436a45a58c9e169240bc07b102d06860f981a09d47036c75154a1868e5282a6ac2e729a922662ec8898a6131634984506b8bae41aaa72c47529c9510e2c694428027002c00946d58bba1b52121c4cf0485552e88683e9086d55262ea85d918094cb625e932ca2a3011c8a84f1181a23c42458c1e11161211e2e68846a2c7458c84e441588e21e349318759082a129aa52c5df2949551e107851ca74313749d05545837e3c1aaa1c7330ec64c2ca4284faaa8317442e693e909763822299c5330e2d04de35f8693026d067e328819eaa7f177c9a8545b8b26516a381c1f10e054eae1a493aaaa7b162c2d5553b84f6096aa9cc31b1c4154de18d894caa6b17941a891c90f76450aa99d51f02854aee32b84d306924aec4a6552d89a2482aa8dc18328814b5e96b85f6a6e7175c9b94eab89a63aaaa85c58d0edd540ea1383c50e861ca485e525b889e496a477c11311dd46f68de94ea9fb71794237848d0e9e3f6aa7fc4e521f953ee2bf8ec2a9f3246423285248903046424054f3823206baa69c44f08d1530604790d5055952c62cd8584a82f0d1c2678193282d52b62c4858528df0b1c2d4545ba65216aa9e2c0e304793eb614d825a8aa7154c5bc93c51f594f9e16e82f09f5b2ce4084861716da516c7d653c5a7ce2d6c8aa855316f217b442d88590b162dac29f90a500920f34a6693c4a7cf4f9c2f690a50a7d4f9e2a98b7928de547c5b98109278a2db45b782e30f6e0d445a545538bda2ce432693e70aa6449c761860f155e4d141688d9705f60bdc80e85d3201e125c272910a8aa715fc5ba85ed01f204249a285530dd61b9c3338709295a0d341b3837b16b552b62b694879bfe16442d845538ada264c32685ed23620bbc5a585c705b616fc1b790671bfe1644a43915516b60b4439188b7062e0e0413485530e15521e2f6860d0e460c429f3cb6f02120c743d38b6d22b21d1c377874102b22ce4a2d885b10b24f9c1718b4b0c361dbc2c5853f16d601241e694cca7cf17b42e993e723622d2aa37c31d06f251b61689036a78b547c5b9831d0bda04240ac8b6d16de4f14188546b9f3e3cac0a58dbea8b7176459c48bf8bae22faa2cc1a52289067e0cf8646a88f0d840cf93e8a8430d3432553f3841e47ea193c34d064d054e028804f02a54ae62ec946aa4f707ec27a4da586a218c23e0c6410f8236941a4845b24f64ae29e9c6172279369616681fd0c821f046d2845b06ee064c27b4771803223c43b888f2a50b076c10b4da583a622846d247c1899e134c3e04487829a121a532c111022e29926eac53f1c56010c94245a58bde13a42d28642833f19441cf839d1baa19120ccc199033e07dc26053cda49a445a8bfc0b722fd42a685493cd022604644d953cd93e604445f853c981ae02829d7c657252d4eae18c92fa882b10543d052d388824b4a020c1d3008207429d4c047008607529d1c0b1017608ea9cdc0f703354d3e92683eaa63315ac2b485910ada127a977c4db25de12a2968c023053a0b1c1354187806603440d392d1030d427e0b4909ea3970cdc3554f578bb2438a679c57923964c620a0c14105c63d5a193c28f064d176e2f08cf1269e33cc2f085bf0bb6193c322834d06de0d9c6218c7d06f61c243798327271f0a3c2c34cf399e64d3a9c4d4630b594e162c5943490c7218c19d5373822622fa679c5e10bbe166c6794125804200440925027a04e2a140888beca04f044c08b8a469cbb409c72e4f439e863b840a48dd2a68f0d141cf532d83ee516a995c5cd0ba20c42993d4c70b0d15561ed8554929b195c1a4894ca64717b43f58310a343016c8d04fbb81ce43e2460c8c11f754b8e08c938909014b8615192dd8dbe0bb2964c5910b0d4afe377858d0c3d4ae60fe84f4a527102c2c452858136036c896527181b6026a86dc6190bae436a937c61724d7164c985525b859a4b8a91fc14502521a5224ec0f70939409e813829f1fc148e631094fea43307d4a855217a42e16a28f9c395231f036496e4df5880e16121cacdf5231e0e52125c50f049546861278292871311241c44dfb82b6050a6fbc50b21f10e566fa91f31bf60b448d083951bed485e22a8588a3fb095c13f43c187620f028d0c46509a211a2231c51f08c51b5e0ef92e88d8f039c8d0424b88a6092a2b0c44d0a1613ba081c103020a158214ac6c70dae0a522b0c5610ba546b63988404a34b0b949a392c4a3470b9c08093aaa3430b048d6413d82b64682001c5830ac900060008003027903fe07f94d2a31f039c6fd43b7876e4392149c7a9052546160ae8684a2fb34ac194517386f64afc9ec5163a1260fcc6f448dd91ba4c9a8aecc7914d604645e4513792e227da882d105226e28cc08b8a28a26f04440898b3ca20b265c4ad81191319440e26a84329df73bec20b8dfaa1570124096413983c2445435486c1027248fc0c343e392ea25fc08c8958800b00141f150a992da2a2408b8a4a949f52c481d4887910e36ba4b8c9712472293a78dcf1b0422082450b4f1b95e2081c51044f389e6)) (q (ReplayFast.packedGroup 6 0x17dc3ce87111c1620ce2dc861d25ad071e06285b90c3a18643288361038e21fc2728833196217c4454487f838e031443f85cf0c7a3824996858490ff186443f8833196203141b086510b721874454c6450b22166c657856f25ad21fe0e380c5068a194431384b32761216614792c89067002406283611e1654e23edc7db0c4d20462308d66901b407430c8cb10ade32ba0e3c0c50ca2419a062d01b0c36031460a8619184a071c613876789ca4c32178c59b2691071e30d80c5182a186461285c30ece13346118bab101a04bc5a5834914a2308408c91590e8e1bbc0e382f0901b186c3b38c2b0c3618646128bab27a2406c30d85c30b3630a47de87930dce2d2c9ec8ad88ecf186c80d8c1f101a1d9c61588112036186c0628c150ca2192426b88328ecf186c80d901d1bfe135c2c8859b185213ec3b386672a7a15cc56c48338c3616e496c8c2a902316442cd8c290ade3ef496a953c901b186c0628c1506ce406a3edc4cd08c21dc624a8d66838b0d9c0e240c58c3603145d5417b89ca193c294415f8a0650ec86140c58c3630840af8c2b0b86031437382ed05de0464528817b038f098456c417b8c32186c61284cf203619340618626818b186c0628c270e121d8cac6861b2036057c615901d069a0dea062c61b02be0314615415f8c3630842e085b90c3a22642fd80ff84ba1e4c39f8f9c818b002430c861b184a132c80d84e5115a170c2f494ff24b6124c4dd8c2322763082061c347169501668a9850280af543c0eb404d93ba13944f140198c32437200bc27b2925005607f81428013005c026831b002a006400487da802b005c026805900ae00549bb84d702be006480e83611d72239447388a9021604249e0822902e9030632b83492335013647880c111ca00640a280170936239c86487930e7e4cbc40680c304620132061c14501890306a0580c1002e08cc00c88e721921e4c37380c310b24e1c0848eb9129a46c41af88a881870c6400b40c1802e016402b940b1022125400c90c911ca1e4c237873f08fa04240bb8229274902ce26b85911f99017630c85f880b73af46c382811d690056249817a80130514472801911ce005c059805d00b2015c00a800902563ae402688591dc6045c118920510fd005e419877100b6470c8f49061018602cc02c8057059e22dc7d880c101661dc411a949b01860b3c00480171b1a4a8c1a381c7053a4092951c8330ee252ec190405b802e0024a64805b00ae02cc06182cf04ce365a8f4c771009941863b8940a9def0d1c77b4fc189421042743c11720c123ce95181cc91930efc892477190660c7400c88c900ba016c02c91e9234e15b4a2585f30ad616443b8834d1d0e0b8c45483511f8223ca3b8cfc10ee1512e419831d23d24a762c091a6a3d3002400b91e904ce14ea8f4c56d119220cc75c831d11e200642c085f323d20bb4377879d293a17da8f4c05b00b20b6c2df91e88cd3193ca25417d8cd244920bdc05900ae05ec0be487f9d123b742448ee4906721fc42c8109106623c475c8fb311c921fe02c805b061a0d340ff88c9106623c400c929d11cd05ee115817a90b3016402b81750d2a502a419c8c900b2016c423931100320c341a6887f115220cca7488589f83017402d85338b363f02298c5310a6556de2e895952b6b0a6c1a05437809250daad9c5d30672226aa23c34506c24fdca2355b1830650024a2cded128a4282ad7c5850b120b1c44d506b9fb218347ef4d738b3635ca7b2d06b05de170c2e48f64ab5b0f6c81855ab849e14eaad4c4d50875561654b8a9109be2a8a936d3fb2b0a3002740cfd11d0249b478155a7899611e2ad2ce6903563efaad1c08f072942b688685848887111c22190acab43186c2c586e89c2b01ec0408e14a32b01f48ca559f8972114c1dd559d90c6459a723c07f00f60204723559b88e631caaccd4c71df9564eac984eeab2f174cacac47708ea0092ac9c4f70c9e191209bc1370429564691e80cb2af5563e2c585af0b2243f4ac6c4d709f5559eab394aca4b7193c3c4852924b614923bfc77f215614faac5c6170c36316aac4c5d9023242ea431c8630685367e0438d9ea46b039c91a5587816a03242345585981a137c5fc5583862e0c643914f2583be07a479250898242073234ed0890d3a4022ac0c40d2b011ecea6687b2ab03132c27184c4a6d34da40e6557f839a075c26794f0aafb0b4481a5369a6d20682abdc0e708d1391603f807b1c8946e68dc828caaf310dc0348432aaef49946e45575a24a06141fc5573a5623752ab8c25d235d55be2f884e50f1155b62c0853aaad7186430d8bb2aad329d452344fd8ec61c2410884fd22950c9e311859b26be0c9c2c344fd80da13f27cecf9d08f544de22a841092e325c489b8a8d02222fd2992d3250e1105ee004801500ae05eaab3c59f0b0951ee0c1947b2361559699582c9108d29865dd8a61023231020bdc12d02f5409e89190aa94eb409c4f78119135d078e0f18a751345558e0d786b30d5e44cc89c8e5aaac305540338b269d435584750811302222fcaab0c9f512de04644da555f8b2654f2aaec11126e617248884eb39d6636dc792555b8bae17645df55598bae1764564555786a21f528ded1bd104529d653a8a55022e257a53ac119022226fa531ca63042229d2aaac1a529d5554e29d8845255d) (q (ReplayFast.packedGroup 6 0x544275ed14922b137f61b38dfc9ab3356482f4eb986ca0332755c46f02323eaa656c0f7024d252e0a3894a902b08c440a8cad1d55167e2ce859f019911462ce936308a216122b5c56b0b0937f62f88319033d19262cd826b222e37f21adc64903de0d6a75ac5ef0b36192a11ac0b9019208d20ead4f122ce13ac3c4405780ae0752754d167114138961a382e306de0dc4a4494729c4316449af4e09881652c26cfc90106253636446915a9acb11bc9b9479f89a61e7a050c0d90141352674187e8801300246cf4d2f8012565a68ec0092b2932f60049446996f00248a847b380121eca657c0091c4132b600492ba833f00240cf4ca580124642149c00905251c1e00487068d8f00243634c998012538a279c00909e5055e0048156983f0024a0445018012140260ac00929410876004821c929b0024791494180125232480c00929990bae00482ea91ef002496648f1801249d2473c0092529033600480cc804b002401248e5841e0e02454ce8326dd223608c8113134d21fe10383809067083c1ebc58b07ad1f6e27289408f3f002432794948ee30464085456ba21a15aa31ad29f116d139e20584c4896f162c3d044b58b22508220fc49304561fc21f2c4d5012e53f2111c34909aa04ba0e3c0c7016a0b4c11141b7869a3c7a0afc183011e06ca07fc5cd0776567c91b40c58b16498a026c009009a185c0e38619196623dc06280ff081616240db829b1baa0f3c1e69595004a065c3e340ff8c2e071c07f804d193211840af83e5083e29ec5bc808f1a3a028e0519339008614fa20fc617038e186465980c5036e12e43ed43e589ae185c0e38cb70b724b6465e415f81fe118430b81c7196e057c3b841b7868e06dca4c43398012457c9008d3481ff002430b81c70c3232cc47b80ff09ce138c19c840b0b124f44ab394ad1b3e52342a19109225a025c71283cd1a92445c1f28d468673185c0e38cab1946170c19c8cbd17b6547c3cf43398c2e071c30c8cb301fe328c02680c50b8216e419c85d1097634b41c9856d17b612d453d43398c2e071c30c8cb301fe328c26580c509c601342e085b9083e29ec19c88450ada2f6c25ac11925f10ce630b81c70c3232cc0628589295a131c19c92c4883f0024265834703265264121840f0a2a01049fc40ff8012185c0e38619196623dc06280ff081625046d985890b9a17446ea829b079e565a07fc617038e186465984cb018a4ebc83d8ca3193203fc329824314f61dfc5bc8bdb0232023c6918395071753dc8df40ff8c2e071c65185c30b8232f41c58d2d0ada2f6c2fe80ff1ae10e2e0e38617197a031430c8cb31946170c2dc8901098229ec422856d071640545ed438b8c2e071c08c8bda809b185c0e3804d196e328c20f84d70716186465985c109f61d8c39f847b077e3da490e87db0972161220fc04d018a185c30c81c7196618d42308cb70716057e30b81c71946326430c8cb30b8218746b3815f099e29ec25a83bf08f61d0c39b841f011e2de225ac0090c4a185c0e38619196623dc062853f1ab61f6c25b84b52b6e359402184171a391f6e98880c482bf185c0e386191966057c4228d2d0981057e30b81c70c3232cc062856d0c0e090c94b8a7b16f231a4107815e8c6b36cc408404d8c6a0e2c0e38617194618646598cab09f22f6c3ed951f00991f6e2e1913a8c6b185c30c81c71966132c1c58653018a170c651863506620cbc5ed9581252653e465584930f3f44ec4f14635838e185c30c8cb309963fa21c5c617038e328c30b81c717b618d465e8619196603147d98109023229ec12193990716196231dc45b09e918d60e38617197a2f6c65186170c32071c65980c51f66042408c811714f6278c1159398838f18d4326879f038e03143ed84d709ca18ec6ff85910b36090c419888d0c3a13eca1d85ae86670024121930710fe0ccc6ea488d8b86170464e8ea9262d20ce5eb88330ae62b12419cbbd17aa290c59c94e72876553a408c4cd08164a4c44684c48fb718d49c080c487cb18641d683e5087e47da31ac79f018a18d42f7859b0b0a239c25c863d85c6174a31ac8a90f3e18d440886370c7a18943ed48118f3e16149e888f08c7b00243cf8635129a22a498380c50c6e18f4313941110220cce94983cf05360cccacb463b8c7619042c28587096220ca31ac0c50c6a188483346358f3e18d49e88c148c6b00243cf80c528224c1c4728635182a250494983cf0ba20a6cacb4c158f3e031483d9411260e50543d5804b2ad9253624a88a98f3e139432784cb05e222a43c485cd12821304478c5811089239e2f7859b1152192a3d5c0092b2a1eac01248e5a0ce0312469c3471a5d22de27292c690ff13343134833865e189a406d14d29cd1e7e40680c50f3e0dbc6ff479f8c3232c43cf85b90c3a234a3cfc6190f3e32c42bc8afc8f3f18640e38c61101a21fc65690fd1bfe135c1a6837b0f3e1c3a406c619018a20cc658836f101920ce30c859b195e16442b78832901b203430c85a310fe32b40e38c61018a239405a81f1116e0b541b88d35041e29ca472c87f28e522de17180c4901b18642cd8591101a40744198cb090ff17c443f48ad87025144aa7487f8c3221fc65886190b86547c6528c9b13b644ec5e948a986de031243fc64f0c3221fc2b6856f195e166c8568dfc90ff18640e38c610b72) (ReplayFast.packedGroup 6 0xb8c0c78121027e434408356178baa4a3475d925b0e6558561909084a51b17549e087930bee16e494653c18e7e4f02b09ca7512d158462c2959f0c9545960659164ac1f09ec18b553b81f21dfaa59c2e52a753aa6a5987230619228611884d311423aa2affc3670be2067a95bd2b70a652df62c58b7ca46f1e6433387930e5657fa7d7c11926863ebc2fb4bcda46e2f325c0c58b0b1a2e0259dc58b0b1a2ceab06c61b15cd582e26b9156ab73170423d95b8ac13116c2c25489a91214eab03c58d146535f62dc8d7cac0b102c9e894ad2b7a580e2279578abf711eca458ebb2bf558061ed8d52a7834f043994b7da91616348928b7cabff106ca9e95fd87fe57f295bc557256d57f62c88584abf7430c5c754318b8a50c2afcc5c52b3209e490b55f78cae466aafac58d0b162d32415c0831fbe20aaabad1992ae920ae812882a81ff03fc2c455f3a60e5792af8c37522a157be285894106e61e22af6ca251612023c55e55eb946228d4a138a2eabd3101c06653b3a7660a92a40d4810545579e2c692d6abcb168c2d080cc9a1b15cc686548b8b1a162c5bd45a7a9160ab21b4c65106d2169aaf1c28f2bbf0ffc2c44a83abbe2a0c2398a84abc3102c26684c50c6e4f42aefc47108de2a3aaeec58d0b162e0aaedc58d0b162652558c58d0b162ac2aecc0b708d1575e2c995d58b1a4c2aa1dc4fb287616c2ae9c6190c36270aae8d0d90871573eae5853eab9b337467288bd19d144be1e7853e9e3316242c285a3223d241e2f883110e46191a1d9d37307661622476c8ed120e0e526d7c29d225e031c06585a32b26192a138c2711d4a36bc0a48f18ab971ea41c655c584225712ae4c6c31c65571e22d94aca23b11846ab47db89ca1f6c408911c8fd326643f48996835f081c0d755c5840e28e202cc21100b1570e30b86191a15544e12d9512ab83081c45655bf811e345a6d1cf1f13a9052e0a58da31b2955d6312843b0872561c0708ca4a3af475c7cb5041a08210e21dec5d107794b469689574ab7b02dc05c85a88cd7185c33555bb8b1a2e3aadcc6170c32339aa60c5d1221a53041f551e98b1247a42c255b78ca6184aacdc5771c65565e2ac8586ab2b186430d8c4eab070a7490b4f8d83d23e32a2dc5e328b5560601c81d2a7fb4ff4261557588121622a23c083011202c405f9446a9bf47d4abd4eb3889a1192749c08f29bd052e759814d02963a4aaaac4451bbd546ea8d8afeaaa3025c2344db7a12637a41fb90b29b4736dc6d151ada35a1a1aa9cd10d25be1612a8dc4dd1609545ea8b85490a9641daa8bcfff0a8e402aa89c53f129a1622a87d10d276f155c2c251e9858e0a727efcff7276e3f7a599c04911492cae5958b1323d22ccaa78c92729e24392a7fc53726fd45de0689176a9fb40c481783f31b8553e6225957aa9e3156c92654e38052009c1ca494581a6086a1c2c38512895306a6084c8a4af039c92b5409a81242029bfd06f26fe374aa66c46122c5532691392df21f94cd62bf9334a75b4eb42d954c1a44e0ef2a54cd4510d952861ed9574a93b239c020549b86de55baa4ac5f1116d524ea549555236105ee265817aa923162c2d9548d9c0636faa44c5f50b01517e5f58bcf07b62fc2a15d491285549d626c84fa96cb08245b24f4180ee48449a2945e94cb3d0453289cea23b17343c44d8da4ea3032446c88d1b1a290a4aed11d12b951ce2f29550800302ac000441f89a6107a469c4cf11a50ed61da910aa387193c8e14e1580fa3852a28c61b2a354c8e18d9322a7ef185c3d64f5d8c323d7209cc0f10271000605480008dd3186c3744c1fa7ee307a25ac4d7096925764ae8a48a89744945a8544788d210d2705c79d0e221e643338e0b2a9d50aeacd8c70914308c4269951301ee22820bfc23302fd50860fd81f90c8d36860ca9421098a17446d05421832a131aa05c823190520de08c922a870b0e1441b8ddea813374c1fa906ea7f356ac13353c78302022c45053c18b8211ea9d2c16502d60e7a9c3cf1f15514e0611a8526a6cb4d949148642a6ef0f3429c53738b0e16242d084108dab49cc8b6826708f2443a361c6d50d854d262f8830f2b064c329a3c10106214be6ac1830ea53f010c02381d68dab1b54402929f009615b42f887b125754b1e0638014a57715a41d893cea263134c32b9130a52b34742605217a42e161a36ac579252a1b54402825d25764b1c2b68539077e17ec3c986e70e7e4b5617685c908f54b3607d94bca58f15bc56852bb8ade2c4a919c0b724651b0e2bb86c2a56f43bc2c252a385a203a294fc56d0a714a562b6853b0a72012c2f9826722da56ac9e7528387ea363a93acbb506a22f1292dc61b188129b6517858f14d948de2c78b38a43b28ec2c78a7e8a8346a49b38540a3ef094c29d4d0f89b2343a8f4c9351639475e05c80c90475470e2f8837509d6191a82fc1090f6d254608c88be8f6f417c77b413188de13744a887b7256e042409893c6a337132c3135191a65647f28afc21f073d3a7e74f8b10a2b702d4a155153a5061ed28a8c373019945361b5836d0199452627a81f7098d43760088074a0c3122c156505fa3ae4e6280dd30d08b62c027dcc2e306be3ee485341c58632071280ac47328f53f362c794c09f7b0d7c9a34fab85ce545a7cec58b1bdd3c8e26b848c9e171fac18b4ee384f6)))) (q (q (ReplayFast.packedGroup 6 0x493c98d4cab8692194486f4ca983fa23da653c34706de4e9c897829b18bf503c60a44af8b2218ac2c283ff095d308e30f92490bf12f462f693230caa0c6c76291548c2317ac30847bba2961eec31844fd822e13f45b7c6e70e7e50c257dc31b2bfd1c5638a8da494e32f446558ca918be0d9c2f88a7115f6308ca9f8cbc95f729c46538afb0ae632a462f8cab160216445b794d90b1a1df4375553f86320d1464a53d5869252ea655ca71194e4f54655543185de172494c4ca995f632a42ec8a71194e01342b995d516dd32a6a188cab0bb229c4653804d0b222dbca9f8ca9036e37faa9fc58d2a7d50c65388ca727ab164c2ec804d16de57545388ca70ae62bea64ac2e3286204fa538d6950b222f44538856d0afe2bec6548c9516dd4a3e2ec9304992b1634af3928f0b5929c6b4a859b16de32ac57d858d17a21764b4a8591009a09849ea8ca929f6317ca808c2305c61ec464a8fcd14e20d1c16ccf1f05b2435a3d8c5f326ee14e41e793cf0f6214eab4acbd116de42b46548587051e17cc361856b15f609a413090bf29b61b3c36e50ada15a3d52b07c5d10b9a583a616c0dd24b929ee5ed91af185929b65368ebb14f55456a8a8bbc8d2f03ac34b56938bda0c827f9c4dd2a69157e8268dc5050a3fca181c2cb06060bdc2af569180aa020421f8682acc3565c29956598106022421b4da79ba2375c2528da68cc736dc92186629e8f3d1cb2c5605899a5812884d5d510b2435a6d9c64f048536861a384cf081636cc6d090e722114e862c493a1223d4f2623793849a6734cc9e48d18a91f430cb3090bea88b137423791e3291e1ed43dc873f0ebe51148ac568f8af616cab46c2811b9e497c818568ba21a249c8b78432ad13097437456878b1a435cb3095d4a177176485d52df8aae4b7ab42c57f0b511a3e07080d508690016347871d091211140028e74ad0750bc887568183de07c480e5365a49a4d927edc4df1fb559fe2cd856aa3e3032c8f85381a44e0fb44939380a1eb4f1406390f488234364208448580ee0384242567da96e3e5ab3dc2bf1bfd318e4b9946512f103fe6d780fe94c7298c104820718c556de2f695b6acf33b746c483f31db55536aa68156acef489c96f8642aceb113c87e5673889e16a2b38c5f106ce3aa498653fd899e4ff2708c5cd1c214bce31092f2acdf3ffc2229006acdb25c42c990a88c2315fc308566b8b3a161ab34c58b2a85599ea7694c71bfd58ae26d962aa257164c2f184d722554d1e9a385d2accb0f1485e56638816533ab30c56d234d597e1858174acbb17b43298610a36746cc7ac5103a552249c8b79102a83b1e8caea87490b2250749e1555f8ae2557ab2dc61909b212dab2cc53f08163c62b2bc58d168d59562c68abc89df12e42775623971a2e5c51e962316b13e967d290b6abff0d24aff5653877e42f2b05c59127a25842936d26d1eb11d3e2c685d72baa1e342c8874f2c1549ae2c6857324d5594626e92b4ac9f175c2ec8bceac9745bc29c52b589f64ad47ac5175ac9617b48ef91750b8a5664ae7853f25265052b26c24f2b31592e2f6801f2c935664a6a56478ae249bab22c58d2209565e16195969b3f00f40ae8d9ea3fb09fca1791fcac870f341e78900a3a333b408c8aa49e7f474479f9456ac83046458a563f971a046451e52ef88e24bba9fac59b27e958f61b19178a8a3135ca285175a3be45d49768311018e050ab06c6172c1941068208460a78f06ac15651918bda46441864907803e0b9448343298dd61b940e786f1055a4f1c194560383060ca2abcc0b9080e580c2c2532385c60d7c99190a688bb02e4203845d2af1457e1a4836522bd58ee1a88fbcaaa317b4708c5d11c214ca62f284df0cd53ef6994954e9d8b0b8c1af8ec51f79496e30b925aaa13185ca845153a2a6478a896ce2b1e1e554489656378bce164cb1b5271808649c2b05d0fd08de582ab1cd10d2a9610e2b1bc4dd0cd558d62f896349d33102c8968e2b23d2003c93842d585aa43d474c443b81c210eaaf7d1c30be257bab1ac36f1a2957861af8d14820f041c14c84070439041e1a384d5020d442688485850b12025c00455c7ab8e16127c6c409004918ee7a383470c753d1e26a83471e8e189a083c123020e58ca7a3c1932bc13c3e2038585080e113c88141e583ca3e3478741e583c207947a3563384d6161c14d80248247048ca3855e98b0e161414c95e88c77135420593d11b66368431d418d89aa102c0c684c4ac631e64b17c667292139deb178c148a9f38f42a78e76ac5f0a6c60f562d971e426451f562b89ba2a3a7d6c2e91f5958a61478588a2a3193c8e185f12bca190c9af84e922a135f62ea87090e1635f439956278c2e1dbab12c5910ad5588e16e8eaa9153045c45441318bca04c2a20c61928814d261b393488f57585c3d5519583c246529d0c0cb2acd29d62f293a083c7068c0f141d9834629d20c3c1d9030d58869828bacac3f18645a0561d8b3619a2b0dc6570466586618c8fbca51f16fc3bc86e727b149fe93f928e82e70e140b99080ac2f021404484c4abf70f149465295868e4e9a5bed4890a7e14ec2f986c32a1e2df42cd93f505c60dbcb0892c496fb0efc2fe87930e7e2df494a82e32c2d4a562fe87990cce1e4c39f83bf258a11b4afd4f0b929a4a5209fc2e31e160cf2090c347020f) (ReplayFast.packedGroup 6 0x1c6480394cb08260f2a07bd003200a4c5c84f8dbf01a604e47b7812d01ee19b438990f908c211a44879007089640047ff84132a3103de0188ffd200a427c6df802d00e203dc035412d80623ff4802909f1b7e00b40d18071025904e60188ffd200a427c6df802d034601c40dd812d9c6204b404986790ce203dc41f412da62e104c20b944f2466329480040f780624c5c99b90ed200500c680280311ffe54fc801842120020eb42168e310856104c24b81591e56523c6df849501ee012409c9007091229c41fa90090c0e189c09681a3037a493c7b74139a0064c5c87c40fb9b7e01c42168e31084240040a483f5201210fc1d680fb24260f9a07dcdbf019e009c20980490e3e19dc04981a3034e398c7b740f7a24603d479580f701f600c47ff9005092e12540b48dbf01f218042f4900907ea29c424490070f8e13b2018c031215645bc07c85eb211d00c60189273076203e429d855b07d500c6024812b200a01241d883d10346070c7b78071262e48843d2815902ca401c0f28dbf1e563e7c0698139006214dc8b784950bd64aea018c67b01a6013c03e8413262e3f5c29d8031078238c47f8900b085a254c1698443055e02ba0e1c0f70efe01241d883d109aa06ecaa5416180e213b4501900682933b0441f4071a00a173c7cf9317028a400c28f80712b0e08da038c5cf1f3e400c28f80711c624b1c6df8027019e4c5c0d1846908c210f4225844908263ffc8008093075a100a09ec3e91ffd02660b08f9e80e3400c2e78f9f2312539404c813d1b7e01c4802413da006173c7cf918903863afc0e481491e56401409e92451fe15396a72953f88c2400aa72c5cf1f3e481e9039002a313400c2e78f9f028a4c5c8c48237240f147c8025189a31236fc2e78f9f028a07b47958149240d16562ca900aa40f481c75f546b8fd63caa2e7c5cf1b7e4b1e0a291d1a62e01da2e7c5cf00be07fc802946b028a47440fc830f0bda126a8e8c05f03fe47422e7c05f03fe51ac0a285cf258e5392092c0f5297a3ff4013805f266e443480190e50fd640040928f6f03464c02a72d31705a63fc2a57d005291f05a49a253dd890e3dba9b0c4a126c14c5e98b9002a30306ac8c0952aa6a70574795531781ce3fc23cbc1590f2d47460a2946b029a474291cc3371fdd47463cb8ebea2f327c41078964a1d319349ac507b8b2242b27d1c40b27a2571ca5684c5089e55143134f65a2da49cc23c4d7999da14ea689c7092391341e130950099fb17c480e831719221c8a5d3c57f174d0e5e1cb81d099db102c9d04cd78bca17745cb4cb98c1a4122648c5ed295d3166b40823c83e307c49e24c0f81320f3c21c47aba0f63754949829b079e1eaa5d3c5ed1ed20f3cb2185d31a5e56aca724aa58bd6183a446c88d13b229bc0888bce91ef286c564811112fd002647b80092b25253e20390e90b0919aeaf985a8822b04545528ba719da303c8e881730b5f163420dc8151f4656220b9c5c10b864c5a08ac173129e31641a38c91174e163408a85890b0e0ffc2c8866b19ae16bc3bc87830dce1cac388841b06f60efc1a6853f067609749ee8c0e8cd704542c38591129e31645d3866b0c76341c60786190bb24c2208acced051e303c4a78c59174e16340b98c9119721bac38692ad070218642e181ff1a0e04541774cb9839e199ca47466b981e19ac2c68ba68cd7253c62c8cb9069a0d1c6bc8d1305c60cf40c08cfd1a0e18642ec87a322724d4c33584a89b6715b4aa74d7989a6253c62c8347241533f61a6894f1dee316265cccfd1a0e32e44a78c590c2e36cc6894cfd8c3232e62ec817319223c7c5d34b31869a1914507c5910b5d253e5d38c0f0b1a578240ac5d71ec919ae26f8cfc8653136c7a695fd0cd505ce0b9862106be3164a9f8a0f181e08a459888150ed60d345d382dd04c24f642c68328902b53dc0b9953f141e303c114835f18b233f4676810b021245e491c4173941e54fc18c822906920e8c0b98b31197216042bd94df210105cea9f8a0f27560d8c18c822906920e8c8af835f18b2186c4a7881519da32e467e93c919ae25046bc9227166216042bd817324be5022507cc0f06be316416e8ced141e44ec67e55e1abc21ba2a9fd69519ae162c1af8c592a7e303ab4ac35f18b2303c67e8aa52d2a0efc9718cecad2b2a9429f8dd504ba341c8d7818308e61b9479e91392d0b0a3caef84acabff098485f55e184c22cc2a9fcaa50c360b747d08cec9cb71b9c3a98e5aa8631374a73541181a647129ced5bd00ed4c6e8b6853ea3c703fc329852509a6149ca8f91550bda08d48bf96850c1d03fe3298525099613442f4901d0f4e419c17a85d3285e03fa539c55905964bb220ccc9b17a60464539429196122f9c1308b8284bf13749ce91e2812319ec20c84410102034404880af04be0a4486b524f804e033c92753018752105c927d2d328fe024a924c16929794756005801d07a1452eb1f8b46845b08b4066435f86be2f44ab692bd05360d7c5e88267009650427dcd29f04cd317e8978c5e86bf4af417190a706be17cc8a59249063257847dc93ab031e1dac114918f2472572c8ea853ea49349242f9835f068a1614a678559027d492685382e30be6174c08290d908f2452e17190a7229612fc962514b8be6429c0cb8195260216142ac94ce9d8b503c5be4da58baa)) (q (ReplayFast.packedGroup 6 0x141fb93372012112c9db83ec800b014402f9005014e0abc0138ebf1ffa00dc07d81ff00e24c5c03586730d8200147ff844b21ca0074066809102ea125c09381a31119001603880271d7e00dc053806b0cda0abc067900108824c5c93380050a863cac0488595089e19aa048c0cf200207cc3528164805f029c0138ebf00a23ff401b80cf200201c40178f2b012236fc07e8fff266e052207ec2af262e112c87283ed14e200741fb923b20123fec2ab82bb201502460178f2b1fe240140ae8052805f033c80080271d7e54ac0488dbf005e0492048d1150ce61a4c35f80a7055e009c75f80511ffa00dc07d81df00e24c5c02f806b266e112c23484f90122086a028c0fb03be009c75f8071030e014479580fd2a561a4c35f813d055e029c0dd413d81f6014479580fd004e3afc07580cf200211040ef808100e246340698ff124be36fa07ec489027901460288187019e400407d844103be020403890eb1b7e013c06981c31ede07cc0e49009200a0fa407e8fff09420eb47db81a103965044b4884f909b21c841f385430b02181c0f2d35908c1072e0429317055e0334227900b05760ad491c8ffa81fb0fa47ff90eb03863dbc0ff80fd019e40048758dbf01a6013c0c380fb0882077c040807128221a0427c872d1b02104c23040fd81fa07cc0428027262e0abc066844f20160aec15a8ff11ff63fbc91e833725ce0d248c7936883930fd409e41c39b7e034c0138ebf009e061c067900101f611040ef808100e212941c386a90d4602bc35d82af03770854048c379247a3fc2028c187200a06ec7b7808500a207cc04891851b7d0246067900101f611040ef80271d7e01c498b804f0052034c035866d0ce61c7438986d70d820abc10b80cd08963ffc1d6848309b21012028c0fb004e3afc0388f2b00a236fc01480d300d619b4002813c80a306ec0ff80cf20020144718842d012229c20ddd00501f6033c80080271d7e01c407684a5090e0e1c6df86a70d0a1a4c0ae8f2b1cea04f20c3c0271d7e068c0d58ea31c6104b620b8f2681f703ec80241259c0638c207dc0fb200d047606880d3291a38c207dd31720061134234850b200503de8a484ec819f443408e8e31019e3e7c0138ebf0356400c0968ffd006e40140388125082603ec6df933701ed047608e8425200504760929002806300c48e840cfa00a4c5c0678e31200611242128462819f04b48029003030e033c8869336819f009c802812d1d7e033c7b781a92006061c6df8ffd006e01c407b84130239061e0b78800819f01ec80280271d7e01c40bc8f2b01d6092c80381e920061404157910d1ffe59bc244918d019e36fc7f8816f00a504b6096900282f303f46fd4165804e3afc0f681f327ba3e7a0a4cec100d5049e28f81271f3d04b62108124823b4c5c80190050892118a028c0271d7e01c479581db005e01442098e1b091619d427c8713280236049078ffe80a33cac01781db004e3afc0ff807101223ff420b848b09f20142048cf2b004e1a141f481791ffe09d4a974051a62e4854a659530805f076c0138ebf01d601440d580d1005e020403893171a7e3504a9591810d22445427c86770d16386c08e8413082e3ff401f83d129960e9480380910cc103ee20983ff0842109407d8ffd1c6219e433d867700f6034434986c102923dbc1db812c8293009c75f807101da3c440c393e111623cac0ae8800825b04b40fb84bd0ac104e6a958f2a825b3ffc02a80271d7e01c498b90072cde077c03786811b6a0abc79581f31949049e03884f90a16085c0ef9006824b112498b846481f7009c75f8413084a386c7184099894213c2037c489006251aa019c0eb1ce900c62449353200900b60ae922c804f4014018802d00de009c7fe83b12a3a1344b1c4027a62e00c43d28dbf00de38c401380cf00f6013c01684f900e2400c28f850b08963e7c80381df0132400422083a9082e03ec7b78085024e25140198731024a1a1a019c379200200cc20084a127361b2c7f84127819e009c07d8f6f010a077c02793170d764ba4092c2af019a47ac7f840fb834e4c0204cd10d005901be98b803326f100b68018fff262e00c401987a50a3e142c7cf9007005a3ff4037815909263cac24480fb204d01be0198ea31c620124018850b200e147c7cf851700e2549c656812708423dbc4999001034e12944b4402d8062147c7cf850b200e077c98b87a51b7e034cb378fff00aa13e403883f3005a01ac33686730ce200143608f2b128a03d40ac814324461f748e18ffb0d060d4c4f14033806638c40e5803100de400a019d00300663dbc0de803100df3adc802403380de3e7ca578dbf004e033c0198ffd011600c426981a309f201c498b81811e22074c35f86bd0c461a4c33b80930826400c04c8eb30a51026601880710a165494a8e900702b20ec47958fff01e239d2037d207006100ce01980cf01a202646df403380624c5c802806f1e561e9401983bf034613e403893171b7e400c28f8f9f250a1afc35e86710cee20fc049933708264b6a037d0050062068c27c8071262e03d40ac8723200e01bc6df90030a3e3e7c0ef82170d7e19c4092883e81ef20fc06791d28063401401891ef1f3d00c607b9317200a1e946df80d300623ff401680710f1e04a40ac8f2b200643947ff9337074e01ac538866f0912) (q (ReplayFast.packedGroup 6 0x20ea0c6c0310a5613941e0883b031a1f6a1e0c3cb2ade525498e802f00624e6429582cd12821604aa941bd8a9e3a120b5c4e5099611242278634805f132c272802f12661dfa017c64f099600bc2e687bf037a189a017c02f0f7e06f47b1402f8c9e00bc0de9390805f1744018802f09ca132c499817b098a102c92383c102d6056418992ed0a7d0f068e0853e80634c742f883c100620f2e272864f20ce1d9c1a5919a87831684a4a43ab9d0611fa15dca65148108fe01b823f29f60aea11fc8e1075608fc4d1861b13660f2caea898c847f26cc1e582b5006e08fc3289297099a26344d786192ba90eae01b8de3056900de01b82bb857626d201bc3ab056a269c01b89b31356238420189ad29920f6c1e083c985a2351a1e0c2b5135a19342f4941d131908fe1e089b5056a0f244d48417047e56acb334417878200dc4da423f93660ad476189750ae604044d1861b047e0d3420b423f856a162c6ff8591047e16b220bc58b134a518c2d9423f8cce4ab44d54101a6220dbc171823f020233f21e4c3c1136a15fc4d989a7135215b44d5950313590f064d489ab0d86162cafd89a6856b100c15a83c1079226a42c588e124de26da201c9a70af625d21e5c57312e90ad64da82b5136e26d42ee83c91352162c30b85f8879326dc4d685e5079226d415a85f711c21e5430b83ca8803543c2c043c9936e0f244d3865309a200dc4d983e7135a26dc4d794c3236653121f3cfa32c090f2ea85898c879326b42f286290fee26c44d39129256a26d41e0c9b3006f269c01b89a9078235cc4db43c18b1626ac4d6846f0c2e50d21dbd16d279500de4d687d1174e35cc4d789b709be15fc4d389ad13561f4401b83b713524ddc0f68c98876f1794a1383c50e7a24f486583d327d618b201bc57f13560eac696857f0fa214e41df8ba7006d0eae2c6898c875315fc55243a78c321cca1ccc11f22a10e1e18d8b011bf219341b38337ace2241ca6342bb931a163448682b58aee269a141c53b03da1b52140cb47171a452c40a424b8232205211ec88d21520f6c74b4237911a4e3210dc3c514e1085e0f6916a83e721ec40441eda8a614ea0f4c00d21ed072e1418d76839338b471e82811afd070e2f193da8377171496741878b1e1dba0bccb5917520d445b34165aa2e1a720b0d14d259d05261078b5e827b175ca84413984ba3aaa096c4bf218d049e7a38dd4824b2cec75d411f88be458208ec4df08e64f5cafe84a681fb0e64a734037a4c626ba003c0370756197400387170a6a1a441ed8697092103ee26e92e481db1b0c2fe40cf8d8601ba056c77d1b0901ae0358b88814f4d9c04dd1a90a7d01c61a8862e80df19948db406b80de31d41af806b187501be588806f00d630ec1bc82d100e2026c30b86191a8a33ac670831d06de37fc86689f10b225704543409b80e22fbc048c58d0bb2098488440718af63272037c58d19d21b0c0358c3b05c63aec67585f106de174c03786190b723384b0592d680df33a43618bef0baa17e430f85bf0dde4f64588406b8b1a2fbc3748261162101462e193d88063239c017c4e5116e0b343c44027a032152c8514005a006009c0028f9f262e479c8024027804e112c8014027a00a00bc0028f9f005a033c80080271d7e01c498b8dfb02b605e408092051ede401c26484a52c2500be0028f9f005a07b48028dfb02b605e4080802f0a3e400a017c0051f3e4c5c11e967127fa0582016c0271d7e00b479580eb019e40047ff83ad087e01c4801802f200e39d474e8690805f001487d8f9e805b400c20980051f3e492c8024005a006401400280511ffa03ec0ef80cf2002009c75f8071012200bc0188e3101a2105c70d81250cf219d433b84d90d261b5c04d952b009e3ffc7958dbf089607cc016403181224014002805101f6077c0679001004e3afc0358fff023a5a44018869300de4cda035c091014e4012018c005004e3afc0288ffd006e03ec0ef80cf200201c408e96910e4219c4018402f812200bc8028005019e40040288ffd0752009c75f803701f611040ef8071015a38c40538fff023a5a4404d87210ce21cb420083c5006301ac24180311b7d029e98b80a6815b0ea420b8e1b28fe1002053d0e50022112c72980ac81370014067900101f611040ef808100aa04743404091805e033c80080511ffa0ea407d80271d7e3dbc25283870d5a1cc49698413082e0f147188487007236fa017c0271d7e01447fe803701f6033c800807101223dbc07681a5094a00bc08f4091a00a01447fe80fb03be033c80080271d7e01c405384f9024a38c404d80d31b7e024475b409b80e2009c75f80cf200203ec0ef80511ffa029c27c81251c62401404d8f2b0a2603f2092c417091503f6802851709f200140138ebf00a23ff401b80cf200203ec22081df09ae02040388dbf009e504434181a30ce23edc03584c1266e11d4872409b814e13e400280271d7e01447fe8037019e400407d844103be0204038931701d6252c096918d034638c42448fff21ca004404d40a7a00a0014067900100a23ff41d480271d7e00dc07d844103be020498b846108d2104c2258fff00aa047434186810d261c6c33b83c91c364cdc718806f8a2601bc09c4091837e4662017c68d070d001698b802f000a36fc01889151ffd00c601880fa800b017c0288ffd019e) (ReplayFast.packedGroup 6 0x1674324467989aa303a339c3c512691176268845c83ab00bc0ea46719b4218ea2cec59d1be919be30b8f448ccb01ec8bb45cd8b9a5842330c5d727811976043882a8bf3585c7854595a56e36622b0c58f1e390aa62c682a880db0464238818328f601b48be455b82224dc229ec57f0a7914ae2c6959a82632b14538856115b204c42ca897a8263156c57f8af914e2158456c852b099217e458281311fe62ba2098c65506920c7c114839f07460d34098863581be497c316d1930a7d17e656285d90a56132402685f915d20c7c655912715ee15b4a5345f98992193456285d9009a2abc78f858d069a1ccc6ff8779202e16446d9455b958a156c4bd856115b229c42cad38b15f1158629584c9068e52ec2b04483863e120a2b0c59514e2546c2b0897b0a5613245e8831d0bf22bdc31d84ed05a240e22fccac50b2a2c14538951b0bca176429585f915fa3bdc1a6878b0b1e2aba2fcc4c90ac225ec18e859514e2546c25084ed0826118483f45958ac225ec29584c92a3e38922b0ca7109922f445748595069a0dbc58285610f762bfa2e7c347297516562648bd115d20b8c2958ef707262bf40c08a710ac251a457f45618a560d1ca5d84c88a5714ac2ec8ac48a57165457f856115d22864107852b14e2546c02691450b1a2aba2cac4c90b2a547c4bd459595f229c450c856115d215be103932f23f21d1a2b0c4c9158a158457c856f092629c44bd938b17a22b622b7ca710a562bfc50c8ac515f20464a8d8ebc8ac34554264452b8ac22b1426485e9143215bc65e852a8adf158418d84c88acf083c69c88328ac3158457f8a1915d22be453886991589158650c84c9009a00bc57e85612a4225ec57c89110bae1d04a858aae8ac3132418d8ac515d22864264802f15fa193402685d90ab625ec0888207226a2b641b790671bfe135c2c8956303024b3c557828f2d0d156ea8f84c88a9f161c14790be8a6b1754611452b95b229c43b88af88993132458145298b1a38ca264caaf097b1634245c04d2b91121e4c989cd1a0e25ea1e4c58d16ed094e1a3833a82fb1764a8582611ea501ce5ea807304a630240be8c0b168615c424383c9181a178c2c98fbd2a9e0d346c6877b05c632443b482690aaa2fe21e4c25318122fe41ed817d181619342f496770ae22d0c03583c90e9d121e0398253181205f46058497090e17a43268bf92cee0f6c1689048890f01cc5e28253181215c45a18c0d0bc6164c7de954f115a0d346c6877712ba432c77b926c80e72b3c5ea817d18160c6c129817d181601cc2e295992bf217b42c48257261a12e4a174073800a01cc24382530a7e45bc60484bd2d1901ce129817d181645b41f5964d0992537c039848b29fe3b0a264c17d18160c6c129916d07d605f460588950bda3b0c8aa853729fa367c8d44487890e537c7f2848b82fa0c6c605448782fa302c18d8fd884a7094c0be8d731815094e5ea84871686122c0be8c0b0afe303430b85eb112a114429d853905a249cc129916d1aa246842b385912ba9122e0be8c0b063605f499a8c0a84e7179c2ba8f3882fb122c52484c904e630242ef85d5168616342b785f70f261e5436d852902fa2f8c5be808f04ba0ab20bec127077e2fe40be806a8a53300430c950a89172d0c2c6848a8a2715bc280c5f70f261e6436d84e78cce139685f88592a9d13261398c090bbe2d0c60685930ade579a139cb430b1a09cc60684c90bba1b0c2f9853f04ba2b3c8e692d704d25892139ce1f051e166ca588b430b1a17543618df9178a35f41bd834d1d6a4d7c311848b09ca097493990d704e6186c9d8816a89cb1b0c5a1858d0a7e0efc946806a89171b0c2458e3289930efc606806b0d8a2fe2135c59b04d512f61ed8bf88917185c30c861b181a3004866816a890f15ec56744838caa4bea16ac6230c420b52235c5d908c716343c64443a526598c29b91db1c5510fe28f967c887b27d49318a068877484403b9367087510968dc91ae880709848dc93d8879744ec2e1913c82d70f2c0b58c55176a22642c68b5482d70f2c0358c2708062b840b589c500ce0a3436686e7285a2ed20b5cb550b1a100c1e5806b0bae05ac168831d1a8a442220bc46f1f01100e613857b15c10f2e5da8ae104c22d521e0cee10c1a3bfa0b5c16b22a90d962f680f8831b370c3068dca82f70464035416b988a0c7c7618c2700d615b4300933502f6314c3a1872902d603e43bf82232cca30c20bdc06b08de11f4084816b988a309c18f806b176a4cd462983db0bce05ac1b3836502f6135c8ad922724a224f476e83bf078a04649bf8c3114b63c5487b417b82d60d9c62b83650bda19546228c27063e01ac5da933518a60f6c0bd8229031a41cc26f8163189506361f683eb017200441dc90f72cbd05ee6228c2718a60f6c52d81191dba3b948b7934f09be36e4a608c4a82d73114613831f00d62ed499a8c5307b619549d5901714b6046476e94c925be489c76c8c568063588c5a3402f805e139432782f0805f13940c6901d1cca00c40bd931d09965254295816b005e1d9c1e086c7019a250407083cb092617a400a901d069a53247f483312aa615b4306869522ea0c1c631937d0a6e3ea47668f3129fa11ac6e143cba936132c0c684e5006214ac0b58fe9005e4c74732901d0782033406d81cd0ece0d2a1e0c1f509ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44cc9ec87fa8e2b19440b187fd00fa01ec38c81b30e2a1aca38cc11910bd1c563a0913305de172423e885e8e2717a418f8cbd1166456445c46d790d601cc38188210dae01f403d806b02324a848a086b28e0719440b146d784c22102362c5ab28fa13ea1b1c3631d71124624880728d83034c6e546bb81123e32352c587226e1622345c073006e25741048a40846f08dc09844678c3e444437782dd05e62b941308b58850f506489242858ce2064cac041cbab0a137423341c98392072c6ba82851c4d072e14381ca8d0f134421d45b58bd24d922ccc0b723b90996132916f1b6d165e30b926a8aab49cc8e04551a7c616c227ac58d079512de2f88788892346c40b5446789b22a72231c1d111e6188c29744579fbe159a202c80101ca3a3a1d6c557243e43f2160c2c12cf50d660ab86cb0d8d09b630d8462828f3ec479b81471da908362c695428407080c4ad8991041e266a101d5c516ca28b20fdd179139d05260358149146507de78087428353045c40a409da35e05aa046c4dd0c2e027425b809d0826097c2cc859709f218a40d484ed08ce12840468209041a080c13684f503ee07ec69891951a5109b622984571ac635740408055075a46b2046c62909f206a427684a1013a104c23385b504be16642cb85e509ba068c27f8d370ec61d943b091190e061ac4395874d2196114c22b81451cf6450c6b18d5d06b201541d684050e5e1cc43498687011a461c24741a9813a104c27c84dd08c235a204ec26d14ea0d440f381a309ba18a427c965104be13ec2c887630dce1bcc3a988bd092215449e885870b0a42b4276828f18064a4418d91b1035241fc04e8e668aa31d4c37393d1180a548cae644918b2212449e88c88892316449e890ad190d0f9e26680f284db0f9c0d1826d20f6097a1f3c1e709ba13ec3b186e717ce548c660426d84da1374b2884fb0ec61b9c5f29523197d09b6b288a7e81e735e42bf83e6800f08fc00389cb0c2e03cc1df89bf131e11ac3a29125138103ce34b88e1000e272c30b86a51ed2271c2c995d5131d001e47080070b1a263a003c4870d1605ac01795d3137e1dbc3a0874d0ed2001c4de94271381001e345816b005e270c23895d30d2e19342f486a50fae1f4c20989c1224a3d141df8f69138e0f6c8ab85e70922135c07986430b22159c2aa855104da001a345c6c10a720efc29d825d0d76257c34589be8d831a5c352857f138e121c36083bf137e52844e046c18d8226f435d853f1baa270c12e86bb12be26fc11f81e31a911b0634b84f908261184360860d1aae162c34b848709f2104c230857f138e19342f486a52a862704a9c83db1ab91b0634b858b0d76257c32685e90d4a184c9f9831b13711aee4e084870d76271c1ed86970c9a17a4b3b88e109f21a944c7858d0d8211846af95428d83263c2c6848709f21a948618f5d0ef6270c393965322591aee6b986968d4b159c2bd84868d2f272435284870d761a5c4de89c10f261cfca1389be8d771a5c3cc86670d76270c9e885912a9e263a35dc9c913821a5c3c890cb0f261d4c245811d13951a962bc85668d2f122c4e591b71391122e4e485d513821784245802f0c9e270c36185f10bee1e547ce89bd0d2e257c655898f1c1626e234bc9c9047e27042f086c30bee1e4c39f8f35137d122e4e489c10bc208fc4df84990916263c2c683211ab1122e86486c32132257c655963113790236046820d0361121e34b848709162782243c487047e2f444dd86971326159c351c2610dd11a5e2c68992890f08fc4e689930d2e121c6b9856713be15cc0dd89bb29b253a4375834d0cce521a0ddc623068e419c1b79311020214b40dd44878d2e264c2c6823f009a121c4dd83470ace258c130958913b11a5e4c9858d0bda08fc02686a513c6121c4dd82e30ace4c44351823f0bb21f7c026857f0fde3da422881ed299e45b493991a123b224ac99d83bb183e276c2c88d9d069a1a5c4ee4487890e278a352c993047e01346b985670d47277c34ec57301211a5e26d94288d23019c6dd807701c23faa346cdc524ca1834a7e468391ee044c08b8a148d034df42b3c5670d020c8424d946c8d03116c11f8567131204c42bb913112b23ebc4bf45678ace262c3408d73130d1a0622d8567131600bc4c1813112fe26042b886190e9e25ca2b3c56712fa116c4c085e50c2e194c4bf85d708de1a042b6857f130e164c11f89730b1a2544994895913064d640b189792c7625da340c45b0ca61ec44c0813108b61344314898707b6164c1f38fdb1305159e30b898112fe4f24098445b892e25fc2eb845b1302159c340868312e61a344c38691131619342f48e0521d204c42b689770c365072348c681130a25fc2eb96368d1b17ac2bf87ef1ed24aec0f693f88d071a044c2897f1302175c22d868d0afe3814a84898a8acf261422d89590d0625f434685eb0afe183c7028655131625e411c86170acd1a364c2898108b6261cb28898b299204c423083db21391a0e4ac897f1302116c3468987026225fc22d868313091a363f78f6904ba0efc345ce91047d1a0e9ba965109ae13644c5901d1022260a340c58d12e5116e4c4845b12fa2df412e858b1312226411f445b88b6262c4c4898510461e6c8dd898088b708fc4c4897f213225646558321093251b207bc45b01ed19ee10887148c93) (ReplayFast.packedGroup 6 0x1f403f832b0dee073c03d82a882cb01f403d807f10ee059446341bf81b2107401384dd03e9068645194dd10990596104832a804f01ec03f8877118e09b4451400387ce160c1618003004e059499d86b5255240420b2c1bf0382189c1c5860720a9009e001802700f639fa013c58307ce1124ac384610c7e11a2001c3e701b2009c00181652b0e11241c881a10bd6576444d41a1a026160c2ff93d1034212cc95485488bff0e4491985ed2b65059600182d100f6395a001c3e7037e070448786270b060e2c16190510c0e182c2ff8003221a059435a4027804e0f9a31fc0b727a23fd2013c07b01b207d42c180271a42347c31f84dd2612219231fd30910ed009e2c182c3037e07044878627216a181c2ff90b900061ad4954802687cf0f9c31f86ab057a48f2355c90f00fa01ec706463f80fa01ec70b838b1efd13be06c81f487cf01f403f83e7102d07d603e807b00fe23644a3816b10d6082493e40d98c7e4ffc0fa84ef203a43f4732858306ea01e4066807d00fe205c06c8f7289df07d431f84ef00fa01fc1688f728ce72154453863190fa163472844efa7fe17a42c18dff03fa13bc42541f58c7e17a40fa858321fa37fc8e5884a83eb18fc318932d0bd201ec03f901d03ea0e4472182f50ba518fe315807d010218fc1c58f7c8c7f18ac318c64d037e0704313462b80f602042dbc2d11ca9152603d8e711cd6381c244891f125a136c48d44b38c5610744a384d9127d12c696586ab0ba512b63269390883b2354496835111710f9e4878f7a86c336b445140f381e6213ca5d834710f20d8444440f381e652ea0d9c07b00fe0aa2079d51f068e134c0798347036503ce079884f10f20d8630d85d7065b01ec03f82a90b1a4352079c653065a045c46d83e7117622e4455802f08de231c30b938501e622ba196c07b00fe1f343eb826d9b5a082637b81cf055106ce03e807f10be22cc79e81b184c220e2054c0a90362455424981b311121f9c9ea881302220f9c25641b3a2aa124c0d982092262200a104d155092606cc10493d50f8508268aa84930366045c1f393d50e3506ce0d986b322661d0410481191cbd082611f932f111d06ce03e807b254206cc089c113047d06c644e81b1104a01f403d826d068a230c6d686f90d6e0822136c1b1104a02a403e808100f657dc49b891324f21d4495041e3a54222720d8d131015104de93c8912815301e40d881e304da0cb43f9836111860d146fe81b103c609b44ab892903c606c4136841d010201f449b891324f21d4c3b1875b0d720cb41bc80a5015201ec2f28f9928ae4dec44e92a1026d0d86040807d0362078c1368937122649e43ad86fb06c110760d881e304da24dc26c892886c336b444e432d83c606c41368937113a244c08b88da84db0cb41b0841d111209b43ad86fb1b5a12b65e888b28907125c8aa441d91b6107411f81131006120c11188848907020403e8f4b078a220220ec08100fa49e43ad86fb0eae1cdc3aa874111b6195403d9423023236b43eb87c326b210743f0436186c2246a1f3cd2b1b590d8619687ed1122242c9c58bd111750cb603c807d00f60c7c1968891123623a44858361195e22ec6d686f50df21d0435b9427254223f4655881c86c3455448588e912360c7c32a807b00fe24fc276867309ba46ec47e86f90f7236b431888bb069a0d149ac839d274a207408c91f31d950cb618f865500fa020403d826d0eb61ae437d83611b5a0f9c24189091e964a8419693591031120e03c831f0caa09b43ad86fb1b5a0f9c65783450ea61d8c03e8483122e49fca3a448389b211cc03c831f0caa09b43ad86fb1b5a0f9c65783450d721d543a6807d010201ec7a592a1077e3da435a9157101e23d4a3b848286c309b43aa874d111e22041b0888887cf09b43aa874d116622e4455836189b24f0c30886b484db01f40409279218224220f1c1b1128624bc48f847300fa020425680730eb61bec6d68bd102d506c60d8826d03c50cb610d88fa84db2f4432a826d118e185c19688b310f201f403d8e3b02c6201a196c58d10a509b632a832d02c60d84136807286c301f403d807f1b5a1be435b92a11ca216343fe432d80d60cb46d686f70e6e39ec32a83e711f10cb632a826d9146223c0b1808d100506f635a807b00fe06f41968e2f1c6a160c2a38e3e837b1ad4136807b00fe39342c181bc865b01ec2a4854b1cf2160c722426d810201ec7398e3683c7078c412889d10e2212403e807f04c2520c79e88c283c722740d889570c2e01f403d81e31c76244a0f1c58d10e106c603e807b0dae06c444e81e3118636b437c86b70e062094104d2a11225078e328834506c2550449481e3104a064ca4c863f067e160c32241e3913a01f403d89130232411495041b183c6213c32885e903620c7c65e9333111221e42b685d70c3608320d8c65102c6200c03e807b00fe08fc10481b10d5e1adc3788bd110f20cb42db826c83c71c543818719096212cc0948bd100fe078c18d967105863b1a2adc559298d12ce38a87030e3212c403e807b1b5a1be435b92a10ab61f9a258c71900fa01ec0a284b1096636b416e86f50df244cc35b92a127b220e2259c07d00f622cc08c92a1227e1c4a258c5e900fa020465e93e921620c7c25984b102521f9c08c8e9a8e331c6438dcbd1100d1c666d682dd0dea)) (q (ReplayFast.packedGroup 6 0x1de429d856d218502064b78239025239ba03ec0a501021a5c03e8617047e17649c98ef6814b08fc4b7861700fa27d4750841a810326241a8823f05ba45cc4cf407f8bae187a03ec58d133d01ee2b695d480f32f9c526808f168d000600080790f2603b203cc6db00f601fc03c807d10be06c4444407d84ba00045be81f100f901e615480790dce0004862884e80f301e4052825d015207c404040a98db601ec03f82a310bd020642e807d909e020403e875324f2219c37986b100f636b495088530ce21ff2052c7530de61ac4000807d010201ec5be81f1014901e63ce87110002104c0558b7d010201f43a992790de61b9c36d86b100f201ec12e80a910ce213c6d692a105e6214c82f87fc8157104c36d800116fa097442f80a980f601fc8254079800201e407640a5909e217c6d692a124f2214c3fe867110cd01e603c87930db601ec03f80a50552213a052c79306be1bcc6d686db105e214c2c6826100f601fc153407990fa21542c6807b00fe01e43c986db04da0aaa03cc0010d8617dc2f088d4800301e405280a900f20004359874110fa233c79a88d480f301e4427800100f202ac435928b0d6e1c3c47240ab80f2000403e807b01561f341038111035a035635b870f070101e6000807900f601fc15486e1039e1adc386928b0702081c079813701aa036209bc07904c20362079c8412a3e1f2206ac5d900f601fc06a40d980e6547c11f4001800201ec03f87fd1026175c40187fb04c2035697085c30659029600080a900fa01ec40580a510f902aea8f8078814b4a84467407980f202a446f8001104a01ec03f88710b1a0aa437081cf0d6e4a2c4a1802f12ae244c30b92ac80f324dc4898001104a01f403d81e300fa02043579139026d0006000808100fa029436c913900f204dc49b4079814a073c000887100f200bc4ab86170b1a4ab448940a5800206cc4384079800221c4000889d000201e449b86190bb20cb203cc00100fa01fc44e807911863cf4130884880f3000444e85d90152237c31d90cd1dee240c4ab834d0b1e185c8714001815203cc00040038ba60cf486c810508f1000600180010bda0b8c03c80a521b23cba052c62b01b20004052818705320d1c04081c10c4e0b548198609299d02960c380d900020b8c05280ab00fa02041c980d51d3638547c4831d05f60bf48ed92111ee23c4c7b594971b51035603c800105c617b486c80031e5d01e60c3800101b20a6417185ed00060d1c03c807d010201ec0068021031e39dc9d8836d01aa0c747c48e0f048e3e2a06ac4ed031e01e403e808127e2188426a81b90822033474d8e151f26035406b8a031b5205347b341b9831e003405c94b726b607320d0c5ed063a32520c3c0010006061c0d0831d0bda020403d85b701f249520d0c07d010201ec7c48e61031612720c3c00105c617b400190d9262203e423c40d980020b8c2f68003068e01ec03f834120ba0cec06c82fb030e12747238e490c1618349ac841121de4d8c0de418780020d1c171833b0006036403c807b00fe061c8b685870b121a9422a9359229a182c04b8e48830f00041a382e30676036417d8341031e17b403c8fad030e009486c8588830f00041a382e30006036418e905d0bda01ec03f81a1030e4f1472041879c8e51c420884550b0d036603d807f1c86061c06c81a1808a14fa06cc07f010240a403d80d91c85061e03f8081205201ec721804301b3091c8154027822e01aa001c001068e12b400081930ce2009c1a385ed05c63bdc0c38341069a0db417d831d053615143b980d9000620a441688410f9220d442685d90422163c9fb400380f6000c30493908007365c00181c881b3133c1a387d90509009e42a80010bda009c0c380d911ad061e171834700f201f4040807b099e128c0c9836d06d63e247078341081a23c414d80411a5d036643e807d0102186446792790eb211aa013c855000201fc18e887d10621764130802711ae18642c690d6804f176417190cd0ce2151447188cb0212185c7a981868003009c06c807d00fe00040fa807d00fe068443b40018bda000406c808100fe05ac42981b9069a06fc81482c3061e0964a7a9032837f01ec03f831d000e21e4417821104c252041c041b980fa020403f81b91ef23e3c7c487bd03de0c740df8f668373020403f81b9239e404c81141b9810201ec736905b03720c747e181bf8422001a001c2bd237d000606c800309ae009c00081be804f2154453807d00fe18c2000c02700fa01fc000816b03eb49f40b2c6f31a250006013800105860364001845303e21c248e4837b28360d340b287d683e301ec03f86db0551009e00082c301b2000c22988e3118e009c38486f306c1009e013834d128e506c3fc8165a4f63fb2013c07d00fe0cac379870906f5000606c802700fa01fc33980d900060cd4277800100fa01fc7ba831d000e08447af81f11ee5000626b807d00fe471c1a885e30bca3ddc0fe837705923dd47b682fd00023c32001c0d903ea0364013807f000605941f3807b1c9606e47d38209114e08443eb831d2059082606c816500fe06fc03e82090bca471c318426d84c220c2104c8d501b205940df8351041106fe03e807f10aa214c43b91c70bca21920b2c0d9037e0594136886b09ba2192136c0d9037e0594136816b09ba22e2136c1bf0413) (ReplayFast.packedGroup 6 0x2ddc2c685f306be04c416882611fb20a2419b857f18ce0e1c2c8938f04c2163485f93b30dba0d343678d1504d2536a1c3d389207a0d345398d1485130d7c171856d0a7217cc3d493070ada04c416882611fb249cc8d093ce83df1b0c1c386c306be0134098833703de2de4130858d1b4907be1af88230f261e643ce86db0da21c44144834d06f618bc5ad859103de161a144c6c305c617cc68a934704d2156414494db04ba216c5be853f079e58ca1c3c04d17b62ce42ee940c86c32ce453d931f16950cde168903a866b3ccc13f432dab7a59cc22783892acd0026274800883071bc489c81832d0a4a4216acb970b1a17643c286670b6629c42bd8b1e859f1634984878501e616440e7825d0a9d0b267cb839a857b185c9e442ab8bb20aa62bd88c4854f098474942a381c243ac316429f87fe533a142cb63289a2e6a13bc3db18f909be306937e84a7547c12941578d8e055a129c0651ae6091c03281c52992094c13789f9140a0f6c16881c5130615ec13a426f848e07141378c03164a15ec03382d1173a063413091a920d61a42137c253038a0194a6482470ae209bc58c83db05a209d665c904c84df07142b8824700ce0b44053818c84db029c12ccde10c1a3792129c1c500ca532412381bf069a0dbc129826d17ee2b3460183db00ce0962136c1c500ca532413a826f19c6321c1368c4c84eb2c3c58c8273a7162b7a137c06704b20f6c66d8c7d188609b608b932506f509666e780532061094e0328247037e0dbc1a6823f13a2260c00394e91331091e03285e925560e1c032424186360d9c0df4215970e426451b41fd8bee1e4c37391af03f908262c5935083fb296484c8c3883eb0d7c62741f1a5ba42fa0f7c28f2bfd07160e280648393193c48e41c596e22f4c0dc8cb10b1a013426482611b4906e65e9804d0c9a04c40dc90170ada02445b841b99ae606e45e98c9b13b6045c0e28a71037e4e2c61281bb034107165e9834d06de0dec9928c24837f19342f48647120e599c75441b98c9a17a463081b9255653ec1b38b0106360cda0dccc6114e2455464d8bd311d6125c18f8caf184a042c0e2841880cb32cc0dc8d0b00ca06fca444065965206e4685857d0bfa1e4c3738c0704ba46bc62881bf1a120d7c6458001165206e4685857d0bfa1e64368828904de0a3403287930dce46bc2ef87910e921d7449d8d711fce4bd42e385c903ba0d743808cf7015e09cc2239156837f150c59481b91a1615f42fe87930dce07246038ba106be06fa0e4cc8b180e2ca40dc8d0b0afa17f43ce87110f321b443c986e707020dec0ee81c904c22e820e4c289235e090415b835d074209da0dcc1b9180e07245048ce7022e33dc23787ef04ba3da41df83aa839306e40e4831f266907260e48493165215ec0dc857f063a40ecac89080839306e40e481e38ca60ea20e4cb29037215ec0e4857f20ad07260dc8b290af64554ac8857f2165070681b959120f906fea6c8c5083732ca40dc8a0900ce34242ba81bf180e2f4462882dd08062e820dfcc07165206e46848575037d06360c68dc8837f282464581bd1a0a17640df8207153a070443685cf2a0907062c68ba0837f282464583810e1206b467341bda836518438741b98372547c68241b983722ca46848575174216342d9877b0e4e13e467b83db217a0fec1df805f2a7206f4a6f868c827304e429f41bda13a183483741b999ee13e45948d090aea0f6cb2590a10a721184210842d0856253ca5641b3842206c628d81ad822e2dba075c58d041e4e5a01dd021053e3f62019c03301c24202019c0011c0639a403b90f7028a00ec77381b1210e06b483a844500661afc842815d02de3d247928fbf2b4a03ac24480d1042a463481d8379055e0b3a0d6d0f7002206b488b41b19c0639a403b90f700763b9c84081b11f7e42140ae82751faa3d220d8c16f210900ce0a28693210a05740198f48835b112c8404187ac822b4a06cc5ed286502ae108806a80fb08fc06c80070156097403e8ea127ce1bb43a289f522b227fa055c53f077e01f44b7823f01b2001c16e883713e901f611f80d9000e186c03e89d50bb244c4505818713d232ac4cf8a110b1a11ac3ac89f5035a14ec2b6930b0b2202aa0d6c23f01b2001c0c389e9133e163403e89d5195617645089627226655c20c3c23f01b2001c09bc2dd0c3617642c5876f2266422c079c58b0a7e14ec1df856d0e7257f498540d980fa0d7c4ea40aba7a2161450383ff1e9902968d7800680fb01f45038619047e0de42ec80a513d202ac34b858b1f3a187c89986e301b214ec12e82ed05b6267c6d190bf1f9a0d34147825312dd03662b6898900fa08fc50386190122267a062c2db04a502ae03e80a513d2281c4fa80ab04ba14fc1df80c4815702944f495a1047d02964cf858d014a001c03e823f0dd2097429f83bf08790296052834700fa281c11f89f50156267c30c85d91e3e11ac1a68759067e0604aef9278815701f450380a5068e186411f85d90fea0a3c4cf858d21ae3c7c12e834d0a7e44bc1e68e76814b27d44b7823f023201f450386190b5e267a040cfa10b92254203ec9f500fa28440178a0b06f208fc24c808100fa284405290cd0915029603e8a11014a267c30d8323047e176420593d11e3202a62c888052ba902964f4823f133e163c374928f04ba))) (q (q (ReplayFast.packedGroup 6 0x1b9c3618b7d04ba070417981091132522c7d7916d24e611e43db95ea83832d745af8b61284e2d6a0a4c5f300e20d7c00182e30ba603b43ce87110d8617d40a4821b0cb2070469681e90b1259aca87834d05e20eec86782432c5907065be82510bea34b429b950f22da49cc8ec91db0ee611e401e88d303822d6c53688e516e507a61a185892cd612fc1dd41498be601c41af82e30ba611b4076879d0e221e4c39f81e903fa082429f83bf08f62d7c0a4838083fb0b8c2f98209194d07a62e9846d048a07a2034c5f5049201a20f4c73f08f62e1403581e7171d070624a94cc80e3000c0fe81c104f6186c07687930dce46bc13e825d0a7e0f3c1df8ec50f6213542f9879121961cfc37987950baa1dbc17b8b8510c2590ca879597193215ac9fa85912b764f5c0388b8703d22d7a17bc47b08da21a464c427d8bea098429584c884f7000c07687930e7e09ec12e853f077e09f41308adb0b1a198213ed44b169d09ee00180ed0f261b9c17685c304f630842958b4e84f703b43c986e700061cfc0fe82ed05b617242f9826b88f609161df853f041345b49398443071907f600181f381da1e4c37386c316fa09748d795f50715070600180ed0f261b9c36181c116fa09748d781f305da170c2df820883e730bc7d78a528383000c07687930382097429f81f30dce0f3c9838ec5048a09ac13d91b10c361bcc3ca85d52a164c140fe84d10a7e590c1e7853b0be6591418c8c992b2e07a4a6a95ce83fb0b7407687930de607f40768b5f0f261b9c8d8879d0e221bcc3c88381292606949488c99051e11b4949818319cd09ee56d8261169d09ae12280ed03e61e74388806b04d630dc47285e103ce4b6460b8f61188109ae07681f3048a01ac3ce871111ca03b43c981f30baa4c142c6806b16be2e146fc81e72b75091600181c103e6286c1308a3283e7070412e853f079e0efc762800301da1e4c39f86c31f5e07ca0fec3272a5907ce23d912508da206c64c41e98be634bc23b827b29660a3c73e929108160d340c092f90989070600180ed0f261b9c8d7873f0d860bb417982db0b7e070429f83bf03fa07cc0f441fd83fa14441c5858d169d07a629f83cf0f6217cc2668d2f0ba609eca87840b1c12298498c90cf09ae0d3426292612c1d07063d8916d24e614dc74c800301da1e4c37382ed05b611e496241778bba1402001c24500e603b43cd875f0e760c1c122807301da1e6c3af800301f756349864003848a03ec2fa8495060e07042f983211c3e166c13594b10c9259fca87840b234a09f417d830105ee000c75a92c52a76446c23c81e902ed07066fc81c0860f091407d807301da1e6c3af830727f613ec03940fb81f603b43cc86670f2a1b0c2ea821b07ce186c59d876e87cf52445d6421b8b360b8c1b785cd258903ee122807301da1e4c39f86c307ce03ec5f58bdf043648da178c2fb0492565a122c24501da1e4c39f82f107ce0bc459d8e3887cf2ffc5fa8be9284e2f6a1dbc0ed0f261b0c2ea87331d76186403242f185e20914183c0ed0f261cfc9499307088614fc76283bf079e326468e846d053611ec59e8bcf24b614aa178c24505e20c1c30b83b709be2d042958bd2876f185c59f852b14e10c1e5ed80651692186429542f1848a0bc456a944316910bc62f986c3093e16442b5827d04f603b4361849f0b2216141ff85870c2e1e4c3a987950baa0a7417192c50ede11b42c684a71681000e14e82e3068e000a122c5a50c9e00bc2f980ed0f261d4c39f8e1f2c3a166c17894b1060e135c1ff952d048a443429f8e01077e11b423d84a717d90c1e2cd85850b2a0c1c20843a184ba163444c43918d861634486438b8a6a16e42e1919e8003000438b4389800247121c3c0010a610cde0009182856300048c542958002196a057c001015d0a26000867e83df000432f40698be601a429d8569076e1592034c1ef0be60d7c16882e3061e0d34a6a828916fa3b1429f829526fa0ac48f6921f07d24434ae780b91b8201a478342b1a19e2afc2c6939e852b0cdc058925c851307bc1af82d105c646ac29b840129fa46a4906815d20a109262f9835f05c615742ac82d1051207bc14a930704922df429f83cf077e3b1417185f30ba611b42ac82890baa09ec2b680251a5e04149a380f90562380c61681cd11ba17f43c9873f2b721cfc399847b2c0d0ac65be828906be0b442c385850b3a0cbc2108429084e4534313907d297203a214ad30f05290a261b7838684930a241af82d105620d7c2b68389069a0e2c124946517910e2e1a6835f1a86351478f8af2871315642ae856d0be60b8c9a3827b1a8635149838585052a43647ec853f004a0f3ca538290870f0b8c1c48fc885630b44171856d05620e1a1c4c66926be188c2c2932d06790e1e5b38abd05c615b42f982d1061e0d341bd870b0d9e0e1c12e8537051a017c81a94f129f90e1e2f982d129aa21cc55e937d0a7e0cde17185f30f5200fc012829b29650ac6439903b0be6350c6a2855d0ab2161414a8fd90a7e529c148842120690a56939883d234253f2124c2d1049209842ae8fd90a6e20f4a7e424985a2092414a85430ae2160481d429585c604542f98337061d09262c6800505a20c8c57982610af640ec2c08543070e0ac43d7824905290e1e6a18d4521ad0cde6a18d45036d07be0f7828997b2) (ReplayFast.packedGroup 6 0xc2f8948904ba10048d7889905da0b6c2e98447089201ac245948b1eca13349e883330c6e1eaa245c8e514a9112607687930dce000ca44825d080201c417981190be20bb416d85d30b92226430e873f22da49cc23c847b077e049c2c6921d294a28c2223c4010006522412e841900e2017407687930dce1b0c20c889905e60bb430e81190b7e5034516440181da1e743888071074e10640398391166e239451441e98bea52242c081e886e30ba4ada42b989aa062c042834700964a7ca0295e52bd101c60389295053243341a393b10be256cc0828f6516f9041694a829b068e4ec40c782e306e23c5c1b785f109aa329c1498f0f019a025ca0284012a1a048c13d407181da1e4c39f85f108924c1c968848b020a01c429f8901077e0ae42e94105889203b43c986c3074e097478c840b07161634373809d0f361d7c3cc86670db604148d78b4124ea111a082c58d0209122e2fa80ed0f32199c39487930dce1b0c2ea85f10916186c399858d167a46bc12e853f16da0efc1fc83d327ea55b2245d0c3169d114e2d08df488932df4224825d01da1e4c37385d503e60fa4b10444981da1e4c37383a716fa097404e85f10b1603b43cd875f0f32199c361953d0d8a16441b9911f0b0d0e9e1d3864f005e03b43c9873f0ea611241b79067068e4ec426b818108a617c432786450b2203b43cc86670d86553a229c62908a607145c38b91284e437c5bf4453a5fa12a2224c0ed0f260e9c01785f50baa1124ab5873308362cea224c3a70bea07cc20dd1c3005e17c49839151016e08bc22f8097023e1e7cb21849b0836572a1d3c5f10c9e106422990d306960dbc322859101da1e6433387930d8600bc2ea844909160e9caa78b8689171124327841908a6434c1a5906709ae000c07687910e921e4c361802f0baa18a4245848f1f5e0e9c0e28a8f27862a62247c44901da1e4c36184190c9e00bc2ea85f10e66382c30c8bc289171754245961f0e651126327841908a6434c1a5906709ae000c07687910e921b0c2c6844909162ce45a293c3167d122e7d78a3b146a4f0c51744498b1a193c20c845321a60d2c83384d7000603b43c887490f2a00bc2ea8b8717162e1497e91570891114e2458b7d01da1e543c986c304ba00bc2ea8b3b07161dbc10d86190b72114a245cb7d0be207cc171802f1eca174a1c5c5d50e660e2cab5445b89365852229cc030a262d02228c3471ec51126026950b16d9111e2728b3e88873224aa38a9a887b186426c90db28b23d121c2c58d221109be1378384884f162c8a2403b8076393a20ec68308b5106e84492cb296910662fa8df91602168cab6927325da4d242c091f6873b5a0c6d7916d26e5067e328839d25ee067a164c36720360c6416444018f525742019c03328110fa659d91af2be90f9e29d85f5000616021ddc56d09c90e3683090ba8397072cac2962b15290d0e8b6853a864f1ba460c409d813a01ca190cad1235e2b8a183d58900b90c06239818285632e541588b1d13fa2fec1308a7100ce15ec178c28d0d9a1b4c36d878309c90ac65ca82f105620452178cb9505e22c7418e8a7117f60b442ec857b1a8a2312178cb1d06020bc467f830717f6176430b8b95257e4f62183cbfb06020b745e88c4685630ac45fd430197f604541588b9485e345541788cf905ef124c12042f189f22c748aa8bfb0ca224940fe860d195e311c1358b948563163444c82611639091612e87ee80bb017463b8245000631e2122cb5f15d62efc158805d18ee15fc46885f305c614ec29c845124e646848f6951080bb09142c8859318f62efc5af805d18f237fc1b78aeb056309ac60b405d96be16341228bbf0b221b0c2ef83a116fa4f4402e8c72848b091463d8b5f15d6556c2cb4249868e3fa2122c249048a31e42ef8245056231e2122caeb0ae609145af8bbf0b6209842a8877914ca1b6c37395ff29b20a3c94a8c1685631b0c96b427b868e39da122d51f048909ae2c686a2849b13e4122c245049316345af424580d6317463885e90c9a556c7ae8c7315d615ecaa1861b182e0ccc6b9846118ee54e41264209a222172445f41fd8bd250f489341e983da4762082cb5324ea2d42038d12f16f9000e001806900e204120e0c3470326505c26793a8820b0e845be40718be601c417185d303d208247628e0908f204140e08623276107a62f9807100d20d7c16882e30ba607a429f83cf03fa52cc12284cd08ee34bc97f96590bf2020c2859024848b16341db41fd83d214fc1df806901da1e4c39f86c303fa56e429441fd810e07a429f83cf0be601c4171829b1a5d07a603885f305c608220e0c5f306de3b220a4d20325b101a69838149038213442f9807106be000c17185d308da03b43c9873f0d8601a45af8faf08f64a6451683bf13220d1c338853f04564f947dc40698292070426887b10be601c41af82e30ba611b4076879121961e4c39f85f503d24f940fe83471ec601a4190822b21a23ee4ae741fd8292070403885f305c6174c23680ed0f261cfc13580ed0f261cfc3c890cb000601c42f982e30ba611b40e081e90f3a1c443a486e7170a2db45198b870bc20dec1c0810d10fe0d340ee820b2c3a2e3c26f947306a6123c1ec82b083d31344338802f2ae62e3c3d5941f27a1070600185f300e20d7c17185d301da1e7438887930e7e)) (q (ReplayFast.packedGroup 6 0x2b341398b0e83eb2e7c60281f500ca07141af8c4f05ba37e460280f7022a4c3467a9227164e16041ed840320ea019c18c807c83eb2c9c5cf858d2a92589c8998c0529b207d20fec5f1197906fe2c6858b16fd06ee18f8cdb266a338c0fe965100c905be1b782e3252a329c1c982b923b104c6a9d839481ef15c42bb811481c703846fb40c581c2534a026c0e3047500a60b4816f1c062372000c0c5009a44c40dd80f7018a00a402691550926121c5388001111a46c437687450262327c9978a7682630134a7d802881ef00a40268bd1018a00a40269155092604c4446848714e206ec0008c2914a23084997874701ee3bb2098c0c5226201360988487009a29c2098c0292a3e0312026c131037e01340dd821701ee22a210bc0c5005229bc2e78c208263013410b8131037603dca804217805201342f580c50ca608dc24982170c1d08de0dd804d090e03dc8d786ed0e8a29c49b78c5c842f01342bf8028837f06ec02680c5005203dc0df82f30222547c24341bf837e44cc09881bb0bb2589c2c68b5a837f06ec0268029018a547c2438111040e03dc9df82f281ef0914014404d826206ec01480c50002319464f81bf06a230a4a8f8487022e173c53b820716ea000401480c50b9e29dc0dd804d054206d407b935c837f00046328c9f03760314014951f090e06fc53b84d3049230a49c58a70837f06ec2ec804d040e03dc3d64131805204c406281bb0002085c65d80c3037d085e5388029018a547c24381bb0fde3da412e83bf1ae6328c08b846f075506ee014800117ae06ec6b98bda837706ec5de8029000253ec5eb41bb979e00a4062951f090e06ec26884d3148629c40268bcd1ac906ee5388bcf00520314a8f8487037615bc52141bb8052031453885e506f200045eb85eb110609245d595152a6a4f6c26b84df0b222f4c0c887ef0afe3da48fb91a10ac903de000858d16e9031600080c5193e2f5cb27804d02622dd42c6826b04c2435cac48c29051e29dc1a39321274e485a062c0290afe03142f68282818b00a40988001018a53ec5e881bf17ad031601480c50c9a593c000804d03760c7480b861101ed06eeb2780c5092e00a43268001009a38141d480f78ada31940cf8b74818b031407b8029099e3d6c7b487ef0afe2e9c10b40c58052031418e8487063604a411c888d14c63a94ac88eac81ef00a4062831d090e0c6c0008cb517ae327c0d98c64818b000401480c529f62f445eb8c29026209ac5ba40c5805203147b487ef0afe184402586211eb62e9ca0a91e5224634b44228f5501ee17e2062d64f000232ec65a8bd7193e319409880c514ee06ec31d81bf96ea09ac61441bb8002325c2c5813d14e10316000804d01d62dd2061d51f0bd20dbc0df81bb1929000601480c506f2030c000813105a215cc2cb8d431aa218346a640018186000402681310ae602445ed40c3818a0de4000854316f2164c144813105a215cc3ea834d06a2216c5a58237167200a42f68131090e029cafc8d1501860a542a9805b022e2db214ac0290c1a2ce42ec853723b64164026946f0b06113c21a94a716d5030e014931105c6485c2c492cf0676031c061812c846f00a42f683430a8207b4afc827b114a08da144c02916f2164c1bc85430faa0b441a68351169617b418e8d15207a17141659216821f164c2d640c5ac9e043c59c8001018a2f6a087c10f026215cc14a8289090e2db40148a7127164c8c5a54289805200045bc9155092629c4b288b72821f2ef45ad800118d21764062c5970261000602680c5026215cc0008bbd01222d6a000c0010ef21c2401481310ae60dec1a6948680030a242098029026215cc0628543009a1b9c39f82d12c9e067c59c885705ee0c745b68a71299240c48ac85e708de0f7c23d811b021e0e1c00082df0f0d0bde59c848716da3a1c08b83bf1f6a0bca144c1310ae6593c14442c9a72a438a144c04d0052067c5b58b390b164e547ab419f9e3e5124aea40c58052150c8aa82f7005217a4062834906360d9c0cf40c5ac9e00a432685e90c520134062828905922db451781190412162c5b584cd038a01b41af8b4a859304c42b98295809a0242144c1310ae6013414440c5ac9e04c42b9804d018a0a2659c8de32ba9031601490b122aa125c01481310ae601340fe8a7101222d2c3b88a2e8053031425e80c5005209741f34029818a2ce41648b790bba04c442b80ed0f3a1c443cc86d10f261b9c36182ed05e60d8416f82e106be2d6c1688cf306f60e041468269056e0d5402f80d3029a5384014866d00d229c4a9c8295051216041ee855e859301c4062cbd916ee10041d38a7907920b2463385d9009a187c3748f1f21ae1bbc615834d051e0314176440184c21322079c5d901e50e9e1d383c90a7e0efc1258ca0874f01341e4825d2b123282079c58b2d1203ca164c2c906be30aa164c13117b209ac5bb420d9e064a0c77941fd874e53ec0fe8bf1041a2fac1ed888b0caa17a4b3b82c8841b1004098820d179d10062f4831f197a2ebc6108adb05562d3a1d3c5e9063e32f432a861b009a30dca7d96772c0230f20fec5e9063e32f40fe8131184208361358b6c83fb17a4a7d865503fa15b403585d9041a2e2c1d383db17090e9e32a85e929f659dc98382c9863e41bcac38157059101c603880ed0f3a1c443c986e7074e) (q (ReplayFast.packedGroup 6 0x18432685ed0bb20de416880f11646041c2b384fd161d041e3269017063a15b409a410580c218a40e285d906f215ec1688105020e0c7409acd45033d041e31481c50af609842c6805121861de436d86e7054a53641479295000d04162bd80f784c2019c17840f18c52094c030406f84c2176416c406986a201ba030c06101da1e7438887990da21e4c37386c301e203dc5b1838106f60d34082810704ba01a4ab6410780a207fc55b8b41260e0bb417991af051a0b6c0a68b5313320d1c19d829b0246099c62f410580c203b43cc86670d8606fc2d940f780c203b43cc86670f261b6c36181cb09c903c6028913100c2106403285dd01e205245cd40f180c2106400080650aee3ac2030c0f1180a18a40e28b9f00c256541558b2680c32e7c078806119a218a40e2954900a2114410d846101ee0b3c2c08d6a81e32e7caa480012b860aa45934063868e0b8c8a6833b07260a640c580cc80c300045cf806100c633942eb80af8b1a185c43640638af62c9a030c05100ca018420d80ae80c30194031807d19ca301403086510c9e32240d98d0280c7018c057805100c2019449c81050c7218dc07841058b0a041c2c340f1815e014403285f10c96168c08240af9a0601942f8954900a256546558b9f1912163478f9309096a1e82031c0650c9e018420d805080c34d64028c063015e33d454d805101e23394959811912a245642e1931480a3018403180512a3e3012099c617060d03c602880612a3e018c2c68b9e815f0184a8f805080c301844cc806100c6014403e858d12d227bc0ec89f91e8a185c129406380c628dc02886c300e2019430b84f90bb65032031c0ed0f2a01c403286170baa018ca858b8680c7426403883b70b1a2d02030c001015e018c0a2805109f206ec0ec8061178630145f682070bb601c447785fb00ca1e4c3cd91bd0d621a7c0d7814f03c203c4918818880c3051405781d9037604cc1df806100e2019441187930e7e120402e820700e2019441187930d623ca40da9529170d018609983bf028a02bc0ec812900c606ec6448ce5040e48ac0d692e309020b8434d8747029e1ae40d781e103121a9c349935709363abc11a80608267051405781d900c606ec0998c8919ca081c0d6869b2ac104ce0a280af03b2014427c85db1f6a3d3a057c063148e2a6c11d8fb31509018e0578133153206ec031814500a22a3c9c083db20e215c450f806704d904ce03181e300a101860d6869b02220554030814f02a64cbc9c5913b026604d43a382df0d7253cc0c486a703de0e941ea91171de902be0a281290272044403180af161e3494aae858d156d02be0a281290272044403180510ca6019c04fcd91242201d403b8383090a148c00680b5013d018e09c81bb0476018c057820700ba50ac57792990e8e1bbc179826116c502be0288a83150a02bc1298a7d0c2e4e12057ca1f00ce04e4028823b028a04a43438d890af618346ca4063827208ec0318cdb035a1a6c0aa80671631018e09c820d009e019c03080630476051402884f903762bbc50f8217161e0c8c9b7913b035a4d0c237873d0e8e171c16f82e10d361c243a586b9029e06bc09a81890d4e1ab435481ef0e0a0f541e183af112e110427080af06a60df2106c1bb028a04a409c823b042a181430681550d361b9c17782db048a360c11a9209279a0832122c38310023ab210acea724123b8209ccbf703762f0c5238207159a019c5f681390d424cba09cc14503b20552028c13900a206ec10a8bc314d2306c122806500e232241268119021631f2122c139042a06ec0288c1b14d2023463e421580a204e4aa38a59042a3fcc54742158272551c032821500e22a6a10ac1392a8e04e40e28065042a06f44b4421582f619342f4881f03762a6418e8a8f2cee0f6c818835920dd04e6039805102d62a5c16e8cf100d64b8c1df813882f7193418e861080a30144032861702f628dc50f8a4703eb0aac000417b80a206ec0bd8b6300a205ec5cd805102f6019410783810e1e1d7c90184fe82f7019430b81bb02f601cc5e180eb0bae2fb20bdc6170b1a17640bd80eb010201aa0bdc1bb01020172028c629038a0dbc0fa80511a0601cc54b8dff0b222c8c2bd8b9b04c205ec2a8405183ea08540dd824500a2083c221836f203a135c7fc40518dce18a40e28a47143e28dc2bd8051012109161b787090ef20e041078a9b146e37fc2c68a0e842b18a40e2836f037632246ff859115de15ec10a87790b6108560dd8bc30bb21b9c5b18051118907d6076879b0ebe06ec1c88b631736364c51b41bb848a06ec0fa8419076e163410a4245837607d4076841900ca185c3ca95492a162d020e5c25d000655b20ddcec317a215b412281bb148e2ecc0398bf70492023403241bb848a091c5e881bb03962a5c0b5877119e109ce8f0952283973b0c2b6824903960192124d30d1602135c2c8943a8397091c1228bd1037609243b186e703964ad413994fb153109ce39f86e70232548c8ac8c42839718a40e584dd2a46310a124c245048e18a40008bd103760c6c2f684fb0396137408c94fb0562310ca9c859325c654ec77483bf1dc20314b3c41bb837601aa123c483048b091c31480012a3e2f4418d8217048a0ad4003826b133109160948067046e55a411dc111022e2a1211bcd8910023b8210bc5671632) (ReplayFast.packedGroup 6 0x54ca0b6c68521fa17a401187a90a6e0c2434a80ffa46a156c34040c38f4e470c18e85e9002a45543d380ff05a240740dc831d26ce470c0b680c303c207140ec84d10a0e4ce470280e9038107160f080ff1bfe1e9c702831d22aa00bc2f4917f038a078e2ac91fc838b1e9c18e80ff1bfe386406181c50371078606180ff1bfe1e9c70281b9063a4d9c8e1816d09a6076470c822f03833f7c6ff945d0ab207020ecc0c301fe37fc3d381b9063a4d9c0b69155005e194c297920109e20ea47ef81cb8b8a1622061c0ff1bfe1e9c0dc831d26ce00bc2f4856701863a3c02483b506060c5c17382e505c62534ad740c3a2aa03fc80e8dff2386194c28483a90186189c1a5822f2be507169b3816d1fbd03fe07f90fd06de1e9c17a82fb06e606e418e82fd02da45542f49367005e0b447ef8567038a4d9c2b3865d0f3e0d2c0e585092415072e5998e8e838b4d9c8838e8f076a174a07fd1550f4e0bec0dc831d26ce05b432080ff24023f7c32080ff089e1e9c17a837303720c7417e91c30bd2194c2b383a90cd6117c92384048383599c13c934a837f176498541b982da14fa0b3c167268905b670287a70bd249cc8b68537037e06e40db816d119a569c3f841bf9c0a00048aa82d10a6e194c1d4916d241a490cabb41bb8d060f8a0dcc653075253220dbd163000106d624985e9238600520d7c53b005b0004137860d1dc23f94016923f07c608f4b464009805e13ac004418ba0fe3e2c25290788313142c06d967508c904ce5e08b61031606242c685d9026600043748c19035e320c3268d730bd20ccc15880370ae2186488441af8002185c1558aec831709845764133831231ac2c5818b0ef22f040998a67035e09740da8c7f0b9e0c9a0dacc6b03161de45e0813314ce06bc12e81b51906185c2ec858b01e64c0cb1390bb18321d64899810905da16fc0e08037065201720dac1890bd2062c3bc8133035e299c0da8c7f005e173c1ce41b598d6062c3bc87632b1e06220d8c06707f906be635853b0ada52420a7c5e9005e173c6d783b282672f040c481330fde053c1584133831209740998c831ae60ac45e0814f835e053c02e41af82320172099cc6b1782162c099418b9782176439586e7031231ac2c5928f0e66306430b86190b86320c01b82ed0c9a09741218b610a7e299c1df8560831332042ea81890f2a062c64186172a162d820c5c071190106266408071281505ee2c7889882a700bc01b414f8002053c2c68b60829f176440a82092c8e0efc1e28619190631ac0938036829b0a345644149ac72112c9f64139aa1e54e2078ce8b0a210306266803680cb140455f4061a23e485a028d37f000100de0288061006e0d2432a90df17a20c6c8af80c101e204e447f8ccd15f60194b288cc4827304e42ec806101e200dc761856d00a20524498858b15f649bc032414980c200dc18d80510692195486f911d01e200040a681490f02557a0a6c1390bb2018401b8ec30ada19542f6966900c905263af85030b1600dc028834900c20c6c32a81ff073e0d340788ec30ada516a09cc05100c200dc1a4865521be03c4761856d063600044498be115f6162c032945b2abe0d343c09537073e1d7c39d807281e3014403080371d8615b432a8bd10692437c2bf8ccf180631342c585d90c3621b2060c0c12a6e58f44504037806e03c46438bc300022bbc2ba813913a2019c02e81ad0e4a09dc1fd4139806e2bbc01b80612a3e32140788c871786014463e965100ca389460d826b16c503c601b800100c215fc577857b01e2547c0bd831d01b232140328fcb27be421a078c061006e01740008aef0af615fc5e185ed13a2019c08b80a71b2a03e48e094bd0a7900de078803705c655ac09c853f0a7209742b68bed0bae0e145a0413981e200dc171956b0002224cb218be10b162b34b478667255a2fb201bc0f100c200dca8f831d00e604e41df8149224e2fdc5f6893500c905260788061006e0c741bc856d16820b442c68d43295104e603085ed0ba63d9429f410788c241ba01bc0f100020de401b81070a7e14e412e856d159a019c14686cd0da61b6c3c184e51681041e083856d26ce0de4078803700022b34033806105a20632083c0610bda04162e98f650a7503de2b8800081e317641bc806101ee0414a8f80f10002019430b899905a22adc033857b294e06343438b7e820b03dc0828379020e26641428b9b03622e1a083c065020e018418e8b9b00ca17b427692032106181c141410780c20c745cd8611172259445ce410581ee01842f683790c9a06e45cd82d1037a266418e817b173a2e44b3b95ac81ef041407b8106826b0b8c03741078002163403281070af6176459195091631041e03286170bb206dc08380650c2e01842f6837900a20b4481f8351026a0d1c70982e307260cec29c853b031e0a6c149410780ca185c2b6800128ca0d340838351026b0aac56f410780c215fc2f6805105c657e41c9831719221faa07bc0612a3e0144269810500ca185c2ec837905a20004083856d0afe04d407b95d7164904d62c680510ace28141308593021e540445685510ef2001c0ff81090db60d1c2d3410780c20004329951f00a2041c2b389f913de098415e950113ce4d64003410780c2547c2c6810716324f4c5874107800209842bd80671fc246a40c64105820a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c40019307291257e49d0806909aa33b42039273005e0d2487080552382015c04b91db06c6485c0639167072e500a02ac349038e0f94066836329ee1daa017c0030bea00bc2c081ec805f01941688003291249cc038806919da541401b93a1080e4b441ff825d2bf24c1c076879121961e4c3a986e70d8603c401785f50baa1aec48091d90b0e485c2c895bd059a031c157959d09ee528c954968300aa027486089552baa2e6202ac145034613e411580010b02464c29c8a4f1f06157c4438421060a35b402a814f0d823e94aaa838880d301c4034806580e203c41a380030bea01940f48581242e161c0f682cd183d03c603880f1024a048c017857900064d343c890cb0f32199c3c987530db65224b02825d006e139408e8b3e81e3048c078802f0af2000c9a687990cce1e4c36d948904ba4c7c272815106be2d5a0a8c5790b2616c2092c1230bba185c078802f0af2000c9a687990cce1e4c36d8b7d04ba049498f84e5293e0542092c02f024615e4092415186be2d32091c02f0af2000c9a687990cce1e4c37386db29120974272812281e300bc2bc8003269a1e6433387930dce1b6ca44825d09ca03c4091ca3f16920bcc08c8b8e81e300bc2bc8003269a1e4c36d87990cce522412e84e50dce38e42c580f1167628c41798119291503c6017857900064d343c986db0f32199ca44825d09ca58142fa8003006e5224939802f0af24d343c890cb0b0207a429c91f7299e161c90b83bf1da2031c078886317162d7ca558b4e80d303b43c986e716fa09741f486c303e60542032d16d1d8900ce3318000805f01c40178391157d00be0178e390b1a079c55a402f805e03b43ca85d500e200cc51396270b1a284a019c0710d860f9c12e803301da1e4c373825d07420bcc08c8ab2805f01a48988003005d00ce56a8177155100be034803315622df40918b7d04ba2ac407687930dce0c840b7802f00ca2b5a0b7c0ed0f261b0c1c5412380d2134c07687950baa033c0c98188819f0d1c9d491968067000c03485f50b020d0c0008071019e19c49ac82e3068e004c26986c32c96116c1158121024614ec23c91d90ba60cec0cd82ff0065033eb0685d501da1e543b7858d155a2afc8ff80ce80d31b0c2fa8843035e2bc40bd816f02d601c40348b2e82df05bca03417b957201cc5be8b0704ba05ea0d7c419165e185c03980ed0f261b9c1af816b235e09f455c406581da1e4486587990cce1b0c03294ab0b26553c55540658bbe1b0c032419b85c64e9c95e9321209e250432c41899bde00da0b1c163006d05b61ff8161898200da0aac64f26bd05462ea87331d76541a0a7c3f520a5047e1e28000820b4e6401b40ff8bb21e8a061c11922f9026e24980010012026c1e283c3078e2c2c66589eb0af6019c08b8905227606b49c582e105be1a6c3668709186a2f440f7815502a231bc37f81db06f60d7415b828a8137124c00080090136159c4f58a01284e162c3a186672d1d026e00080090136045c2e185c908fe1d0c39480c316424f2458540c3800215ec0d8409b813600040048bf5162e15ec0338403171d026e004945500022b545f48bff0af6019c0fb9426805b41a483184a51f090026082802d0012030c07f800104de489c90f80230022099c29e402d8186124c04d8009805a50540a780c30926041401691230e465494910850f01fe00bc00480b702c205b49b3916d023d05b699c93672545058605b93392a4a0f44917803f01d20b4408fc5e929f647f40d74009805a475408284e909d603340618105005a124c891802f09d6066c2f4800909d202f408f816106d209020b0c1610695047e06181050a0a482a016c02d016e03fc9989150805b030c07f9331020a143c27484eb092600bc2f480cd005a025c08f85cf214a12c40e6402d82da00b41e7802f0bd21b5429d402d8186041491084930252143c07f802f0bd215fc29b81b5014e47f4016416d8186041407f800121fe3da48cc922704dd041606185e90f1243f41b38e6501fe124c01781b502da0624082912726ce14dc16881e326fa3d0c2b341058c1a0bd408241898bd2030c24980ff21fa05b43c48189000200bc13781b9038a0bd42e98075001a11e20e2c0c3092603fc00085e90f1243f40c4826f2422194c8338ee12352014c0e0803b220a38a49a041c18586554442541b98186124c07f80010bd21e2487e818921ba09ba0c4c5e925be4f2c89382f5249905b6000900f01f24f2ca5e87e504dd03fe0618001092600bc2f4850b0f1243f40dc80ff213e403c872910b01f2174ca5e82f529f903fe07f80c30a1639942f487890a3e05b42f480c30a1643f422780ff0a3e00bc32981891076419c0e681d52596448c20892af0a7d05b60b680832bdd05b60e69219010a250207fc5e90186142c3c490fd0372147c07f912705fa05b40e082710186124c28590fd0b2200bc01b861911c24c220e0c0c3092600bc88281c104ba071411f8e830fd107162f480ff0186142c3c490fd037205b489382fd0a3e09c20e0c0ff0a7505b607f91271b7a030a07fc0c30a1643f4249860d25be03fc0b641b986ce48020b6c001100248d4a7e40ff8bd2030c285851f0c1a1e24249802f0d0a13c40b6853701fe0f44a9683670b120cbc1a540ff8186124c306850b21fa17a43c4851f001e003407f923f03f2) (ReplayFast.packedGroup 6 0x9041a3807d06be54b40e381d5022a164c3ea834d05c60cf40c091b501e10226171858b06be0754044811500fa134c1a380cd0bb24b142368451038e185c01780ff0c3e3d5c89c8711069a0e0419e833b03fe060414d84af1f72201498540898826031c03e8289019a022422881c6811317642b9926e80fb0d7c1538659054e07640e3807d0b22097c078407da6b20a24017803708e2175c15381c70b76076426d801880830d1c01782e30bae18642358f1f0eb20d3419e833b03020a3c93c83ff0b0a1644b43403986820cf4147834d276900de02b836903b600bc30c809103cd00be0c982a705fe00bc04480b1017602f405f8013050e44c4279402f868e0bfc313802f045a0dc418c80370ba20c0c19e8341004a0b14a4e4037868e0bfc18c8371006e0d0c28685150666074c0e880410072305401280f502421ecc460807c845b0c241978286805f0d1c17f8627054e087c017832f2c120a1a10fc34705323bbc19f402f85fe0c641a38371043e010460a82eb004a0d04017915b1951087e32c821f04590c66182832106850b3ea1b93a90a7d0ad615a8248855744e486080f0854f0d1c2f882e30ba64ec40c7819306c61ea498d428783260bfc1ac423d83e605ec80a80f0846716340bd41878b1a071a0bfcd8907223b72097c16f0232048a057c6df1d25028611e9131025e07040c382330cae0aac2c680a10232098405782cf055902be09781c1050e08f40508119048605fc8988187055608cc04581ab04c20da479080af054e142c7e88f9b0a6e43fa057c0af03210a9e2f8865706ce191a050c12f038206548988187055616341b480a0850f08f409791310382061c11986570b160aac04782a703ce092408f8286854f046415382cf8dba44ccb0c94d902ed08f609781c1226202740c3961b04790a8e237858b0507047c8b8417f825e042418c817e847b053c13582aa82ff08cc32b817f047a1894151852e847b195c31a83a2830f061c10641c189264552097d13103760704882828322aa14641c1812f216249141c782ce838344c41418bd1226207040298283001206ec32b831b23ea1844b3683ed21e2376483b806704790706898828303760c6c2f6839b038244141678e03235200ea167cdc300ce08fc138c26b000d09be0f381db04c2015a0d3c193068e50e20cdc44d24a5065e138819b09b206ba06ac333018247a41a18161003e209a026c0cd01aa01340ca823b013a079c08f933c832b185c30c815302dd035602680cd032a054c30c80d4832b03340ca809d054205bc30b861f0e22065c964828f1a2e069c1c041978c2e4c220cac04d019a06540a9816f0c2e4c242c883330b0906560f380cd009a186406a816f05420b3c86d40d58c9e02562f8942526110136039809d009a083c19281e901aa0dfc1bc826f0c2e18640b780c107560ccc0cb819502c20c142c48585058e0a6caf28339004a025421b40d5813a01cc10780cd04760354943404d80e60de40c083a70c320eac03c804d075f352c3e58d1a875703041998358874f0274039837f841e0a849cb4325813a01cc10780cd0542186c982861f0e121ae419294eb02dd0c9630d832300e6083c150812704760dfcadf8325250d0e960a9958d00e50e862d0832f0b0900061fc8000873b0f54000439787b200021c8c3f300010e2e1fa800080cf019c00043898aea00021c3c3f100010e161fb800086fb0f6c00043698af600021b1c4a108f10676250819c86c312848b34037898600da1acc4c5006d0d0e26380368667102c01b432f881a00da0cac195006d0ca625f8036864f12e401b4321881e00da184c4e3006d0c1e25d8036832f065c01b4193832600da182c475006d0c0e23b803685ff133c01b42f7899600da178c64d0b690b860048c5885bf17bc9fa42d9a60e58ca16ac20f084d0b3e26f8248824f0a840f4861b1e421e341678745006e09240f39125077e049a167c2a100e63d7412440a19e4221b2026c6cb013a01e40f7820f014201349758e22859b09840f142c38c2e359215ec1f3041e075215cd0171001096612c8dce84cb099400042b7a1c6085a001c003154101e60018078856b000c16a41878006061a03ec00300f90abe00184668063000c018428180060a020bcc00302f10aae001914a822b000c08a429180060a42154c0032ca90a9600195ec8543000cb2b4295800658fa146c0031a190a2600195dc850b000cac5428380063a8213ec00322b909e600194d684ef000c9604271800633ea137c003113d09b6001886e84a7000c66e424d80063122124c00317f9091e0018c1c848b000c646424380063302120c003170508ee0018be68457000c6644217800631b210ac00319a508360018a2483ef000c54041f3800628f20f7c003179107a60018bb883cf000c5f941e380062cb20f0c0031669076e0018b8c83b3000c5d141d580062d9a0e3c0031751071600188728373000c64941b5800633620d8c00318b506be0018d008337000c6884191800633ba0c4c003186505ee0018b5882ef000c61f416f8006304a0a8c00314d5053e0018a5e824b000c572412380062a9a08ec003161103c60018b9681db000c58f40cd80062d1a063c003157902760018a4c80e3000c569406980062bca032c0031525015e0018b1480ab000c545402f832200da001c07100ca)) (q (ReplayFast.packedGroup 6 0x137c7ee40a3995600da047c03709a2193c94b403785123c84047861b0e661d8c01b407b80460d8a03cc39d072e0cda01bc07901f600da000c37d01ee000201bc08f0512186c03c8f210f1a1d7c03d823b01fe079c09080370176047c23683a502da1ce203dc08f0c363c84144876f226601ec12191af04ba0a240478f210c361dbc3a0853f077e449415a407b826e023a03cc07b00f204c4047832302a602848d886eb0dca1bb433386b71bf204548988b01261a164426b80a3047a057c10685730b61028e0fb8301045501e603980a1226201e4051407b80f601cc047832301e60d2c08e85810272598203dc07b02630764166808f05121ba208ec1530c9e14ec29c8f1926c2026406584e90b420d6c9a0409584d601a203dc289023a1764047861b0dd20974148853b012a01ea08ec08f0c360a2412080950dd2097429d856d037d03ce32780f30c4d03fe07f823a814717c40518130815f170c05782ec811f052404782410476047409a86190b86054c9ec8025042a1b9c0fb870911ca0d7c10b4135811e09040aa835f042e0d1c08e823b051204d20aac08f04761764120811d05220a240fb835f042e0adc34e90d701d60d3408a828f042a0b8c25b92c50a5a4b3a047c35f004a0b441b7808f019a07bc04e8079075e055403980ff041e34ca0aac3af02aa164498480a31a31023e047836f05a20a242ec81d304c201a4076820d054a0ebc07595bf03c60a3c0a984b7259e11cc26b81812881074e047825d0512075406381f303d618640a9880503a507ae2ec81c98f0a199c017408f85a20a240478d3d1a76072485d829505a234f469d87850cce3f34017820c839303347e6809c811f0dbc168821b21e604540e480cd013a01e468c808e839317640e480c7011e08320e4c2890ae607240ea81f303a6054c0aa86190b2206fa0e9d3f303b10526144818903d205ec0928261029204540e4c5730d3a170c176962f0dd505260f4817b024a09842ec859b0b0e0a3c0f885c321ad005e8398f87094a41b2002c31d2a3e3b0c002801720ea0724ac8903a808b49cc1494017a02e188418e951f02924202002c31d000a07246e990170c420c741c2906520de47b41d883eb221a116400b81d3086e011488992730a75074e91787ee800b405c310951f063a3b0c002814903a6032c91e903083a755ec818414982921182002d51f08c2104c18e91272b0e494498380d9070e0e2c6e68dd7085a10846bd8dd103a6001415881eb091236046cd87310f2e056c33e8d891c3636c2002c5470a96376400282cb2ce507ae15884df1a1d074e2f683d32b0e158c3638dc2839342041c58dd2835f05fc76d412f832206bc0979158838b03041998432832f07ac43a418f9f2a42dc25290ae8307363c781838b1de5053e00f82e9224209448278874824f379c2528dea811f023c1688d1b1f9902562098591064616142c3864f0be20554321959f109500660668323024e193c30d801909ae3c8404a40198646049c0a982770be23c8419192d100320ffc8f495af003e0d8a00cc15305420062090c1e705420a0a07fc1ef013a013426b82d481e70bdc07f827701e503fe02085f12a76054413e82170146568c0ea40f5829e04640bb40f381ea03cc14480411e420bdc30c85f12a76188407f8647069a3c7c310906702f503fe02080a305ee186431284d721ce00641ff85890b0a0a3c2c89687048207cc0ed82951df6092a07ac2f70c323c84144804103de013413b80cd00f2135c68b95e3003103ce79082f705120104079809d03de013413b945081e70bdc30c8f210512010407981510dd2097429d856d03e63c7c0e495d481e70bdc30c8f2105121e8c13b8182811317c448085d28083135414480378112134c17f86191e42010407a803701e6105412240f385fe134c30c8f210082022407a8037004a03fc079841502d503ce30c835101e605ba07fc61921c500de7908041004a0bfc0bb805d03220d4401b40f585fe1864790861f0e221e1433386210be203d402e8b3106f503d626982ff0c32022479087a32272010492083ff296203d40f1828d10d903d630c84148113135411d802503120a4437440378c321e8c865878b0b7a00da020c04109a60bfc26a8089042a136411540898b16022205dc11f24c5022631084d70be2191c1a68f2109a60bfc30c808909b2438c122408984923d5c099404189a6065c17f4037803257f4319402f86d216ca012c34705c600941a0828f067a0d34853802f006e175c30c80631e3e18642c68785039e0222012c181005e00dc30c82a700c600941af8289056a436c26f816f008206e2012c0bd06be060401780370bae1864031802503de01a42c680911f8a15b414f4025a60e00940c0802f006e018c05d8041054102ee2eb86191f8a438c1ff834d0cf209ea012c18f030200bc01b85d70c324c1c0318025051207b42b687851f8a199c1ff85850b22553a044c1ef2bfe01a203ec1812802064a012c0250536161c2c484551f81018e017808904820d1c03e80f51d6e3c5486f852106be0b4426981c5017602f4175859d258a018c868809722c21b2492480e881eb0b8c05d80f506da0224120807d068e167426981c506d64b144a08f1511ce018c8688527012e1f0416c40f5868e0cf40c780bb258a02241208363017b45b4a0740bb8112) (q (ReplayFast.packedGroup 6 0x185c2379637117e028403940af800602a42eb80af01660c7c0e0807301760df4b288b49017a16341f58d5310d902ee2eb8c11168a1634a8440b3815e08fc03380b3149630445a2858d058502ce0019155092e1344050812906fa1a1cb458d8a815f175c5ff82b10b2e2cfa055d30b01661e82054c0f706d22b42013c02700e5028e1b48d94813b5534001408fa7de1182038d10d222e01c4010819681030e141c38dde80ff42841c88dec80e3063c038807f070a049c6d5407fa12212947c840719bd60e1484a402d87da014200bc0170059019687c922700a1018e1f5805080af064c1c94055800617ac2bf92bb1ed100de01b94bf141900de26f8036809b017405581fa802f369c1c880168083000c2e781e4806f136c4fd4031800645541688456804b136426d8bfe8033099429b81b68007000c00c816f0c2e3c8401887330ef200bc03840198006079c7908041006200dc328801903d20d140128249013a023c039843d00fd000e026800300c605ea026c003009a010402b805502ee09bc1a280650c2e186405781910486194403fc0c10c4d019602b826f000605dc2ec80410062489486b40578006015c126806386be010202bc003009a01041af80f501fd000e2ec80310c360b7402b861f0dde0bbc02680410142000a02bc0570bb200c4026861b0f1a1d1416e807f00c604f47d0806480ff0134097406380aa023412940578c361764018805709ae1e8202bd30d0081013602080a3004a013402b81c703c209ac0d8405780820284142805700c607d40bd406380ae00c413581db03b204f407840578062015c0f1813d01d901361428f2100620aba020c063009a010413e815100ba00c403f81b90c2e020203fc03704960efc0998f450c32042a031c0a900fe018c0268041006202ec09181c7049656241df8619015e042c0da40bb808202a4018804d00c6176430b861f2b121b8c0f990bf051e4b2498440a980620104026806304ba14fc1df824b021a0a0203fc03700c60104026807f015218642e085c301760bb437687452562042a05dc10d03e502a6020807f009a00dc209862900c61764018861f0e2207cc78f8381021a02562ec861f0dde46bc054407f809a018c018811900d3082408c817280c709bc026804100aa176401880630322185c0ed861f21763d5c0758fcd0e221b8c0888355071a0e02031c5d90062076c031861f21761c4437193c70701018e30c85c302a60bb403586e7041e4ef2026c1e7008202740f785d7008200c402684d700d201fc124846f00c64ef494d819501fa01ca03fc5d7019a013426b803102de185c94d87090f6a3d6408a85f3070247240d281ab03d2436c68b863d064e58a2034c5d70082013426b8031049201a4406807280d306547a24063841e01cc0d2944102a50106020803700c6071c01281b102de09ac0f0406380d2018c0188f21018e05ea034c02500d207bc04a824680d3009403480310c2e01047ab835104f2062408f80310c2e3d5c1a880fb0c2e11ac3a285d90062187c37792d480d300940f481e723921c4430b803100fd01060128041050a02ec790806903de05bc06683511e3d01a605d804100624a3c374877904ba14ec2b680692186071a034c0bb00624a3c3848f21018e09ac8e48068818f38740ea40bb808200940bd81e9050a07d40924041804a068c020824702ee3c84314803102f602ec30c833308a64b44a5883ef023a045205dc1e908261ccc78f8709070203ec054c1dd0f0a073c85d90d7055a046c15980d101260d7437e86748083006402080310dd1010609a80410c46097430d8f2101763c7c1a680a926bd02ee79080310c361ccc38480410c46031c1bd8369069a3884056404180623c8430d87330e12010409a8fc7021209741c081ff03a2075c0c08e51051e02ec2c44135812a0752098c333086d048619995c70755047630c8153049a12541be8d60821b0984106410b866616142c482c7018214fc0e28439223e009493840ff882e042c0bd80fb84c20492079c47d2626124203cc3bf287d00c62c6810d051203fcab6825d022a03cc03c80fb195600c207dc58d01f6061a07fc0f30b1a076c14480791bf203fc0c3410d86be03ca07fc0ff06664e842c2853f0b220efc8a980f081ff136c2388923287e0ffc1df93a10a7d03eeb2880f081e70a842c681d503b601e430e80f30466009415e8295056a3cb41c040f3864603cc07d811505be4434a5840fb85120c8c03c858d01f6097478c91af07fe0ccc15586e481f7150cab64001a24a061400040798b1a187403c8025051207640ed92d122620a840798453056a445c16f929d004a44c415080f30b1a05ec1449307235e1bb43a288c9073103ce2c681d502f6061c0b2858d02f205ec73e8187051e4b242c6817903aa335c9ed40bb885214fa03cc0790b1a0a240ec84d101424ebc2c6817b0542076c0f9827301e101e62c6861d03b207cc0ed82a1052a02ec15a846f08fa1d1c37780792a46071c119836f2c3901e62c681d905121174150829503b6187415a846f017611f43a386ef1a4e0bcc0f9810d0e2209b40ea85f32a7602f415482d10702445c1bd8ecf0402082c131835300f102ee2c681d9022a1634144845d05420a5430e82b50176071c2f8953b01ee54e41be85811df102ee2f386290b2652b41ff8333203e) (ReplayFast.packedGroup 6 0x1cc5518021023201a4017c58d174900b68f6910d222e00441dc910100e20582010c0a10002000c01785ed004204a4030806b047201340168111011b125c757402d800201742b388e50e1e1d7c000805d005a50c44fb4061805e02342b380610b1a265a030c0030bb200244fb861706d24c2c83d8060813b0da4a53408d82520234017c00100ba2b24050823f10fe02743868bdd0cce162c01740a38002017439a806a81430004001805d2a3e551c035409d95920da400185ed00420004001805d159221fc387875f0e161b3c0a28067005a05345fa825d27061fbca07806b17e20fac343837d04b1024e033919d07010236000811100ba081c1688ea51daa10fc76940638006019c0518d890c1a3642010c0211619018647089f713e6165c4cb402d8002000c1b4805d0c9a0024035820f11ca1c3438786670ebe16c4a4284fe8043000c5f5802100d60024a8f8cdf13da185c088817d17090086000954700b90006001831b0006455400080210142125a010c003000200b40948bd100423b82027c58d04110006001808d0382018c000804f00d611bc5e880f28003018c04680610002024c5899651162d024e001808d01262f440308001005a027405796511446548c57140af944e548c573409380061bb43af86ef013a02345e880012c1a176430f84fb0b1a137455f406380060234016809d143a2c3408c8bd100422b748d886ed0e8a018c23e408d80062f440108ec30bda0234016953b0781018e04e85c9106e0efc770800300c200b48aa878f02d2018a046c00306d202745e88021011a04640498d57012102361b48001005a027492d808d012228ca046c0030002496c0e0806b06d202740488b85171e02345a74093800607040308001005a28ec51a8a392ca228fa030d3350005013e050802d1d3e0272010c00322aa008428f80e508d211842278df48043000c000802d013a45541bc806109f20704050850b0a2e04a475388011dca36240ef804f00423b740d784451d460e54049818124c248fc74480070cca12248be83571401024e001802d038204a405091551002362475194e3072a3a9c069850b1dca077c27c83791d2a237418a82191d121af433b80930826448c41d953280433b9488690e51dbe00841dc819902760582030c00308c201842108001015e4cd4a5640af805a1184030842b2af101860018461005a195403080e108d2032caba94df07450186001933500c2112ca7c92a925e6023a030c0bb015e000482080b700c214fa05dd58708c200b421180c125e606747dd8016815f561c230802d085e243c06d808f21f2112c92c80ab802e0d62054c8ed116a0e446b74001800602bc054809d0002449c2b681fd0bd200b405e8d570156163405d8b4e817b000c00494df08c2114c7cb8367073502be00180a9266a449c2b6861b0156163405780bd124e000c0048461000217a4016809d170a114c08c92e32a7611a4070817e817b000c00085e9005a02745c280bb823254ec77040af8006449c2b680a90002186c055858d266a02bc04e8771171502be00180a9000256c499a94c900120df405780c125fe41bcac38157206102be0018009020d000600180a9224e15b401680bd0c3602ac2c68a330006449c2b680a9017a186c055858d266a00b451d8003015202ec99a94c9001207f4057837d000241bc1df84610a7e0ccc95740bd800602ec99a94c9224e15b40fe802d013a176452e837d1aa6231451540ab800617a404e85d9015502ee0168a1d03fa00b404e8a5704d628d2054c003001200b405d8a91000600b405d8009013a02a499a8a9f2a720df405e8fe304c228e205ec003005a00240fe816b017602740359335153e0df42f3846f05ba097417686e50e923c8c98640bb80060024035809d023207f40b595230dda1d1423e846f08da4b8c32a85e9005a01b408f80d5198d02ce1d0808e8153000c00481fd02d60274016806b14420464a9186ed0e8a11f42378b1a805b000c01682310452120a016c0030caa0d241cf83a3057e45a4001865506920e7c1d1917b005a000c1a48655074647ac0599257073e0afc16980030166448ca0a865506920e7c5e883672afe4d5489880a922b60d840c5402d80064cd400183490caa0e8c8fa80b324ae00b2059c223000502a6001865502c5027600180b3038201cc18f809d266a118405480bb017a047c5f2837d2ca241bca648be8817b000c05480bb0166070404e846100e60c7c99a8bf128be594483794c917e902ee04e8beb023e2f7a054c00301660c7c0e0809d08c2355c99a80a91aaa02eca538bde8177000c059831f266a070404e846120ca45bc837945f1aae3554892837d0e8a4c0c5f240a380ce028a059c003063602ca015c0030c1a00ac6de8ef3070e3c0a059c003016604a48aa8497014208fc05d8edb017a019c11b40bd813a2b1a05dc003016604a48aa8497014208fc9b38d89266a019c568916f15960df476e40b3800645549ea8496813b000c111809d29f6000a057c4d90bce0df41f0409d800602745f58bf1167a0df40598bf52ca201cc0e080a109a21a1c11f81292d162b240338d8a813b000c8aa80af0012532424b831f016621445a28b3f06fa41bc04e90308167000c8aa8009092e0c7c893856d00e64c3426b858d275902be2eb80af15aa2b445658aa90b1a)))) (q (q (ReplayFast.packedGroup 6 0x8c0199415003e003c03d80d102be02e405b80898b520b6203dc07b01b201ec0af8177016a007c0a180230036003c06389012b560c5a03dc00f003e02540bd80ef025601ec04080b50286022407380db08c2104c72c8f371f620d3c76a40898102003c00f80950046006c068808906c6052405c83ef036e505404b80c102aa189a04ac0d1017202dc2d48efd001e008c00d8901018e007c0bb80b501ae0c5a03dc00f0046006c48080c701a2007c03d80eb25e2443c12d407b803e01ec01180b9001e007c04a812b015e04f400d8901018e15b406883ef010202d417b817f1232037406d9415032a3a3c2e9823f0ace03c4183826108c602a44ad40f1817a08fc2b38007208610941c881d681bb117c0bf40ad95662b2456d858d0159025e04b80bd01d1035e0dc814281a3044405c8023222e3b8a040c0230172445c07280dd01ae06dc007801b003e505401180c71202174c1b180c1026101260bc80f1092e012203fc07f03c5012604081790092074a040c0f101a202040f280a102ce03d40db41e581a2028407881b5214902060bc80f1092d01fe040807e83c7376c84b838b211905e605080f102f2043406885550a7505e609e80f101a2074c05081b502ce42940db813d0252403c26992290a4902762ec809c81eb403c1f540498142053407a86230c4203440b380f10252403c0bc8de921660e2c1c2909d21260124966951d12024b14881400180020aea001c2b90005001600280028013002400141e18582000a04dc09b0005067e0cf800283bf173c00141dd8592000a0c6c18d0005036606c80028343068400141db800245920ecc0012411075e13a800283ab0eb400141d38752000a0e8c2f100050726000868a838f00048eb41c58002080a080c1010005070667e8002837f000c00082e0837b478c00141b99922000a0dac0012d2506c6000967c835f000487a41aba15a000a0d4d6670005069eb2e8002834b184400141a3a322000a0ced4c9000506660008a64832f000411a4195aa66000a0c8c00122fd063e00093a283173fb4001418980023c6a0c3c0011ea1061600087ce83071fbc001417f8fe2000a0bdc7a7000505e60008df0802700040094177800253420b7d0fd000505b6988800282d73da40014165a03a000a0b1d1270005057e702800282af37fc001415580020d2a0a9c493000505463078002829b182400141498c9a000a09ec653000504ee3018002826f17ac001405d8002017209ac001148104ce0008a16825f00041bb412780020b5a092c0010471048e0008960824300044eb411f80022f1a08ec0011585046e0008bca822b00044e941118afe000a086c60d0005042e30a8002820f184c00140ff80022cda07ec001155903ee0008b6881f300044c840f78c0e000a07ac60b000503be18e800281d7095c19a40478006093c02383650669034600180d101423b4c0758eeb070a363c7e98efe81d703ac769800123e247b2075c56d01423bcc0c183871dfe3c14775403581d600d40109606806b03ac01a806b0002000c20f858b0b1a2acc4cb8b7b05a2019c3438dc681d70004001803500d60284077841f05a203ac3069053014e371c1c59047221a533a075c001000600d403580ef00d2028420f969309a6194c1d4860f0a4a2c4c2b6912a80d3000402e80010006134c050836900d207fc16880eb0fe103be06785d90c2e072402cc021143501360108964806b00040018035069a028418e805d14ea01644f640358002000c050831d09f2017406780f50fc603dc102820f0426013401a8a7513d900d61a88353000e0b8c1c981810326136c25584fb0ec61d8437387531cb6248425492770b9203bc344803505d903de000851d00b903d600081bd00b903ce3b68711283503c6001831d014103b60008132819f033c30b80ed000600045648acb08de028418e80a705a22aa42c68dc7070a45c2076c0010006028416880ec819f000c050831d047e019c1b480cf00a603b682880eb8c1a414a06ad29b0ef1034e00184d30ca602840b3921100a646a403a8383090a3d0403b800f001a18341a380b7016a0a740a18e5d1d023cea067c003019e0282068c3c11e05033e6f6860d1bd103360108a44818f17b400140bd80020b4205dd4bd0006180407c40afab6e000a050c0012af901f658b80719642000456a807101422cbc34c8af480e32c84000846f144e02bc57a8ad50bb201f455f82d10b1a0f2c2b380bb22e2187c78f83bf00e102ee30c960d1a8a353c1a38193251101f60508b2f015e2b542ec84132cb60a8cb06807d068e0c64067853b059e0f4408f8060815f2b542ec80a1165e02bc51384d505fe2c2cb2d8b20815f000405780a1165e2b5457a820f1642451c79a40af9642000457a8ad501422cbc26c82ff0d32289a050cad5012a159c58b8b2109ea2afa04ad51f000501a61b491fa80c3000400182d1205e1834821402f800601840d1807300d600bc03483bf2826047c5d28f69012a186430d816b0326048204ac001191e176430f8f1f00e31c441c08fb5012901a6030802f00d601cc2ec881503520424034846119aa01c404e8b2e80e3186430d8d5b05fe069c0b54069941a252426a80690c32186c0b583470326074410f81210b3a0872034c001191e2e94209802f0346176430f8f1f0e220e0499f809480c3) (ReplayFast.packedGroup 6 0x3bc0048125007a00a400f872303820b940538e8f001900fe002801f018e0b9c8d18316807b007c080403b806a057c0ea83ea8053001406380ef214a00a2011c37b0245007e00282fb018e00d40af81570ab6095c0b282550046007c1b183270b1100d6002800901de125a015c00501de04940948001038a4414752401d83c245a200bc00501de08fc3ba800680230014077856700e62c6c1e5806a800304a40008011002e02f400e8067014e361a00ec0bd1a46016400e804f142900762c6820725364ef200bc23f0002159c09480bd1a4605f2008c00100ba004411f856704c2105c076401180ba00040948011002e098417986ed0e8a4dbc0764017802e049409480010312023200bc129000201740088009002e04cc03886170b1a557200bc1290002004413082f30dda1d1402e915901d90046002811d026a004409e836900ce027c0868d9500564d9c7784011824a072405e8ea48003000400881bb012a42a400b80bd2c8a15cc00e8009024a009c0ee82111a6900760dd90a9012a165c4b84017837608fc1308095017a59142b9859712e2077469e823f002242a40dd80952c9a165c13589710202001a008c183000a1f140da9273022205aca6791f705264434771400d825202f42b3823f000e003412e8267235e012c37581cf0cce005c0089104802f00149c6810d1da900461dd8538801b08fc094805b04d64412005c005036e043403f4005800a00340a481a5001606a4a0a85c5014210842c4400b800a002404080052c6a01040068163001605240d2803d0a6e0efc2b680c72c860f3c1e68313061e174ca89834d08da0d8c708828f0666057405e858526fa164432083ab030202b423d87430e7a199c37885ab06561634555400b8016020c0438085001a00140b18009018e4bfc29b92f709aa54ec01d818f11ba1ffa005c01d00160f44006c0050012003405880bf007d00360028149001a06940ce400d8a7e010c028800d01b60042006c0490086014401a8005001257c4032800c802300d4021804900220014004805108c2005c063800506e64bb47d5804122da01540ac80468023031c00b800506e64bb47d5805106de0dd4004804102b6071c113807500210156002836f029205d418583630182189c21c815506520732024c00502920692021c0050082002404b80a0806b010400b800502c6031c0ab92df006a010c028815d03164cac12b81a8808700140b280092b0e066c0474035800a166c0ab4017800a0024024400d889e05ba002c0050082054c00691a9030600d2006c0050082054c09e80c7034a00341f6934f01920b8c00a8016801b00140d380430a6e003409e81a5017a57e49be4043800a069c05e8dc30112018201ec01f018e5922007c0211519003600281a70ada01040a9856700fa003401a800f017a010c08b8b1300ba00f4559404395a20474554803d8b26519c456400f800a01040a981a7001e02ec014d21b0ee614fa007c0bd1d99003609e81a4800b0124007800d02220012008c05121f6118465284d502c20d84055400f801a060c41e8054801b003400780a10b32537cb398011207a01f42c9853f077e2caa008c59929be00449be40178196076c0d140118b8a485a007c00d00820124063805f02ba38a47018169001e0b8c0a0816d06260c44236956504d24b0c2e294ed069a4d2c00f802301be0d8c01d81050102030400883bf0a76201407b807b0c4e11ec198874300521b441458a128023038434792a7025a0d02007c04900820574063800f03160c442e282e5264d003e006817724ba14fa006c0410092031c006800f02ba43dc41e8075061a18f40bb400f8092001409c80410092001429b80f7018e014423095870b32494497694d5001e0b8c9ac816d002249c403b4011818e43641828875002d003e0208049000a14dc02895870b324bb40638461288e003409794ef120210241de400d809600441f5803d00a216642308043001a003cac1807782da0d8c0608333087101d6ab292ed108d011e0638cb7008e211a01ac0c700ee01d405b80b5001e003413f814323be00d418640578726015c0c08f3e812f038c062816e811f11840608333016502261c89030810311840504049892e0102000c1990002044c02e4041815e40dca6f80a0807f11a4050403585c604ba019c0350a7e00cc01f8040806b03bc8d44033829a03642a0401b8046031c01995ab279e008c1f5801a8067008c00d811107d5006e007802300360224480803321ee06dc01a80490a6e0a5c12d4035811200cc00790f7006a012629d9511003100d60408089017a023c077800f006643dc0db85371fbe01f42b38049006a045c067408f801e008c00d8901018e00cc87b81b702160c3c18985d30a6e07e49b5829b025d022604095ab022257e2040c03320a20784093407b80ba008454687d5151101060638041020d00ce019800f00820384050404181de01d2019c0330a7e034405b82510082002490b404180f6034401980b900460fbc0db80810082007c0078251016e1184044808f242e0ccc2f88363277502562eb85d901990226312814f01810206007801f017202dc09e814901121182019c0330a6e01ec7d680d1282a020421081ca810300cca0a80bd010203a404b843102fe0284077856d1ace01247e7841d220a02440e4403381a2)) (q (ReplayFast.packedGroup 6 0x5430b809c802b00c400089e500420042009c0290001003e007800a8023019c008818500a637ca008d059273a0632007c0bd006208fc0538040800b000401080048017000c5548003000202f408e9559004215b4005807d1a9e067a005c11115a21634564856d0c2e03540874003800200a4004807d001e0444001805d00b22c4c9ac85e30b26377456d4003800204440018031001201f42b3825d0046008408b800b0b1a06b407e8abb0a7e1ed42c990a503663d647848ab909ae0cb40de400faab22ac4004807d0c2e00042b6886c801700c42b38117007d000e004807d0c2e00042b6800315661634aac91088007000403e80310ace000c55488a91569000e2eb86170ada2312000c03100060024007800b134227dc09e823f018e05442b3800101364d64138400b8006002c0078567017a0da48d3823f2a023f84003927323823b5c0ef8042801f002c0048003001e08fc4d0858d0ace00041358261000e0b8c1a3806f007218640c9400f800602f4015800b0012003caed858d006614e44cb899b09b601e2007c8e1006a185c11f8e1d1eae001c1a682e3068e004c01d813f06760e4ca6785390a764684081936c8017000c07c858d0012048430b88e1047e1e143d1861f039e44e4377856704c2165c0be95ff27b200041568019022a042414785c905b6022c1a3800b068204149348181006e12a2001c00f028a004408b8003002a02f402185410082077c02e8adb234e540200ac00f0022045c02e80270422000c30b85d9028a02f4021801d0b1a522c55984d508760102001c011001e045c02e80090bb2000c013821128361c24373853b04ba0bb42e195bb0039004600781450086002400f801b00e60d3400a802500ba0044108802c804b002400f801b00e60054063802502361374a2285e50b22164c08f856307a64a0449e40258bae002400f801b00e600541a68211005a011401780252019011600d807308de007c06384dd288a17941a8914f0b22164c3b28bb70e9a51e4246402f80122eec30d83d700662fa2016c2e300ad00561a68bff01da2fac1a882111762005417183928037000c00f800f028a006c1b481bb023a0d440ef8ac0803705142a0802d017a006a016c13d018e0544001802d0a3e033a016c003003e0d441a6800f021205140a587eb005a010c1c980bd00822b02001c00f028a00244b8807d000602f4020400380fa0da409e800301a5007e004801f005e01f2021c001220900be30b801f2ab24e1c08e401f817a051403383690a82372a008cbf5175e19ec5f5400f817a003c004804900fa2aa456480111595006e020811c80231634337400f801e017429c853b077e0974746400f801e010c0a280330a7214eca67809924e61c1c24b801a801f010c00f802f001e185c0088b9317020f2a008c58d0022098495c4043803e010c05e8049156200fa021c043028a04a400f8001008a011c55a4049828a01149a280408087134409e801f001e05149ac803f0b1a10ec05e804300822aaa023d1a7115101160a2836900c6014c76b401f828a003c00f80bd0a82010456d8043a64a4722020c06706d2063200fc02f00d605140ef8001003d00be00781b30bb2185c10893bd0e6616345c284dd2019003e020802f0086003c03580f30145003e0048cc30b162c5c09e800f00ce0da403492570006372a021c009162e010c03582110125010e0048b17028a010a017c041001200bc09e8145001200d403e81510136010e343836900ce02f46e5402f835a1d8c39a802e80830024076805d09ea03ea01fc173041100ce19994ce800b00cc002403d82ce001201dc1a1000900d60da8004806303bc002402d85f20012014c14d0009008e09d800480430434002401f804228ca005c111001500769cb805c801b03fc08b80f8801700140068171092e002c110822f260e167c0d54019814a08fa005c005001a05c409281d9032e06442878519044a00b4771800b277214ea00ac18125de064a006c005026e054409e80ef024a061c0d881370a7247dc0c1801b0089002600f80090a66001401a800902be031c0ea8557249a0bd40ab4009800a00f401a815f0ada03bc0068009047e159c00385d90c360b7405e801500be4d9c90888012b52100ca538994802b0014004803d006a057c2b680ef002a097429b916d007603c200ac00501de00242b3801f006a3f7a004c005002a03bc0df80e5001206bc01a9050802f019c6c84015800a03bc0538029006a3a3c0028149018e50840778014801b00140148035001203bc092800d05fa005c747801d028d005e00280ef009a001400b801d006a057c0779211001a0bd40e8823f007a001c16e861b0bb20d3400481250052007c2b6801912ce25b4011846f0bce1c442e581d70a9a3fda00cc0c30302148a00bc005001a0bd40e880ef047e00f400382dd069a00d4018825d05da1b9437386f10e12008cb0180170182010400c4017800a00341a680ef047e00f400382dd0062097417686e50de21b9c38480232c061bb43a280170302013401f811921360d0a01fc00501de013411f803d000e0b74018825d05da1b9489c80090292031c1ff803f00da49044b384d912d500fe002800d05ea00c40e88035007e06dc19980418012118201fc0350a6e057a018c00501de007c01a8030801b001401f803502ca) (q (ReplayFast.packedGroup 3 0x1405e8d4f20a2024440080411339001600280310002008405e812900863b52002c00900620014005800f000202f40108007171e268408b8ed5007a0102003c00f001609842c68007001e1bac17685c32549001e000856d039e139a002c00f0006004c2c986290c2e150c00785d9000a00042b680210062070c1a88011000e4d64aed930a800b00042b680150b26185c00785d900620014aea800c800b000401080bd0a86003c00c825d04c203e40338005002e37cc7ef921b298d0066000856d0aa2003a00ac00b071200642c98617001e176400a801b2baa2d3a00dc01326b10066aab805c802b164c3148543001e) (ReplayFast.packedGroup 0 0x188001022200842b6800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33674 : (runProg 6 (evenMask 217) (s33674,get4 s33674 0) p33674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h44 h46 h56 h64 h84 h86 h90 h91 h100 h106 h107 h114 h117 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33674 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4058 u90 90),(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨Z761,(R Z4875 u107 107),Z761,Z761⟩,⟨Z1893,(R Z5390 u90 90),Z1893,Z1893⟩,⟨Z3105,Z6902,Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4267 u90 90) u100 100),(R (R Z7761 u28 28) u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,Z5010,Z973,Z973⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5623 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3384,(R Z7029 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),Z4535,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),(R (R Z5133 u84 84) u100 100),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z5816 u107 107),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3610,(R Z7164 u40 40),Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R Z4759 u84 84) u107 107),Z599,Z599⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5261 u86 86),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6732,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3831,(R (R Z7349 u24 24) u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4095,(R (R Z7633 u24 24) u28 28),(R u65 Z32 65)⟩,⟨Z788,(R Z4914 u84 84),Z788,Z788⟩,⟨Z1951,(R (R Z5522 u100 100) u106 106),Z1951,Z1951⟩,⟨(R u126 Z3202 126),Z6939,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4310 u90 90),(R Z7825 u40 40),(R Z297 u86 86)⟩,⟨Z1095,Z5040,Z1095,Z1095⟩,⟨Z2295,(R (R Z5670 u100 100) u106 106),Z2295,Z2295⟩,⟨Z3439,Z7065,Z3439,Z3439⟩⟩,⟨⟨Z467,(R Z4602 u107 107),Z467,Z467⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5164 u84 84) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2499,Z6099,Z2499,Z2499⟩,⟨Z3645,(R Z7197 u40 40),Z3645,Z3645⟩⟩,⟨⟨Z651,(R Z4783 u86 86),Z651,Z651⟩,⟨Z1657,(R Z5291 u86 86),Z1657,Z1657⟩,⟨(R u117 Z2865 117),(R Z6760 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3868,Z7416,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4163 u84 84),(R (R Z7707 u24 24) u40 40),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R Z4939 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z5550 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3257,(R Z6971 u24 24),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z327 71),Z4414,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2342 u125 125),(R Z5715 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,(R Z7102 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u91 Z525 91),Z4655,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1498 u125 125),(R (R Z5200 u86 86) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6411 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3710,(R Z7251 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z687,(R Z4817 u107 107),Z687,Z687⟩,⟨Z1713,(R (R Z5343 u90 90) u107 107),Z1713,Z1713⟩,⟨(R u57 Z2943 57),(R Z6813 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3974,Z7454,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4216 u86 86) u106 106),(R Z7741 u28 28),Z156⟩,⟨Z875,Z4978,Z875,Z875⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5590 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3323,(R Z6995 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z367 71),Z4466,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R Z5108 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2425,(R Z5761 u106 106),Z2425,Z2425⟩,⟨Z3533,(R (R Z7132 u28 28) u40 40),Z3533,Z3533⟩⟩,⟨⟨Z583,Z4738,Z583,Z583⟩,⟨Z1583,(R (R Z5238 u86 86) u107 107),Z1583,Z1583⟩,⟨Z2659,(R Z6639 u44 44),Z2659,Z2659⟩,⟨Z3758,(R Z7297 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z716 7),(R Z4847 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R Z5365 u90 90),Z1782,Z1782⟩,⟨(R u57 Z3021 57),(R Z6865 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4007,(R Z7520 u24 24),Z4007,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R Z7595 u28 28),(R u65 Z19 65)⟩,⟨Z771,Z4882,Z771,Z771⟩,⟨(R u117 Z1903 117),(R Z5398 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3115,(R Z6912 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4275 u90 90) u106 106),(R Z7768 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5016 u106 106),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2207,Z5630,Z2207,Z2207⟩,⟨Z3412,(R Z7043 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z440,(R (R Z4555 u106 106) u107 107),Z440,Z440⟩,⟨(R u91 Z1379 91),(R Z5146 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2484,Z5831,Z2484,Z2484⟩,⟨Z3615,(R Z7169 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z625,(R Z4766 u84 84),Z625,Z625⟩,⟨Z1640,(R (R Z5270 u86 86) u106 106),Z1640,Z1640⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6738 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3837,(R Z7356 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4123 u84 84) u86 86),(R Z7646 u28 28),(R u1 Z37 1)⟩,⟨Z796,(R (R Z4921 u86 86) u90 90),Z796,Z796⟩,⟨Z1957,(R Z5527 u100 100),Z1957,Z1957⟩,⟨Z3211,(R Z6948 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z308 7),(R Z4374 u100 100),Z7830,(R u7 Z308 7)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z5678 u100 100) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3446,Z7074,Z3446,Z3446⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4615 u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5171 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2503,(R Z6213 u40 40),Z2503,Z2503⟩,⟨Z3656,(R Z7210 u40 40),Z3656,Z3656⟩⟩,⟨⟨Z657,(R Z4788 u90 90),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5312 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2876 u120 120),Z6773,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3876,(R (R Z7434 u24 24) u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4183 u84 84),(R (R Z7714 u24 24) u44 44),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R Z4945 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),(R Z5557 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3261 u125 125),(R Z6978 u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4422 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2347 u125 125),(R Z5723 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,(R Z7113 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z548,Z4672,Z548,Z548⟩,⟨(R u126 Z1542 126),(R (R Z5207 u86 86) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2620,(R Z6511 u24 24),Z2620,Z2620⟩,⟨Z3716,(R Z7255 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z693,Z4824,Z693,Z693⟩,⟨Z1734,(R Z5350 u90 90),Z1734,Z1734⟩,⟨(R u57 Z2947 57),(R (R Z6835 u24 24) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3979 u84 84),(R Z7469 u40 40),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R Z4224 u86 86),(R Z7745 u28 28),Z162⟩,⟨Z917,Z4983,Z917,Z917⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5597 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3337,(R Z6999 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z386,(R Z4483 u100 100),Z386,Z386⟩,⟨(R u121 Z1279 121),(R (R Z5115 u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2435,(R Z5772 u106 106),Z2435,Z2435⟩,⟨Z3566,(R Z7136 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z587,Z4743,Z587,Z587⟩,⟨Z1588,(R Z5246 u86 86),Z1588,Z1588⟩,⟨(R Z2663 u113 113),(R Z6677 u40 40),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3762,(R Z7303 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z723 7),Z4857,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5372 u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z3045 121),(R (R Z6874 u40 40) u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4012 u106 106),(R Z7558 u40 40),(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4082 u106 106),Z7615,(R u65 Z23 65)⟩,⟨Z777,Z4903,Z777,Z777⟩,⟨Z1919,(R Z5411 u90 90),Z1919,Z1919⟩,⟨(R Z3119 u122 122),Z6924,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z268,(R Z4283 u90 90),(R Z7803 u40 40),Z268⟩,⟨Z1024,(R Z5022 u107 107),Z1024,Z1024⟩,⟨(R Z2213 u44 44),Z5645,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3424,Z7050,Z3424,Z3424⟩⟩,⟨⟨Z452,(R Z4582 u106 106),Z452,Z452⟩,⟨(R u91 Z1390 91),(R (R Z5150 u84 84) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2488,Z5852,Z2488,Z2488⟩,⟨Z3619,Z7181,Z3619,Z3619⟩⟩,⟨⟨Z632,(R Z4771 u86 86),Z632,Z632⟩,⟨Z1646,(R (R Z5277 u86 86) u107 107),Z1646,Z1646⟩,⟨Z2825,(R Z6744 u44 44),Z2825,Z2825⟩,⟨Z3858,(R Z7372 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4139 u84 84),(R (R Z7690 u24 24) u28 28),(R u1 Z41 1)⟩,⟨Z800,(R Z4926 u86 86),Z800,Z800⟩,⟨Z1968,Z5535,Z1968,Z1968⟩,⟨(R Z3234 u64 64),(R Z6961 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4382 u106 106),(R (R Z7843 u40 40) u44 44),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5062 u84 84) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2323,(R Z5685 u100 100),Z2323,Z2323⟩,⟨Z3452,Z7079,Z3452,Z3452⟩⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨Z1476,(R Z5185 u84 84),Z1476,Z1476⟩,⟨(R u57 Z2521 57),(R Z6273 u40 40),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,(R (R Z7238 u24 24) u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4792 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5331 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R Z6783 u28 28),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64)⟩,⟨Z3880,(R (R Z7440 u24 24) u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4192 u86 86) u90 90),(R (R (R Z7723 u24 24) u40 40) u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),(R Z4967 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z5565,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3294 126),(R Z6984 u24 24),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4432 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5083 u84 84) u90 90),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u126 Z2388 126),Z5730,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3512,(R Z7122 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4706,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1557,(R (R Z5226 u86 86) u107 107),Z1557,Z1557⟩,⟨Z2634,(R Z6525 u24 24),Z2634,Z2634⟩,⟨Z3733,Z7275,Z3733,Z3733⟩⟩,⟨⟨Z701,Z4830,Z701,Z701⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2963 121),(R Z6842 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z3988 u90 90),(R Z7481 u40 40),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4247 u86 86),(R (R Z7750 u28 28) u44 44),(R Z189 u100 100)⟩,⟨(R Z938 u27 27),(R (R Z4993 u100 100) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2089 57),(R (R Z5608 u106 106) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7006,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R Z4506 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R Z5120 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2450 u107 107),(R Z5789 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3589,Z7150,Z3589,Z3589⟩⟩,⟨⟨Z591,Z4750,Z591,Z591⟩,⟨Z1595,(R (R Z5250 u86 86) u100 100),Z1595,Z1595⟩,⟨(R u56 Z2672 56),Z6715,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3787,Z7326,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z740 71),(R Z4861 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R (R Z5377 u90 90) u106 106),Z1821,Z1821⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6879 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,⟨Z4042,(R (R Z7578 u24 24) u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4087 u107 107),(R Z7626 u40 40),(R u65 Z27 65)⟩,⟨Z782,(R (R Z4909 u84 84) u100 100),Z782,Z782⟩,⟨Z1934,(R Z5512 u107 107),Z1934,Z1934⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6928 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z291,(R Z4295 u90 90),(R Z7812 u44 44),Z291⟩,⟨(R u117 Z1064 117),Z5031,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5662 u100 100),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3430,Z7061,Z3430,Z3430⟩⟩,⟨⟨Z459,(R Z4590 u107 107),Z459,Z459⟩,⟨(R u91 Z1426 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2493,(R Z6057 u24 24),Z2493,Z2493⟩,⟨Z3633,(R Z7191 u24 24),Z3633,Z3633⟩⟩,⟨⟨Z646,(R Z4776 u86 86),Z646,Z646⟩,⟨Z1652,(R (R Z5284 u86 86) u107 107),Z1652,Z1652⟩,⟨(R u56 Z2834 56),(R Z6753 u24 24),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3862,Z7404,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4151 u84 84) u106 106),(R (R Z7694 u24 24) u28 28),(R u65 Z62 65)⟩,⟨Z807,(R Z4930 u86 86),Z807,Z807⟩,⟨(R Z1975 u118 118),(R Z5543 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3246,(R Z6966 u40 40),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z322 71),(R Z4387 u107 107),(R Z7848 u40 40),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5066 u84 84) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2332,(R Z5700 u100 100),Z2332,Z2332⟩,⟨Z3458,(R Z7091 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z515,Z4644,Z515,Z515⟩,⟨Z1490,(R (R (R Z5196 u86 86) u90 90) u100 100),Z1490,Z1490⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6333 u44 44),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3677,(R Z7245 u24 24),Z3677,Z3677⟩⟩,⟨⟨Z680,Z4813,Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z5338 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2938 57),(R Z6795 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3885,(R (R Z7448 u28 28) u40 40),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4206 u86 86) u100 100),(R (R Z7729 u24 24) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),Z4971,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),Z5579,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3315 u120 120),(R (R Z6988 u24 24) u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5103 u84 84) u100 100),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2402,Z5752,Z2402,Z2402⟩,⟨Z3527,(R Z7128 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z576,(R Z4733 u84 84),Z576,Z576⟩,⟨Z1569,(R Z5233 u86 86),Z1569,Z1569⟩,⟨Z2646,(R (R Z6555 u28 28) u44 44),Z2646,Z2646⟩,⟨Z3739,(R Z7285 u40 40),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4839 u100 100) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R (R Z5361 u90 90) u100 100),Z1770,Z1770⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3998,(R (R Z7512 u24 24) u28 28),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z194,(R Z4259 u90 90),(R (R Z7754 u28 28) u40 40),Z194⟩,⟨(R u91 Z954 91),(R Z5000 u100 100),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5615 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3375,Z7021,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R Z4515 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2454,(R Z5797 u107 107),Z2454,Z2454⟩,⟨Z3595,Z7156,Z3595,Z3595⟩⟩,⟨⟨Z595,(R Z4755 u84 84),Z595,Z595⟩,⟨Z1606,(R (R Z5257 u86 86) u100 100),Z1606,Z1606⟩,⟨(R u56 Z2684 56),(R Z6720 u24 24),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3827,Z7337,Z3827,Z3827⟩⟩,⟨⟨(R u71 Z748 71),(R Z4868 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5383 u90 90) u107 107),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6894,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4047,(R Z7586 u24 24),Z4047,Z4047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),(R (R Z7592 u28 28) u40 40),(R u1 Z13 1)⟩,⟨Z762,Z4876,Z762,Z762⟩,⟨(R Z1894 u53 53),(R Z5392 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3106,(R Z6906 u24 24),Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4268 u90 90) u100 100),(R (R Z7763 u28 28) u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨Z974,(R (R Z5012 u106 106) u107 107),Z974,Z974⟩,⟨Z2200,(R Z5624 u107 107),Z2200,Z2200⟩,⟨Z3385,(R Z7030 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),Z4547,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1376 91),(R (R Z5136 u84 84) u100 100),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z5821,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3611,(R Z7165 u40 40),Z3611,Z3611⟩⟩,⟨⟨Z609,(R Z4760 u84 84),Z609,Z609⟩,⟨Z1633,(R Z5266 u86 86),Z1633,Z1633⟩,⟨(R u117 Z2761 117),Z6733,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3832,(R Z7351 u24 24),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4103,(R Z7637 u24 24),(R u65 Z33 65)⟩,⟨Z790,(R Z4916 u84 84),Z790,Z790⟩,⟨Z1952,(R (R Z5523 u100 100) u107 107),Z1952,Z1952⟩,⟨(R u126 Z3203 126),(R Z6941 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4311 u90 90),(R Z7826 u40 40),(R Z298 u86 86)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5041,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2306,(R (R Z5671 u100 100) u106 106),Z2306,Z2306⟩,⟨Z3441,Z7069,Z3441,Z3441⟩⟩,⟨⟨Z477,(R Z4603 u107 107),Z477,Z477⟩,⟨Z1447,(R Z5165 u84 84),Z1447,Z1447⟩,⟨Z2500,(R Z6127 u24 24),Z2500,Z2500⟩,⟨Z3651,(R Z7198 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z652,(R Z4785 u90 90),Z652,Z652⟩,⟨Z1658,(R Z5296 u86 86),Z1658,Z1658⟩,⟨(R u117 Z2866 117),Z6762,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3873,(R Z7418 u40 40),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4164 u84 84),(R (R Z7708 u24 24) u44 44),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),(R (R Z4940 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z5551 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3258 u125 125),(R Z6972 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4415,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2344 u125 125),(R Z5716 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R Z7103 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R Z541 u107 107),Z4667,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1499 u125 125),(R (R Z5201 u86 86) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,(R (R Z6493 u24 24) u28 28),Z2613,Z2613⟩,⟨Z3712,(R (R Z7252 u28 28) u40 40),Z3712,Z3712⟩⟩,⟨⟨Z689,Z4818,Z689,Z689⟩,⟨Z1714,(R Z5344 u90 90),Z1714,Z1714⟩,⟨(R u57 Z2944 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3975,Z7455,Z3975,Z3975⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4218 u86 86) u107 107),(R Z7742 u28 28),Z159⟩,⟨Z878,(R Z4979 u100 100),Z878,Z878⟩,⟨(R Z2078 u100 100),(R Z5591 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3325,(R (R Z6996 u28 28) u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z368 71),Z4467,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5110 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2429,(R Z5763 u106 106),Z2429,Z2429⟩,⟨Z3534,(R (R Z7133 u28 28) u44 44),Z3534,Z3534⟩⟩,⟨⟨Z584,(R Z4739 u100 100),Z584,Z584⟩,⟨(R u91 Z1584 91),(R Z5239 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2660 u113 113),(R Z6653 u40 40),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3759,Z7299,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z719 7),(R Z4848 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5366 u90 90),Z1787,Z1787⟩,⟨(R u57 Z3029 57),Z6866,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4009 u106 106),(R Z7524 u28 28),(R Z4009 u106 106),(R Z4009 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4071,(R Z7596 u28 28),(R u65 Z20 65)⟩,⟨Z772,Z4887,Z772,Z772⟩,⟨(R u117 Z1905 117),(R Z5401 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3116,Z6920,Z3116,Z3116⟩⟩,⟨⟨Z247,(R (R Z4276 u90 90) u106 106),Z7773,Z247⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5019 u106 106),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2209,Z5631,Z2209,Z2209⟩,⟨Z3413,Z7046,Z3413,Z3413⟩⟩,⟨⟨Z443,(R Z4559 u106 106),Z443,Z443⟩,⟨(R u91 Z1386 91),(R Z5147 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2485,Z5837,Z2485,Z2485⟩,⟨Z3616,Z7170,Z3616,Z3616⟩⟩,⟨⟨Z628,(R Z4767 u84 84),Z628,Z628⟩,⟨Z1642,(R (R Z5272 u86 86) u106 106),Z1642,Z1642⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6741,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3840,(R (R Z7357 u28 28) u40 40),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4124 u84 84) u86 86),(R (R Z7647 u28 28) u40 40),(R u1 Z38 1)⟩,⟨Z797,(R Z4923 u86 86),Z797,Z797⟩,⟨Z1961,(R Z5530 u100 100),Z1961,Z1961⟩,⟨Z3231,(R Z6954 u40 40),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z309 7),(R Z4375 u100 100),Z7831,(R u7 Z309 7)⟩,⟨(R Z1101 u30 30),(R (R Z5059 u84 84) u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z5679 u100 100) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3447,Z7075,Z3447,Z3447⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4618 u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R Z5173 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2504,Z6247,Z2504,Z2504⟩,⟨Z3661,(R Z7217 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z663,(R (R Z4789 u90 90) u106 106),Z663,Z663⟩,⟨(R u1 Z1669 1),(R (R Z5328 u90 90) u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6774 u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3877,(R Z7436 u24 24),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4186 u84 84),(R Z7715 u24 24),(R u65 Z71 65)⟩,⟨(R u1 Z825 1),(R Z4947 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2010 71),Z5559,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3263 u125 125),Z6979,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4427,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2377 126),(R Z5724 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z7115,Z3503,Z3503⟩⟩,⟨⟨Z551,Z4702,Z551,Z551⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5223 u86 86) u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2623,(R (R Z6515 u24 24) u40 40),Z2623,Z2623⟩,⟨Z3718,Z7258,Z3718,Z3718⟩⟩,⟨⟨Z695,Z4825,Z695,Z695⟩,⟨(R Z1735 u50 50),(R Z5351 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2948 57),(R Z6837 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3982 u86 86),Z7471,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨Z163,(R Z4227 u86 86),(R Z7746 u28 28),Z163⟩,⟨Z918,Z4989,Z918,Z918⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5599 u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3341,Z7002,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R Z4484 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5117 u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2437,(R Z5773 u106 106),Z2437,Z2437⟩,⟨Z3568,(R Z7147 u40 40),Z3568,Z3568⟩⟩,⟨⟨Z588,Z4744,Z588,Z588⟩,⟨(R u91 Z1590 91),(R (R Z5247 u86 86) u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2665 u113 113),(R Z6683 u40 40),(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3763,Z7314,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z733 71),Z4858,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z3046 121),(R Z6875 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4014 u107 107),(R Z7559 u40 40),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4083 u106 106),(R (R Z7623 u40 40) u44 44),(R u65 Z24 65)⟩,⟨Z778,(R (R Z4904 u84 84) u86 86),Z778,Z778⟩,⟨Z1924,(R Z5417 u90 90),Z1924,Z1924⟩,⟨(R Z3120 u122 122),Z6925,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z269,(R Z4284 u90 90),(R (R Z7808 u40 40) u44 44),Z269⟩,⟨Z1044,(R Z5027 u107 107),Z1044,Z1044⟩,⟨Z2287,Z5652,Z2287,Z2287⟩,⟨Z3425,Z7051,Z3425,Z3425⟩⟩,⟨⟨Z453,(R Z4583 u106 106),Z453,Z453⟩,⟨(R u91 Z1391 91),(R (R Z5152 u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2489,Z5868,Z2489,Z2489⟩,⟨Z3620,Z7182,Z3620,Z3620⟩⟩,⟨⟨Z635,(R (R Z4772 u86 86) u100 100),Z635,Z635⟩,⟨Z1649,(R (R Z5278 u86 86) u107 107),Z1649,Z1649⟩,⟨(R u56 Z2830 56),Z6745,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3859,Z7385,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4142 u84 84) u100 100),(R (R Z7691 u24 24) u28 28),(R u1 Z42 1)⟩,⟨Z803,(R (R Z4927 u86 86) u106 106),Z803,Z803⟩,⟨(R Z1971 u118 118),Z5540,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3235 u64 64),Z6963,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4383 u106 106),(R (R Z7844 u40 40) u44 44),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5063 u84 84) u86 86) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2325,(R Z5686 u100 100),Z2325,Z2325⟩,⟨Z3454,Z7080,Z3454,Z3454⟩⟩,⟨⟨Z497,Z4630,Z497,Z497⟩,⟨Z1478,(R Z5186 u84 84),Z1478,Z1478⟩,⟨(R u57 Z2522 57),(R Z6305 u24 24),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3672,(R Z7240 u24 24),Z3672,Z3672⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4794 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5332 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),Z6786,(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64)⟩,⟨Z3881,(R Z7442 u24 24),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u86 86),(R (R Z7725 u24 24) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),Z4968,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z5567,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),(R Z6985 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4434 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5086 u84 84) u90 90),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u126 Z2390 126),Z5736,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3515,(R (R Z7123 u24 24) u40 40),Z3515,Z3515⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4707,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1562,(R Z5227 u86 86),Z1562,Z1562⟩,⟨Z2635,(R Z6543 u28 28),Z2635,Z2635⟩,⟨Z3735,(R Z7278 u40 40),Z3735,Z3735⟩⟩,⟨⟨Z702,Z4833,Z702,Z702⟩,⟨Z1765,(R (R Z5355 u90 90) u100 100),Z1765,Z1765⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z6843 u28 28) u40 40),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨Z3993,(R Z7483 u44 44),Z3993,Z3993⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4248 u86 86),(R Z7751 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z940,(R Z4994 u100 100),Z940,Z940⟩,⟨(R u57 Z2095 57),(R Z5609 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z402 1),(R Z4510 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5125 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2451,(R Z5791 u107 107),Z2451,Z2451⟩,⟨Z3591,(R Z7153 u40 40),Z3591,Z3591⟩⟩,⟨⟨Z592,(R (R Z4751 u84 84) u86 86),Z592,Z592⟩,⟨(R u91 Z1597 91),(R (R Z5251 u86 86) u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2673 56),Z6716,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3789,(R Z7332 u24 24),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z742 71),(R Z4863 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R (R Z5380 u90 90) u106 106),Z1822,Z1822⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6880 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨Z4043,(R Z7581 u24 24),Z4043,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4088 u107 107),(R Z7627 u44 44),(R u65 Z29 65)⟩,⟨Z783,(R (R Z4911 u84 84) u106 106),Z783,Z783⟩,⟨(R (R Z1945 u40 40) u46 46),Z5513,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6935 u24 24),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4306 u90 90),(R Z7813 u44 44),(R Z294 u86 86)⟩,⟨(R u117 Z1067 117),Z5034,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z5664 u100 100) u106 106),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3433,Z7062,Z3433,Z3433⟩⟩,⟨⟨Z460,(R Z4591 u107 107),Z460,Z460⟩,⟨(R u91 Z1427 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2495,(R Z6059 u24 24),Z2495,Z2495⟩,⟨Z3635,(R Z7192 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z647,(R Z4777 u86 86),Z647,Z647⟩,⟨Z1653,(R Z5285 u86 86),Z1653,Z1653⟩,⟨(R u117 Z2862 117),(R Z6754 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3863,(R Z7406 u40 40),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u84 84) u107 107),(R (R Z7695 u24 24) u28 28),(R u65 Z63 65)⟩,⟨Z808,(R Z4932 u86 86),Z808,Z808⟩,⟨(R Z1976 u118 118),(R Z5544 u106 106),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3247,Z6968,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z324 71),Z4391,Z7852,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5068 u84 84) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2334,(R Z5701 u100 100),Z2334,Z2334⟩,⟨Z3469,Z7092,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u27 27),Z4645,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1495 u125 125),(R (R Z5197 u86 86) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6357 u24 24),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3679,(R Z7246 u24 24),Z3679,Z3679⟩⟩,⟨⟨Z683,(R Z4814 u100 100),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5339 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2939 57),Z6804,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3886,(R (R Z7449 u28 28) u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4208 u86 86) u100 100),(R Z7735 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z859 u113 113),Z4972,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u71 Z2023 71),Z5586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z6989 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z364 71),Z4451,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5105 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2404,(R (R Z5753 u106 106) u107 107),Z2404,Z2404⟩,⟨Z3528,(R Z7129 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z579,(R Z4734 u86 86),Z579,Z579⟩,⟨(R Z1574 u27 27),(R (R Z5235 u86 86) u100 100),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2647,(R Z6611 u40 40),Z2647,Z2647⟩,⟨Z3741,(R Z7287 u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z710 7),(R Z4841 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R Z5362 u90 90) u100 100),Z1773,Z1773⟩,⟨Z3018,(R Z6858 u40 40),Z3018,Z3018⟩,⟨(R Z4002 u100 100),(R Z7515 u24 24),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4260 u90 90),(R Z7757 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z958 91),(R Z5001 u100 100),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5616 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3376,(R Z7023 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R Z4519 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5800 u107 107),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3596,(R Z7158 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z596,(R (R Z4756 u84 84) u100 100),Z596,Z596⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5258 u86 86) u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2685 56),(R Z6721 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3828,(R Z7338 u40 40),Z3828,Z3828⟩⟩,⟨⟨(R u71 Z749 71),(R Z4869 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5385 u90 90) u107 107),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6896 u40 40),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R Z4051 u84 84),(R Z7588 u28 28),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u90 90),(R (R Z7593 u28 28) u44 44),(R u1 Z16 1)⟩,⟨Z768,Z4878,Z768,Z768⟩,⟨(R Z1897 u53 53),(R Z5395 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3107,(R Z6907 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4271 u90 90),(R (R Z7764 u28 28) u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R Z5013 u106 106),Z980,Z980⟩,⟨Z2204,Z5625,Z2204,Z2204⟩,⟨Z3386,Z7036,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),Z4549,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),(R (R Z5137 u84 84) u100 100),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2481,Z5822,Z2481,Z2481⟩,⟨Z3613,(R Z7167 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z620,(R Z4761 u84 84),Z620,Z620⟩,⟨Z1637,(R (R (R Z5268 u86 86) u106 106) u107 107),Z1637,Z1637⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6735,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3833,(R Z7354 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R (R Z7639 u24 24) u44 44),(R u65 Z34 65)⟩,⟨Z791,(R Z4919 u84 84),Z791,Z791⟩,⟨Z1954,(R Z5524 u100 100),Z1954,Z1954⟩,⟨(R u126 Z3209 126),(R Z6942 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4370,(R Z7827 u44 44),(R u7 Z302 7)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5049,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2310,(R (R Z5672 u100 100) u107 107),Z2310,Z2310⟩,⟨Z3443,(R Z7071 u24 24),Z3443,Z3443⟩⟩,⟨⟨(R Z487 u90 90),(R Z4604 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1461,(R Z5167 u84 84),Z1461,Z1461⟩,⟨Z2501,(R Z6155 u44 44),Z2501,Z2501⟩,⟨Z3653,Z7200,Z3653,Z3653⟩⟩,⟨⟨Z653,(R Z4786 u90 90),Z653,Z653⟩,⟨Z1659,(R Z5297 u86 86),Z1659,Z1659⟩,⟨Z2868,Z6764,Z2868,Z2868⟩,⟨Z3874,Z7420,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4171 u84 84),(R Z7709 u24 24),(R u65 Z68 65)⟩,⟨(R u1 Z819 1),(R (R Z4942 u90 90) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1995 7),(R Z5552 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3259 u125 125),Z6975,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4418,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2345 u125 125),(R Z5717 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3498,Z7104,Z3498,Z3498⟩⟩,⟨⟨Z546,Z4670,Z546,Z546⟩,⟨(R u126 Z1530 126),(R (R Z5203 u86 86) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2616,(R (R Z6495 u24 24) u28 28),Z2616,Z2616⟩,⟨Z3713,(R (R Z7253 u28 28) u44 44),Z3713,Z3713⟩⟩,⟨⟨Z690,Z4819,Z690,Z690⟩,⟨Z1723,(R Z5345 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2945 57),(R Z6832 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3976,Z7461,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4219 u86 86) u107 107),(R (R Z7743 u28 28) u40 40),Z160⟩,⟨(R Z887 u50 50),(R Z4981 u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5593 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3333,(R (R Z6997 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4474 u100 100) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5113 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2430,(R Z5766 u106 106),Z2430,Z2430⟩,⟨Z3563,(R Z7134 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z585,(R Z4741 u106 106),Z585,Z585⟩,⟨(R u91 Z1585 91),(R Z5240 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2661 u113 113),(R Z6655 u40 40),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3760,Z7300,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z720 7),(R Z4849 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5368 u90 90),Z1788,Z1788⟩,⟨(R u57 Z3030 57),Z6867,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4010 u106 106),(R (R Z7526 u28 28) u40 40),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u100 100),Z7602,(R u65 Z21 65)⟩,⟨Z773,Z4888,Z773,Z773⟩,⟨(R u117 Z1911 117),(R Z5402 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3117,(R Z6921 u24 24),Z3117,Z3117⟩⟩,⟨⟨Z262,(R (R Z4278 u90 90) u107 107),(R Z7798 u40 40),Z262⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5020 u106 106),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z2210 u44 44),Z5636,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3415,(R Z7048 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z446,(R Z4570 u106 106),Z446,Z446⟩,⟨(R u91 Z1388 91),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2486,Z5845,Z2486,Z2486⟩,⟨Z3617,Z7176,Z3617,Z3617⟩⟩,⟨⟨Z629,(R (R Z4768 u86 86) u90 90),Z629,Z629⟩,⟨Z1643,(R (R Z5275 u86 86) u106 106),Z1643,Z1643⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6742,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3841,(R Z7359 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4127 u84 84) u90 90),(R Z7649 u28 28),(R u1 Z39 1)⟩,⟨Z798,(R Z4924 u86 86),Z798,Z798⟩,⟨Z1963,(R Z5531 u100 100),Z1963,Z1963⟩,⟨(R Z3232 u64 64),Z6957,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4376 u100 100),(R Z7834 u40 40),(R u7 Z314 7)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5060 u84 84) u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2320 u46 46),(R Z5680 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3449,(R Z7077 u40 40),Z3449,Z3449⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4619 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R Z5176 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2505,Z6269,Z2505,Z2505⟩,⟨Z3663,(R Z7222 u40 40),Z3663,Z3663⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4790 u90 90) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1672 1),(R Z5329 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z6780,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩,⟨Z3878,(R Z7437 u24 24),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,(R Z4187 u84 84),(R Z7716 u24 24),Z88⟩,⟨(R u1 Z827 1),(R Z4950 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2012 71),Z5561,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3291 126),Z6980,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4430 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2382 126),Z5725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,(R (R Z7118 u24 24) u28 28),Z3509,Z3509⟩⟩,⟨⟨Z557,Z4703,Z557,Z557⟩,⟨Z1553,(R Z5224 u86 86),Z1553,Z1553⟩,⟨Z2629,(R (R Z6517 u24 24) u44 44),Z2629,Z2629⟩,⟨Z3719,(R Z7267 u40 40),Z3719,Z3719⟩⟩,⟨⟨Z699,(R Z4826 u100 100),Z699,Z699⟩,⟨(R u114 Z1744 114),(R (R Z5352 u90 90) u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 Z2956 121),(R Z6840 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3983 u86 86),(R Z7474 u40 40),(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨Z164,(R Z4235 u86 86),(R Z7748 u28 28),Z164⟩,⟨Z921,(R Z4991 u100 100),Z921,Z921⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R Z4486 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5118 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2448 u107 107),(R Z5781 u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3569,(R Z7148 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z589,Z4746,Z589,Z589⟩,⟨(R u91 Z1591 91),(R (R (R Z5248 u86 86) u100 100) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2666,(R Z6689 u44 44),Z2666,Z2666⟩,⟨Z3764,Z7320,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4859 u106 106) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5374 u90 90) u106 106),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6876 u40 40),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨Z4019,(R Z7561 u44 44),Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4084 u106 106),(R Z7624 u40 40),(R u65 Z25 65)⟩,⟨Z779,(R (R Z4905 u84 84) u90 90),Z779,Z779⟩,⟨Z1930,(R Z5509 u100 100),Z1930,Z1930⟩,⟨(R Z3121 u122 122),Z6926,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z286,(R Z4288 u90 90),(R Z7809 u40 40),Z286⟩,⟨(R Z1049 u53 53),(R Z5028 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5654 u100 100) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3427,(R Z7058 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z454,(R Z4586 u106 106),Z454,Z454⟩,⟨(R u91 Z1392 91),(R (R Z5155 u84 84) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2490,Z6049,Z2490,Z2490⟩,⟨Z3621,(R Z7183 u40 40),Z3621,Z3621⟩⟩,⟨⟨Z641,(R Z4773 u86 86),Z641,Z641⟩,⟨Z1650,(R (R Z5280 u86 86) u107 107),Z1650,Z1650⟩,⟨(R u56 Z2832 56),Z6746,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3860,(R Z7390 u40 40),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4147 u84 84),(R (R (R Z7692 u24 24) u28 28) u40 40),(R u1 Z43 1)⟩,⟨Z805,(R (R Z4928 u86 86) u107 107),Z805,Z805⟩,⟨(R Z1973 u118 118),Z5541,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3242,Z6964,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z320 71),(R Z4384 u106 106),(R (R Z7845 u40 40) u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5064 u84 84) u86 86) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2326,(R Z5688 u100 100),Z2326,Z2326⟩,⟨Z3455,(R Z7084 u24 24),Z3455,Z3455⟩⟩,⟨⟨Z500,Z4631,Z500,Z500⟩,⟨Z1481,(R Z5192 u84 84),Z1481,Z1481⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6307 u24 24),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3674,(R (R Z7243 u24 24) u40 40),Z3674,Z3674⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4797 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5333 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2936 57),(R Z6789 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3882,(R Z7445 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4203 u86 86),(R (R Z7727 u24 24) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),(R Z4969 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),Z5570,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),(R Z6986 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4435 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5087 u84 84) u90 90),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u126 Z2394 126),Z5737,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R (R Z7124 u24 24) u44 44),Z3517,Z3517⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4730,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1563,(R Z5228 u86 86),Z1563,Z1563⟩,⟨Z2638,(R (R Z6549 u28 28) u40 40),Z2638,Z2638⟩,⟨Z3737,(R (R Z7283 u40 40) u44 44),Z3737,Z3737⟩⟩,⟨⟨Z703,Z4836,Z703,Z703⟩,⟨Z1767,(R (R Z5356 u90 90) u100 100),Z1767,Z1767⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6844 u28 28) u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3994,(R Z7490 u24 24),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4250 u86 86),(R Z7752 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z941 u27 27),(R Z4995 u100 100),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2126 121),(R Z5610 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7017 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R Z4511 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),(R Z5126 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2452 u107 107),(R Z5794 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3593,(R Z7154 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z593,(R (R Z4752 u84 84) u90 90),Z593,Z593⟩,⟨(R u91 Z1598 91),(R (R Z5253 u86 86) u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2676,Z6717,Z2676,Z2676⟩,⟨Z3823,(R Z7333 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R Z4866 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,(R (R Z5381 u90 90) u106 106),Z1828,Z1828⟩,⟨Z3071,(R Z6890 u24 24),Z3071,Z3071⟩,⟨Z4044,(R (R Z7583 u24 24) u40 40),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4091,Z7630,(R u65 Z30 65)⟩,⟨Z785,(R (R Z4912 u84 84) u107 107),Z785,Z785⟩,⟨(R (R Z1948 u40 40) u46 46),Z5519,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u62 Z3181 62),(R Z6936 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z295,(R Z4307 u90 90),(R (R Z7823 u40 40) u44 44),Z295⟩,⟨(R Z1070 u86 86),Z5035,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z5665 u100 100) u106 106),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3434,(R Z7063 u40 40),Z3434,Z3434⟩⟩,⟨⟨Z461,(R Z4594 u107 107),Z461,Z461⟩,⟨(R u91 Z1430 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2497,(R Z6083 u40 40),Z2497,Z2497⟩,⟨Z3642,Z7194,Z3642,Z3642⟩⟩,⟨⟨Z649,(R Z4779 u86 86),Z649,Z649⟩,⟨Z1654,(R Z5287 u86 86),Z1654,Z1654⟩,⟨(R u117 Z2863 117),Z6757,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3864,(R Z7412 u24 24),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4158 u84 84),(R (R Z7696 u24 24) u28 28),(R u65 Z64 65)⟩,⟨Z809,(R Z4935 u86 86),Z809,Z809⟩,⟨Z1977,(R Z5546 u106 106),Z1977,Z1977⟩,⟨Z3254,Z6969,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z325 71),Z4394,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5071 u84 84) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R Z5707 u100 100),Z2336,Z2336⟩,⟨Z3470,(R Z7096 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R Z519 u27 27),Z4646,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1496 u125 125),(R (R (R Z5198 u86 86) u90 90) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6359 u24 24),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3707,(R Z7249 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z684,Z4815,Z684,Z684⟩,⟨(R Z1706 u113 113),(R (R Z5340 u90 90) u100 100),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u57 Z2940 57),(R Z6807 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3955,(R Z7450 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4211 u86 86),(R (R Z7736 u28 28) u40 40),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z4974,Z864,Z864⟩,⟨Z2058,(R (R Z5588 u100 100) u106 106),Z2058,Z2058⟩,⟨Z3319,(R Z6990 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),Z4462,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5106 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2407,(R (R Z5759 u106 106) u107 107),Z2407,Z2407⟩,⟨Z3530,(R Z7130 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z581,(R Z4735 u90 90),Z581,Z581⟩,⟨(R Z1579 u27 27),(R Z5236 u86 86),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2649,(R Z6633 u40 40),Z2649,Z2649⟩,⟨Z3756,Z7290,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),(R Z4842 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1776,(R (R Z5363 u90 90) u106 106),Z1776,Z1776⟩,⟨(R u57 Z3019 57),(R Z6859 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4003 u100 100),(R (R Z7517 u24 24) u40 40),(R Z4003 u100 100),(R Z4003 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4263 u90 90),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z961 91),Z5004,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5617 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3380,Z7025,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),Z4523,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),(R (R Z5130 u84 84) u100 100),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5809 u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3606,Z7160,Z3606,Z3606⟩⟩,⟨⟨Z597,(R Z4757 u84 84),Z597,Z597⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5259 u86 86) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2686,(R Z6726 u40 40),Z2686,Z2686⟩,⟨Z3829,(R Z7347 u24 24),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z751 71),(R Z4871 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5388 u90 90) u107 107),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6897 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨(R Z4055 u86 86),(R Z7589 u28 28),(R Z4055 u86 86),(R Z4055 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4067,(R Z7594 u28 28),(R u1 Z18 1)⟩,⟨Z770,Z4881,Z770,Z770⟩,⟨(R u117 Z1900 117),(R Z5396 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3114,Z6908,Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4274 u90 90) u106 106),(R Z7766 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,(R Z5014 u106 106),Z986,Z986⟩,⟨Z2206,Z5627,Z2206,Z2206⟩,⟨Z3390,(R Z7042 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z436,(R (R Z4554 u106 106) u107 107),Z436,Z436⟩,⟨(R u91 Z1378 91),(R Z5141 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2482,Z5830,Z2482,Z2482⟩,⟨Z3614,(R Z7168 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z621,(R Z4763 u84 84),Z621,Z621⟩,⟨Z1638,(R (R Z5269 u86 86) u106 106),Z1638,Z1638⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6737 u24 24),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3835,(R Z7355 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4118,(R Z7641 u24 24),(R u1 Z36 1)⟩,⟨Z795,(R Z4920 u84 84),Z795,Z795⟩,⟨Z1955,(R Z5525 u100 100),Z1955,Z1955⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z6946,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4371,(R Z7828 u44 44),(R u7 Z305 7)⟩,⟨(R Z1099 u24 24),Z5056,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2316 u46 46),(R (R Z5675 u100 100) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z488 u106 106),(R Z4614 u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1469 u30 30),(R Z5170 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2502,Z6175,Z2502,Z2502⟩,⟨Z3654,(R Z7205 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z654,(R (R Z4787 u90 90) u100 100),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5305 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2869,(R Z6769 u28 28),Z2869,Z2869⟩,⟨Z3875,Z7431,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R (R Z7713 u24 24) u40 40),(R u65 Z69 65)⟩,⟨(R u1 Z821 1),(R Z4944 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1997 7),(R Z5554 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3260 u125 125),Z6976,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4419,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2346 u125 125),(R Z5718 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3500,(R Z7108 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z547,Z4671,Z547,Z547⟩,⟨(R u126 Z1536 126),(R (R Z5206 u86 86) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2619,(R Z6507 u24 24),Z2619,Z2619⟩,⟨Z3715,(R Z7254 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z692,Z4821,Z692,Z692⟩,⟨Z1727,(R Z5347 u90 90),Z1727,Z1727⟩,⟨(R u57 Z2946 57),(R (R Z6834 u24 24) u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3978 u84 84),(R Z7463 u40 40),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨Z161,(R Z4223 u86 86),(R (R Z7744 u28 28) u44 44),Z161⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4982 u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z2080 u120 120),(R Z5596 u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3335,(R Z6998 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4478 u100 100) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5114 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2431,(R Z5767 u106 106),Z2431,Z2431⟩,⟨Z3564,(R Z7135 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z586,(R Z4742 u107 107),Z586,Z586⟩,⟨(R u91 Z1586 91),(R Z5245 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2662 u113 113),(R (R Z6675 u40 40) u44 44),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3761,Z7301,Z3761,Z3761⟩⟩,⟨⟨(R u7 Z722 7),Z4851,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R Z5371 u90 90),Z1791,Z1791⟩,⟨(R u57 Z3032 57),(R Z6869 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4011 u106 106),(R (R Z7557 u40 40) u44 44),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4075 u100 100),Z7609,(R u65 Z22 65)⟩,⟨Z774,Z4896,Z774,Z774⟩,⟨(R u117 Z1914 117),(R Z5410 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z3118 u122 122),(R Z6922 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z267,(R (R Z4279 u90 90) u107 107),(R Z7799 u44 44),Z267⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z5637,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3422,(R Z7049 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z450,(R Z4571 u106 106),Z450,Z450⟩,⟨(R u91 Z1389 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2487,Z5846,Z2487,Z2487⟩,⟨Z3618,(R Z7178 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z631,(R Z4770 u86 86),Z631,Z631⟩,⟨Z1644,(R (R Z5276 u86 86) u106 106),Z1644,Z1644⟩,⟨(R u62 Z2792 62),(R Z6743 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,Z7364,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4135 u84 84),(R (R Z7689 u24 24) u28 28),(R u1 Z40 1)⟩,⟨Z799,(R (R Z4925 u86 86) u100 100),Z799,Z799⟩,⟨Z1965,(R Z5532 u106 106),Z1965,Z1965⟩,⟨(R Z3233 u64 64),Z6959,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4379,(R Z7835 u40 40),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R Z5061 u84 84) u86 86) u100 100),Z1129,Z1129⟩,⟨Z2321,(R Z5682 u100 100),Z2321,Z2321⟩,⟨Z3451,(R Z7078 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4623,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1475,(R Z5177 u84 84),Z1475,Z1475⟩,⟨Z2506,Z6271,Z2506,Z2506⟩,⟨Z3665,Z7224,Z3665,Z3665⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4791 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1680,(R (R Z5330 u90 90) u106 106),Z1680,Z1680⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R Z6782 u24 24),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩,⟨Z3879,(R (R Z7439 u24 24) u40 40),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4191 u86 86) u90 90),(R (R Z7718 u24 24) u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),(R Z4951 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2013 71),Z5564,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3293 126),(R (R Z6982 u24 24) u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4431 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5081 u84 84) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u126 Z2384 126),Z5727,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3510,(R Z7121 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4704,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1555,(R (R Z5225 u86 86) u106 106),Z1555,Z1555⟩,⟨Z2632,(R (R Z6519 u24 24) u44 44),Z2632,Z2632⟩,⟨Z3722,(R Z7273 u40 40),Z3722,Z3722⟩⟩,⟨⟨Z700,(R Z4828 u106 106),Z700,Z700⟩,⟨(R u114 Z1757 114),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3986 u90 90),(R (R Z7479 u40 40) u44 44),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4245 u86 86),(R (R Z7749 u28 28) u40 40),(R Z188 u84 84)⟩,⟨Z924,(R (R Z4992 u100 100) u106 106),Z924,Z924⟩,⟨(R u57 Z2086 57),Z5607,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R Z7004 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z396 1),(R Z4495 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5119 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R Z5788 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,Z7149,Z3570,Z3570⟩⟩,⟨⟨Z590,Z4749,Z590,Z590⟩,⟨(R u91 Z1592 91),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2671 56),Z6713,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3773,(R Z7322 u28 28),Z3773,Z3773⟩⟩,⟨⟨(R u71 Z739 71),(R Z4860 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),(R (R Z5375 u90 90) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z3055 121),(R Z6878 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4030,(R Z7568 u28 28),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4086 u107 107),(R Z7625 u40 40),(R u65 Z26 65)⟩,⟨Z780,(R Z4908 u84 84),Z780,Z780⟩,⟨Z1931,(R Z5511 u106 106),Z1931,Z1931⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6927 u40 40),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z288,(R Z4294 u90 90),(R Z7810 u40 40),Z288⟩,⟨(R u117 Z1062 117),Z5029,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5658 u100 100),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3428,Z7060,Z3428,Z3428⟩⟩,⟨⟨Z456,(R Z4587 u106 106),Z456,Z456⟩,⟨(R u91 Z1393 91),(R (R Z5156 u84 84) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2491,Z6051,Z2491,Z2491⟩,⟨Z3632,Z7189,Z3632,Z3632⟩⟩,⟨⟨Z644,(R (R Z4774 u86 86) u106 106),Z644,Z644⟩,⟨Z1651,(R (R Z5283 u86 86) u107 107),Z1651,Z1651⟩,⟨(R u56 Z2833 56),Z6749,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3861,(R Z7400 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4150 u84 84) u106 106),(R (R (R Z7693 u24 24) u28 28) u44 44),(R u1 Z44 1)⟩,⟨Z806,(R Z4929 u86 86),Z806,Z806⟩,⟨(R Z1974 u118 118),(R (R Z5542 u106 106) u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3245,Z6965,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z321 71),(R Z4386 u107 107),(R Z7846 u40 40),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5065 u84 84) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2328,(R Z5692 u100 100),Z2328,Z2328⟩,⟨Z3456,(R Z7090 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R Z514 u27 27),Z4643,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1487,(R (R Z5195 u86 86) u90 90),Z1487,Z1487⟩,⟨(R u114 Z2602 114),(R Z6329 u40 40),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3675,(R (R Z7244 u24 24) u44 44),Z3675,Z3675⟩⟩,⟨⟨Z679,(R Z4798 u90 90),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5335 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2937 57),Z6791,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3883,(R Z7446 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4205 u86 86) u100 100),(R (R Z7728 u24 24) u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),(R Z4970 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z5571,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),(R (R Z6987 u24 24) u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4439,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5102 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2401,Z5745,Z2401,Z2401⟩,⟨Z3519,(R Z7126 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z574,Z4731,Z574,Z574⟩,⟨Z1568,(R Z5230 u86 86),Z1568,Z1568⟩,⟨Z2645,(R (R Z6551 u28 28) u40 40),Z2645,Z2645⟩,⟨Z3738,(R Z7284 u40 40),Z3738,Z3738⟩⟩,⟨⟨Z704,Z4837,Z704,Z704⟩,⟨Z1768,(R (R Z5358 u90 90) u100 100),Z1768,Z1768⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3995,(R Z7491 u28 28),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4251 u86 86),(R Z7753 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z943 u27 27),(R Z4997 u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2128 121),(R Z5612 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7020,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R Z4512 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1369 91),(R (R Z5127 u84 84) u100 100),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2453 u107 107),(R Z5795 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3594,Z7155,Z3594,Z3594⟩⟩,⟨⟨Z594,(R Z4754 u84 84),Z594,Z594⟩,⟨Z1603,(R (R Z5256 u86 86) u100 100),Z1603,Z1603⟩,⟨(R u56 Z2683 56),Z6718,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3826,Z7334,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z746 71),(R Z4867 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,(R (R Z5382 u90 90) u107 107),Z1834,Z1834⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6891 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4046,(R (R Z7584 u24 24) u44 44),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,Z7631,(R u65 Z31 65)⟩,⟨Z787,(R Z4913 u84 84),Z787,Z787⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5521 u100 100),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6938,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4308 u90 90),(R Z7824 u40 40),(R Z296 u86 86)⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5667 u100 100) u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3437,(R Z7064 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z462,(R Z4595 u107 107),Z462,Z462⟩,⟨Z1439,(R (R Z5163 u84 84) u107 107),Z1439,Z1439⟩,⟨Z2498,Z6097,Z2498,Z2498⟩,⟨Z3644,Z7195,Z3644,Z3644⟩⟩,⟨⟨Z650,(R Z4782 u86 86),Z650,Z650⟩,⟨Z1655,(R Z5290 u86 86),Z1655,Z1655⟩,⟨(R u117 Z2864 117),(R Z6759 u40 40),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3866,(R Z7413 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u84 84),(R Z7703 u24 24),(R u65 Z65 65)⟩,⟨Z810,(R Z4936 u86 86),Z810,Z810⟩,⟨(R u7 Z1990 7),(R Z5549 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3256,Z6970,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z326 71),Z4403,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5072 u84 84) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,(R Z5712 u106 106),Z2339,Z2339⟩,⟨Z3471,(R Z7097 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u91 Z522 91),Z4647,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1497 u125 125),(R (R (R Z5199 u86 86) u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6409 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z686,(R Z4816 u106 106),Z686,Z686⟩,⟨Z1712,(R (R Z5342 u90 90) u106 106),Z1712,Z1712⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3967,(R Z7451 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4215 u86 86) u106 106),(R Z7739 u28 28),Z141⟩,⟨Z869,Z4977,Z869,Z869⟩,⟨Z2071,(R (R Z5589 u100 100) u107 107),Z2071,Z2071⟩,⟨Z3321,(R Z6994 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),Z4463,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5107 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2413,(R (R Z5760 u106 106) u107 107),Z2413,Z2413⟩,⟨Z3531,(R Z7131 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z582,Z4737,Z582,Z582⟩,⟨(R u91 Z1580 91),(R (R Z5237 u86 86) u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2657,(R Z6635 u40 40),Z2657,Z2657⟩,⟨Z3757,Z7295,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z714 7),(R Z4844 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R Z5364 u90 90) u107 107),Z1779,Z1779⟩,⟨(R u57 Z3020 57),(R Z6864 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4004 u100 100),(R (R Z7518 u24 24) u44 44),(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4266 u90 90) u100 100),(R (R Z7760 u28 28) u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z966 u84 84),Z5007,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2161 u46 46),(R Z5618 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3382,(R Z7028 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),Z4524,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1374 91),(R (R Z5131 u84 84) u100 100),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5810 u107 107),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3609,(R (R Z7163 u40 40) u44 44),Z3609,Z3609⟩⟩,⟨⟨Z598,(R (R Z4758 u84 84) u106 106),Z598,Z598⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5260 u86 86),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u114 Z2694 114),Z6729,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3830,(R (R Z7348 u24 24) u40 40),Z3830,Z3830⟩⟩,⟨⟨Z758,(R Z4874 u107 107),Z758,Z758⟩,⟨Z1871,(R (R Z5389 u90 90) u107 107),Z1871,Z1871⟩,⟨Z3103,Z6898,Z3103,Z3103⟩,⟨(R Z4056 u86 86),(R Z7590 u28 28),(R Z4056 u86 86),(R Z4056 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33674 ok33674)
