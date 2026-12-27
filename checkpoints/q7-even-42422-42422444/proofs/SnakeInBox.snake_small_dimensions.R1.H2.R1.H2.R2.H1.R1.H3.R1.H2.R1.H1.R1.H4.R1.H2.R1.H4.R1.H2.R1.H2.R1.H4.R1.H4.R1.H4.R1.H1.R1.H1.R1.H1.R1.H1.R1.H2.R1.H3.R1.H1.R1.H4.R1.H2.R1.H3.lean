import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27729 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7527046286976412385308) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 8265006136212335362102) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 7305766414088694906892) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 3288473613) (lf 11543150636) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 918839885556187200) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490649) (lf 8191147084731138834454) (lf 141302345490649) (lf 141302345490649)) (lf 3522875)) (node (node (lf 15944730714125) (lf 125358956118106) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1035953267077333092) (lf 13624729795) (lf 13624729795)) (node (lf 16040878283) (lf 8781650066171335786528) (lf 16040878283) (lf 16040878283)) (lf 3539313)) (node (node (lf 29140078338083) (lf 1008900882987483180) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 909828288926007304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 8560262132181328658494) (lf 8523817079) (lf 8523817079)) (lf 1026915279751708683))) (node (node (node (lf 1089541) (lf 85770363109404) (lf 1089541) (lf 1089541)) (node (lf 12886352044) (lf 8265123229802647207990) (lf 12886352044) (lf 12886352044)) (node (lf 16711950553) (lf 7969669061156398088212) (lf 16711950553) (lf 16711950553)) (lf 3277079)) (node (node (lf 12013723795) (lf 704564) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 1035933475868033088) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892579) (lf 6272613645666841002010) (lf 1892579) (lf 1892579)) (lf 3211591)) (node (node (lf 103914386137229) (lf 918828887084269612) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 101166210785318) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941709) (lf 8191291207615796346916) (lf 1941709) (lf 1941709)) (lf 3391869)) (node (node (lf 10847144907794593103878) (lf 1008908577555300404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 6124985642184786214924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1693419988264583272) (lf 1026920777309929479))) (node (node (node (lf 13221798021) (lf 837755301054070812) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 8265006138411358617658) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 936849887495585812) (lf 120410617757850) (lf 120410617757850)) (lf 3211559)) (node (node (lf 12215050386) (lf 12214845494) (lf 12215050386) (lf 12215050386)) (node (lf 175926223028272) (lf 1026932873683042380) (lf 175926223028272) (lf 175926223028272)) (node (lf 1044961022799544484) (lf 8560226083593100328986) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673)) (node (node (lf 999903581619568790) (lf 7084387488397454164012) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027736550504384708614) (lf 7674512142180183867400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449747505) (lf 7969786166841337839658) (lf 7449747505) (lf 7449747505)) (lf 85765396856843)) (node (node (lf 12550774955) (lf 1117004865827602484) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 7010438364923710062604) (lf 6375989323) (lf 6375989323)) (lf 1007675) (lf 981896874993221643))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483659030556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651826838) (lf 8412697184591615311930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 7969714098252183502870) (lf 69825364418639) (lf 69825364418639)) (lf 3211569)) (node (node (lf 10404369013426366930954) (lf 136352327729216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 7121298999747529801888) (lf 126452293746774) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 7969786161343779700768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145)) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 7674566185375712411656) (lf 14027366537) (lf 14027366537)) (node (lf 1007667) (lf 999903583229689918) (lf 1007667) (lf 1007667)) (lf 12885426187)) (node (node (lf 97318390292645) (lf 1035953265466703924) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 7453223273088327909388) (lf 1794259) (lf 1794259)) (lf 141303889002688) (lf 10469408796)))) (node (node (node (node (lf 286731) (lf 8486276978811053899804) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 864791192469504054) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 8191237151226128269324) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 5435957257) (lf 112161729380396) (lf 5435957257) (lf 5435957257)) (node (lf 846779546229620890) (lf 105561572687936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345375905) (lf 936849887629803542) (lf 141302345375905) (lf 141302345375905)) (lf 3375425)) (node (node (lf 51129505521677) (lf 125359358771296) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 909804098797781004) (lf 15235375299) (lf 15235375299)) (node (lf 130857723248810) (lf 7453250307880231714852) (lf 130857723248810) (lf 130857723248810)) (lf 3506547)) (node (node (lf 55528894275589) (lf 864791188308672564) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698520779) (lf 7674755336560062316552) (lf 14698520779) (lf 14698520779)) (lf 8523800679) (lf 105557411659787))) (node (node (node (lf 2483134469) (lf 8043600157037493141532) (lf 2483134469) (lf 2483134469)) (node (lf 3557187603) (lf 981884782781349942) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7674566191972782178324) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 1220629) (lf 15435874356) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 1035940071327055948) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 8191102050933888303130) (lf 1859747) (lf 1859747)) (lf 3162443)) (node (node (lf 846763051944411276) (lf 1026915279751774252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758931077) (lf 999903578733396030) (lf 13758931077) (lf 13758931077)) (node (lf 15906480301) (lf 828755801064947750) (lf 15906480301) (lf 15906480301)) (lf 3506557)) (node (node (lf 127005875298467) (lf 918839882200645684) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 7010429357724455305228) (lf 114912724082829) (lf 114912724082829)) (lf 136905775456441) (lf 918836583665713163))) (node (node (node (lf 581639) (lf 8265006121918684200988) (lf 581639) (lf 581639)) (node (lf 11437512780695877238806) (lf 864793391492759610) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321741) (lf 7674755343157132083220) (lf 6510321741) (lf 6510321741)) (lf 3326247)) (node (node (lf 2214780937) (lf 119859250413626) (lf 2214780937) (lf 2214780937)) (node (lf 106115691421881) (lf 1008926169741606998) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029942616103) (lf 6272631663363885400096) (lf 61029942616103) (lf 61029942616103)) (lf 3539287)) (node (node (lf 6509830173) (lf 8486340038001930223660) (lf 6509830173) (lf 6509830173)) (node (lf 15436669122) (lf 6051207670890045292552) (lf 15436669122) (lf 15436669122)) (node (lf 7047094321) (lf 936849889374634032) (lf 7047094321) (lf 7047094321)) (lf 864776894657298443)) (node (node (lf 26941055131685) (lf 125351037157428) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 8781325796003048243212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1711434936395595868) (lf 119852807929867))) (node (node (node (lf 112711552835717) (lf 8412697168098940895260) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261814) (lf 9150593969139103825978) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690051161) (lf 7674584207470803320854) (lf 53332690051161) (lf 53332690051161)) (lf 3424565)) (node (node (lf 14698127515) (lf 123158993305676) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933327044768) (lf 9150593986731289870426) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 855785095008075808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 3422904355) (lf 981879282807259180) (lf 3422904355) (lf 3422904355)) (node (lf 15638143185) (lf 6493992579054663139336) (lf 15638143185) (lf 15638143185)) (node (lf 111830139851395718072385586) (lf 936857586492899398) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15435874315)) (node (node (lf 130303739125901) (lf 136347898544180) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 7453232280287582666764) (lf 14698569875) (lf 14698569875)) (lf 3227907) (lf 112160655638556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490618908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 8412634131997808754742) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7969903243938975268876) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 1543675923) (lf 125355869110316) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 9150566950839874437184) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214162190496) (lf 7969849206241004863510) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 126459138850916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1459208065340948484) (lf 765696607303057434) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1941613) (lf 8191147092427720228900) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 125905692565637) (lf 1008906378532012084) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 8781587002582412951560) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 123151745187847))) (node (node (node (lf 10000343173) (lf 819740902544556060) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9150611981338590085174) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 6493992585651732906004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440925)) (node (node (lf 3556941829) (lf 105565330604086) (lf 3556941829) (lf 3556941829)) (node (lf 11732696719070832541742) (lf 8412697194487219961932) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 107598678076773038304280644) (lf 8191120065332397817882) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391821)) (node (node (lf 1564833) (lf 7084369473998944649260) (lf 1564833) (lf 1564833)) (node (lf 15369609413) (lf 6051162634893771505672) (lf 15369609413) (lf 15369609413)) (node (lf 8523735087) (lf 891813892429758502) (lf 8523735087) (lf 8523735087)) (lf 3408255)) (node (node (lf 15436529831) (lf 1035933474257109044) (lf 15436529831) (lf 15436529831)) (node (lf 1062963875027697860) (lf 7674512144379207122956) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 136904835801273) (lf 102263037575179))) (node (node (node (lf 106507) (lf 864776898818342940) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 8412634134196832010298) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 8560289130689348747284) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 5972959253) (lf 136351925076026) (lf 5972959253) (lf 5972959253)) (node (lf 106115691323553) (lf 119855223881814) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798918) (lf 7453223284083444187168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473755)) (node (node (lf 6510092321) (lf 864785692227010604) (lf 6510092321) (lf 6510092321)) (node (lf 14564335815) (lf 7674521149379438624776) (lf 14564335815) (lf 14564335815)) (node (lf 1657385142991847472) (lf 7969885249331675054128) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 1008892084880637963)) (node (node (lf 26941055082509) (lf 1026940568519524404) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 7010456379322219577356) (lf 5436448785) (lf 5436448785)) (lf 17181802684) (lf 1008926169741606919))) (node (node (node (lf 112161729912964) (lf 8412724189696705167388) (lf 112161729912964) (lf 112161729912964)) (node (lf 16644571321) (lf 1035930177333149754) (lf 16644571321) (lf 16644571321)) (node (lf 53332689952801) (lf 7674593214670058078230) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 14698111123) (lf 13691240524) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 1026940570264436826) (lf 5033730115) (lf 5033730115)) (node (lf 8121032807) (lf 999900283084193824) (lf 8121032807) (lf 8121032807)) (lf 3457383)) (node (node (lf 15235063971) (lf 8265123224305089069100) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020804) (lf 828753600028393480) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1859795) (lf 1071965575314260038) (lf 1859795) (lf 1859795)) (lf 819749693805658123)) (node (node (lf 103915460010125) (lf 8264979114614571089974) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564237461) (lf 7305676342096147333132) (lf 14564237461) (lf 14564237461)) (lf 3318163) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 1008892084880834588) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681342992) (lf 1008906378532274230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967257) (lf 8781650055176219508748) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 10134659219) (lf 12214255668) (lf 10134659219) (lf 10134659219)) (node (lf 864795044787617948) (lf 9150593972437638709312) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504023779) (lf 8560262110191096102934) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 86322065875085) (lf 15436071014) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 972865488697360416) (lf 13758931139) (lf 13758931139)) (node (lf 7315693645) (lf 999900283352629284) (lf 7315693645) (lf 7315693645)) (lf 3539321)) (node (node (lf 1026915284114751620) (lf 100064014286900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 5534689831825006821388) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 837769590141796363))) (node (node (node (lf 11074117765) (lf 8264979100320919928860) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703204) (lf 1116992771602710582) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 828753600833699860) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 9150593979034708475980) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076773038304034852) (lf 999900282681540634) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457359)) (node (node (lf 1826971) (lf 8412535047308448284716) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 5534689829625983565832) (lf 1630279) (lf 1630279)) (node (lf 7449976913) (lf 999900283486847014) (lf 7449976913) (lf 7449976913)) (lf 3539327)) (node (node (lf 10994466657705893576714) (lf 981896874993221684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8781316788803793485836) (lf 5436465227) (lf 5436465227)) (lf 1121531562716496056) (lf 981890277923356683))) (node (node (node (lf 1155085) (lf 9150503880653881835548) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 981886979388653626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 6493974572352735019030) (lf 69825498701903) (lf 69825498701903)) (lf 3457325)) (node (node (lf 1261056276323008520) (lf 119859653066816) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115288670369) (lf 123153758814294) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 828753601639006240) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 15101075617) (lf 8486367059599694495788) (lf 15101075617) (lf 15101075617)) (node (lf 14564253833) (lf 7674539163777948139528) (lf 14564253833) (lf 14564253833)) (node (lf 1007735) (lf 8560289146082511536176) (lf 1007735) (lf 1007735)) (lf 11543085067)) (node (node (lf 11068532859376786292772) (lf 1026943867054456884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15034097868) (lf 8559982881516640485388) (lf 15034097868) (lf 15034097868)) (lf 14093884496544902398014) (lf 1026943867054456843))) (node (node (node (lf 90119) (lf 9150611967044938924060) (lf 90119) (lf 90119)) (node (lf 11585104751532957909018) (lf 8265060184905422045248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600517712) (lf 7969759134248457289750) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 1286173) (lf 15435874390) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1026943868799320160) (lf 13356277955) (lf 13356277955)) (node (lf 16712016103) (lf 8781587015776552484896) (lf 16712016103) (lf 16712016103)) (lf 3408241)) (node (node (lf 12013887651) (lf 981879285223211052) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020744) (lf 7969786148149640167432) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 991349) (lf 1044953873154637912) (lf 991349) (lf 991349)) (lf 918828887084204043)) (node (node (lf 8707655931444491223180) (lf 837769594705231926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14094467220) (lf 828759097855049740) (lf 14094467220) (lf 14094467220)) (lf 3514795) (lf 774704901304713244))))) (node (node (node (node (node (lf 286725) (lf 8043555121041219354652) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 8412580088802280210486) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 7453340366678639755276) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844221098) (lf 981890277923536960) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025179297) (lf 855785094336987158) (lf 123710025179297) (lf 123710025179297)) (lf 3211583)) (node (node (lf 51129237069845) (lf 126458467762266) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161600707) (lf 1117018060370149476) (lf 14161600707) (lf 14161600707)) (node (lf 16040681643) (lf 8781695102167609573408) (lf 16040681643) (lf 16040681643)) (lf 3359091)) (node (node (lf 55528894275619) (lf 9150611975841031946284) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175202411205714526218) (lf 936849886690279432) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 8560289168072744091736) (lf 8121147495) (lf 8121147495)) (lf 94566456066059))) (node (node (node (lf 872488965) (lf 6863008536317934354460) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8559964871516177481748) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 14161207443) (lf 14630469684) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 1116998269160849472) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 828750302701420570) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 720662262378037388) (lf 94563771777068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 101166210834470) (lf 15369543875) (lf 15369543875)) (node (lf 1941677) (lf 8191327236412815376420) (lf 1941677) (lf 1941677)) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 1035930175722176564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114897932) (lf 6272559594774731063308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1693419988264583256) (lf 1026920777309929483))) (node (node (node (lf 73735) (lf 7527136358968959959068) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 8412580091001303466042) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 972878684514615316) (lf 6510321755) (lf 6510321755)) (lf 3227943)) (node (node (lf 2214780949) (lf 105565599039546) (lf 2214780949) (lf 2214780949)) (node (lf 175926223028256) (lf 9150621000632472748108) (lf 175926223028256) (lf 175926223028256)) (node (lf 1062975421309026468) (lf 8781587012478017601562) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359063)) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 7969660047360073564168) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315726417) (lf 1044936280029069354) (lf 7315726417) (lf 7315726417)) (lf 819740897712504839)) (node (node (lf 12550758563) (lf 112158642372660) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 7453160222693544607756) (lf 6375989319) (lf 6375989319)) (lf 1007725) (lf 1008918473160097803))) (node (node (node (lf 81000834017446539126980612) (lf 1116978477548617756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 8486484160886587736122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 8560009908611962896406) (lf 15101321435) (lf 15101321435)) (lf 3260721)) (node (node (lf 10404369013426299748362) (lf 12885934144) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9445602264933595545776) (lf 136347898544214) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8781695141208057757862) (lf 8191147090228696973344) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 15638143173) (lf 7969714090555602108424) (lf 15638143173) (lf 15638143173)) (node (lf 811091) (lf 1071961177267748926) (lf 811091) (lf 811091)) (lf 14630469643)) (node (node (lf 97318390292621) (lf 1117018059967332404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 7969732107153134878732) (lf 1728707) (lf 1728707)) (lf 3162371) (lf 100066027552796)))) (node (node (node (node (lf 548875) (lf 9150359765465805717532) (lf 548875) (lf 548875)) (node (lf 4228243495) (lf 918834385313693750) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 7453376395475658784780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 3288604689) (lf 11543429164) (lf 3288604689) (lf 3288604689)) (node (lf 855786745484361882) (lf 8265123235300205346880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564909264) (lf 972878684648833046) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408193)) (node (node (lf 51129237020685) (lf 126458870415456) (lf 51129237020685) (lf 51129237020685)) (node (lf 8338874188302428700867) (lf 999876090942701580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857723052202) (lf 7969759141945038684196) (lf 130857723052202) (lf 130857723052202)) (lf 3252619)) (node (node (lf 10773132750418740527108) (lf 918834384642424884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 7969930263337716285448) (lf 14698504387) (lf 14698504387)) (lf 8523800663) (lf 112155286732811))) (node (node (node (lf 4630618117) (lf 8264961085922410414108) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 7969714097152671875092) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 3556941843) (lf 16643981364) (lf 3556941843) (lf 3556941843)) (node (lf 69823216672815) (lf 1117004865827684428) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 7010528444612839030810) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 846764701413179532) (lf 1116987273641361452) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1876165) (lf 999913474338046032) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 828759099599880230) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 12215181474) (lf 981890277923356724) (lf 12215181474) (lf 12215181474)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (lf 141303956185305) (lf 102260353220619))) (node (node (node (lf 1122313) (lf 8412580074508629049372) (lf 1122313) (lf 1122313)) (node (lf 105015777091763) (lf 918836584336949306) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321693) (lf 7969930269934786052116) (lf 6510321693) (lf 6510321693)) (lf 3195179)) (node (node (lf 5972959255) (lf 123157785346106) (lf 5972959255) (lf 5972959255)) (node (lf 106115691389105) (lf 1026940568519524438) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 6493992592248802672672) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 35736342732817) (lf 9150422824656682041388) (lf 35736342732817) (lf 35736342732817)) (node (lf 14027382981) (lf 6493929528659879837704) (lf 14027382981) (lf 14027382981)) (node (lf 1657385143260479568) (lf 972878686393663536) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 918820090991050763)) (node (node (lf 26941055131661) (lf 136347495612468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 6125012663782550487052) (lf 1712209) (lf 1712209)) (lf 2105581) (lf 123151745466379))) (node (node (node (lf 112711552966797) (lf 8486484144393913319452) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 1008908579568877626) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690051153) (lf 7969732112650693017622) (lf 53332690051153) (lf 53332690051153)) (lf 3473717)) (node (node (lf 102814874558611) (lf 125358016593996) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602263833815416992) (lf 1008926171754922074) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 909828290536620064) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 11208532131) (lf 1008900880974135340) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 7674584199774221926408) (lf 14564335753) (lf 14564335753)) (node (lf 2023651) (lf 972886383511928902) (lf 2023651) (lf 2023651)) (lf 16643981323)) (node (node (lf 130304007577765) (lf 7084387493895012302902) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352197) (lf 8191102043237306908684) (lf 14564352197) (lf 14564352197)) (lf 3252619) (lf 10469687324)))) (node (node (node (node (lf 1204357) (lf 864776894657495068) (lf 1204357) (lf 1204357)) (node (lf 4362477615) (lf 9150503894947532996662) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769431) (lf 8191264172823892541452) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 1812111379) (lf 126455380754476) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 981890280339488832) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 7969885235038023893014) (lf 1859683) (lf 1859683)) (lf 3522881)) (node (node (lf 10478164982626875768844) (lf 136354743648356) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940561512599404548) (lf 909811795379175450) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 893029) (lf 891813892295540772) (lf 893029) (lf 893029)) (lf 3449251)) (node (node (lf 94569074278532) (lf 1026920777309929524) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 8560262102494514708488) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575) (lf 123151745187851))) (node (node (node (lf 11074084997) (lf 7084387479601361141788) (lf 11074084997) (lf 11074084997)) (node (lf 12550824099) (lf 1026920779055136822) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 7305649324896429572116) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473693)) (node (node (lf 10537312403) (lf 112162400469046) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405495) (lf 9150566957436944203852) (lf 106115691405495) (lf 106115691405495)) (node (lf 107598678076773038304280612) (lf 7674638252865355120666) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457357)) (node (node (lf 1826977) (lf 819749695953223724) (lf 1826977) (lf 1826977)) (node (lf 13758931077) (lf 6272523563778688778248) (lf 13758931077) (lf 13758931077)) (node (lf 13503584176538181550126) (lf 909828290939273254) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441023)) (node (node (lf 126456052375714) (lf 1116998268757737524) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062963875027697804) (lf 7969660049559096819724) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153058410315186392) (lf 918839882200645639))) (node (node (node (lf 221195) (lf 8043699236229295472668) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 8486421110491804434490) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 6272586621870053474326) (lf 53332690034775) (lf 53332690034775)) (lf 3375405)) (node (node (lf 5972860937) (lf 12483280954) (lf 5972860937) (lf 5972860937)) (node (lf 106115557171377) (lf 1026943867054456918) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 7674584212968361459744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 10625756967207516209168) (lf 8043645201829859950636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15638077639) (lf 7969669054559328321544) (lf 15638077639) (lf 15638077639)) (node (lf 1657384043480219696) (lf 8191246178216592326704) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 1026906483658555399)) (node (node (lf 59926672416805) (lf 1035947767908483124) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223377) (lf 7305604284502109274124) (lf 6510223377) (lf 6510223377)) (lf 69826438225983) (lf 1008926169741606923))) (node (node (node (lf 112161730035853) (lf 8486511165991677591580) (lf 112161730035853) (lf 112161730035853)) (node (lf 1531963) (lf 1116994970625966138) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 7969741119849947774998) (lf 53332555800609) (lf 53332555800609)) (lf 3408183)) (node (node (lf 14698373275) (lf 14630469718) (lf 14698373275) (lf 14698373275)) (node (lf 5570601027) (lf 1035947769519194202) (lf 5570601027) (lf 5570601027)) (node (lf 8121032805) (lf 1044936279357980704) (lf 8121032805) (lf 8121032805)) (lf 3285391)) (node (node (lf 11476983971) (lf 8412697176895033917484) (lf 11476983971) (lf 11476983971)) (node (lf 972891882010476680) (lf 6494019600652427411464) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1859763) (lf 972888582535184458) (lf 1859763) (lf 1859763)) (lf 837764092583575559)) (node (node (lf 130303739076749) (lf 8412553067204515938358) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497235140) (lf 7453250294686092181516) (lf 14497235140) (lf 14497235140)) (lf 3350935) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 1026906483658752028) (lf 1597587) (lf 1597587)) (node (lf 12886352044) (lf 1026920777310191670) (lf 12886352044) (lf 12886352044)) (node (lf 1843417) (lf 5903633724897170210836) (lf 1843417) (lf 1843417)) (lf 3326223)) (node (node (lf 10403094675) (lf 12482723892) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 8560289131788860375062) (lf 1876195) (lf 1876195)) (lf 3227973)) (node (node (lf 88521223348365) (lf 16644030584) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 792723702625468452) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 1044936279626416164) (lf 7315693613) (lf 7315693613)) (lf 3187075)) (node (node (lf 125355869642884) (lf 864793387331960884) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140365) (lf 5682263784414951669772) (lf 51132727140365) (lf 51132727140365)) (lf 136356019617974) (lf 100061329932299))) (node (node (node (lf 13221601413) (lf 8412553052910864777244) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461703188) (lf 7527136375461634375738) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060489244874) (lf 7453250299084138692628) (lf 122060489244874) (lf 122060489244874)) (lf 3178789)) (node (node (lf 5838659603) (lf 125356540198966) (lf 5838659603) (lf 5838659603)) (node (lf 105565935583414) (lf 1008918475173527628) (lf 105565935583414) (lf 105565935583414)) (node (lf 128108474179749) (lf 7674701303260138422298) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 1564823) (lf 8486322023603420708908) (lf 1564823) (lf 1564823)) (node (lf 47834057990211) (lf 5903624711100845686792) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449976881) (lf 1044936279760633894) (lf 7449976881) (lf 7449976881)) (lf 10469212167)) (node (node (lf 10994520702000933650442) (lf 1008918473160097844) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 6051207673089068548108) (lf 5436465223) (lf 5436465223)) (lf 1153058409375531192) (lf 1008911876090232843))) (node (node (node (lf 42333143965709) (lf 918820094346887196) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925158) (lf 1008908577555529786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 828750302432985110) (lf 52232909938767) (lf 52232909938767)) (lf 3506477)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1117018059967332438) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941383) (lf 7674593220167616217120) (lf 135805726941383) (lf 135805726941383)) (lf 3375457)) (node (node (lf 123708011454621) (lf 9150449846254446313516) (lf 123708011454621) (lf 123708011454621)) (node (lf 15637995657) (lf 6051252706886319079432) (lf 15637995657) (lf 15637995657)) (node (lf 974947) (lf 891817192172601406) (lf 974947) (lf 974947)) (lf 425995)) (node (node (lf 11068532859376786292748) (lf 1035951066443415604) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 8781343810401557757964) (lf 1728595) (lf 1728595)) (lf 17249018081) (lf 123153758814219))) (node (node (node (lf 385035) (lf 1026906485403975708) (lf 385035) (lf 385035)) (node (lf 11585104751532957843482) (lf 8412634137495366893632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517664) (lf 828759098526138390) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391803)) (node (node (lf 18143888236565) (lf 16643981398) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1035951068054077536) (lf 13624713411) (lf 13624713411)) (node (lf 16712016101) (lf 8191327234213792120864) (lf 16712016101) (lf 16712016101)) (lf 3441009)) (node (node (lf 15235113123) (lf 8412724198492798189612) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766004360) (lf 8191147077034557440008) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 958565) (lf 1071975470918910040) (lf 958565) (lf 958565)) (lf 94563771711499)) (node (node (lf 8707709976289488486540) (lf 7527136373262611120182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14497120404) (lf 7453277316283856453644) (lf 14497120404) (lf 14497120404)) (lf 3547567) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 548869) (lf 8264916049926136627228) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 8486367065097252634678) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 8191210129628363997196) (lf 52232641470535) (lf 52232641470535)) (lf 3326217)) (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (node (lf 855787295844221082) (lf 1008911876090413120) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490593) (lf 882806692101259286) (lf 141302345490593) (lf 141302345490593)) (lf 3277119)) (node (node (lf 18143888187405) (lf 136354072559706) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1117019159881777254) (lf 15235342531) (lf 15235342531)) (node (lf 15235375275) (lf 828753601907441700) (lf 15235375275) (lf 15235375275)) (lf 3391859)) (node (node (lf 29140078338053) (lf 1116987274044571692) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410282221763) (lf 972878683709308936) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 8781695132953935151192) (lf 8121147479) (lf 8121147479)) (lf 100059182432267))) (node (node (node (lf 2483101701) (lf 7084369465202851627036) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 8486484158687564480566) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 7453178241490100633620) (lf 52233044189211) (lf 52233044189211)) (lf 3408153)) (node (node (lf 14161240211) (lf 15033172020) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 1008918473160179788) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007331) (lf 7453223280784909303834) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 846764701413228692) (lf 981879282806980652) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1679557) (lf 936845487368699952) (lf 1679557) (lf 1679557)) (node (lf 15906676941) (lf 8560289139485441769508) (lf 15906676941) (lf 15906676941)) (lf 3441021)) (node (node (lf 10847144912193109417990) (lf 1116994970222805044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 6493920523659648335884) (lf 114912724082885) (lf 114912724082885)) (lf 1693419988130267224) (lf 100064014286859))) (node (node (node (lf 188423) (lf 864776896133988380) (lf 188423) (lf 188423)) (node (lf 11437512784544503578662) (lf 8486367067296275890234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869901) (lf 999900282278887444) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 1543675913) (lf 112162668904506) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047604256) (lf 1035940072937799756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1062977070777794724) (lf 8781650062872800903194) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424599)) (node (node (lf 2214830097) (lf 8264979109117012951084) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 8559955857719852957704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726385) (lf 882806693846089776) (lf 7315726385) (lf 7315726385)) (lf 819740897712504843)) (node (node (lf 102266125508770) (lf 119852807929908) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731143) (lf 7969669056758351577100) (lf 7449731143) (lf 7449731143)) (lf 1007709) (lf 1026932871938015243))) (node (node (node (lf 95118293049477) (lf 85770363387932) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 9150566947541339553850) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212570) (lf 6272631657866327261206) (lf 15034212570) (lf 15034212570)) (lf 3375413)) (node (node (lf 10537361555) (lf 13690912844) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545760) (lf 8412724223781565628506) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 8560081971703559094304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461)) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 8560009900915381501960) (lf 14564237449) (lf 14564237449)) (node (lf 811059) (lf 936856486981271620) (lf 811059) (lf 811059)) (lf 15033171979)) (node (node (lf 130304007577771) (lf 125352782102580) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 8560027917512914272268) (lf 1728659) (lf 1728659)) (lf 3187075) (lf 102265050841116)))) (node (node (node (node (lf 286739) (lf 774704906270769180) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 8043699250522946633782) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 8191246158425383026700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293453)) (node (node (lf 5436088337) (lf 119858310889516) (lf 5436088337) (lf 5436088337)) (node (lf 12953559227) (lf 8412697187890150195264) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976446263456) (lf 999900282413105174) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440961)) (node (node (lf 10478164982626875818004) (lf 136354475212896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 720658412006014998) (lf 1613893) (lf 1613893)) (node (lf 129757540335786) (lf 828759099465662500) (lf 129757540335786) (lf 129757540335786)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 100061329932340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860459299010) (lf 8191291192222633558024) (lf 119860459299010) (lf 119860459299010)) (lf 8523800631) (lf 5771788299))) (node (node (node (lf 4630814725) (lf 8412535038512355262492) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961290) (lf 8560009907512451268628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375389)) (node (node (lf 29139004465171) (lf 1032244) (lf 29139004465171) (lf 29139004465171)) (node (lf 11732696719620923932718) (lf 112158642454604) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 55531981545509) (lf 7453250302382673575962) (lf 55531981545509) (lf 55531981545509)) (lf 3244363)) (node (node (lf 1319067) (lf 94566456131628) (lf 1319067) (lf 1319067)) (node (lf 1613957) (lf 5460866824533992112136) (lf 1613957) (lf 1613957)) (node (lf 8523735143) (lf 855785095410728998) (lf 8523735143) (lf 8523735143)) (lf 3359103)) (node (node (lf 15436406946) (lf 1008911876090232884) (lf 15436406946) (lf 15436406946)) (node (lf 114912724033677) (lf 7305577262904345001996) (lf 114912724033677) (lf 114912724033677)) (lf 141303956185273) (lf 981886979388424203))) (node (node (node (lf 1188959098322862084) (lf 8486367050803601473564) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101717107957927) (lf 8043699252721969889338) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 8191291198819703324692) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 5972877321) (lf 125356808634426) (lf 5972877321) (lf 5972877321)) (node (lf 106115691389089) (lf 1035947767908483158) (lf 106115691389089) (lf 106115691389089)) (node (lf 56631493189671) (lf 7231862355198526914592) (lf 56631493189671) (lf 56631493189671)) (lf 3391835)) (node (node (lf 53330676293661) (lf 837764097147093036) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564253893) (lf 828744803935240200) (lf 14564253893) (lf 14564253893)) (node (lf 1657385143260479536) (lf 999900284157935664) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 85767678558219)) (node (node (lf 24741897609229) (lf 8456421428) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 6272586616372495335436) (lf 5436465229) (lf 5436465229)) (lf 2105533) (lf 125351037157387))) (node (node (node (lf 94568470126724) (lf 9150566931048665137180) (lf 94568470126724) (lf 94568470126724)) (node (lf 16644513974) (lf 9150611983537613340730) (lf 16644513974) (lf 16644513974)) (node (lf 53332690051105) (lf 8191093041535610290198) (lf 53332690051105) (lf 53332690051105)) (lf 3506485)) (node (node (lf 120407060603027) (lf 126457528238156) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8486529214475047567450) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 936849888300892192) (lf 7047274597) (lf 7047274597)) (lf 3539301)) (node (node (lf 11476967587) (lf 1116987273641639980) (lf 11476967587) (lf 11476967587)) (node (lf 15638077577) (lf 7969732104954111623176) (lf 15638077577) (lf 15638077577)) (node (lf 2023635) (lf 999907981276201030) (lf 2023635) (lf 2023635)) (lf 1032203)) (node (node (lf 103915728511117) (lf 837769592020877366) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564352149) (lf 828755799320117260) (lf 14564352149) (lf 14564352149)) (lf 3260675) (lf 119857237147676)))) (node (node (node (node (lf 1335429) (lf 918820090991247388) (lf 1335429) (lf 1335429)) (node (lf 4362477613) (lf 918834387998048310) (lf 4362477613) (lf 4362477613)) (node (lf 6510288983) (lf 8560199054298754662412) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 8412724209487914467392) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 7969930271034297679894) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 88521223397525) (lf 15301853284) (lf 88521223397525) (lf 88521223397525)) (node (lf 1459221259480481796) (lf 101165808181280) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 893005) (lf 936849888569327652) (lf 893005) (lf 893005)) (lf 3473785)) (node (node (lf 125355869642914) (lf 1035927976698888244) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132727140421) (lf 8560289124092278980616) (lf 51132727140421) (lf 51132727140421)) (lf 16712130791) (lf 125351036878859))) (node (node (node (lf 13221568645) (lf 7527109337371195686940) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 9150620988537844842550) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825607806998102042) (lf 7674584206371291693076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490077)) (node (node (lf 10537312389) (lf 12214517814) (lf 10537312389) (lf 10537312389)) (node (lf 12953575611) (lf 981896877409255500) (lf 12953575611) (lf 12953575611)) (node (lf 107598678058756990325784612) (lf 936849887898239002) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490125)) (node (node (lf 1269911) (lf 8043600165833586163756) (lf 1269911) (lf 1269911)) (node (lf 125907840311429) (lf 6493884492663606050824) (lf 125907840311429) (lf 125907840311429)) (node (lf 1958118) (lf 936849888703545382) (lf 1958118) (lf 1958118)) (lf 3473791)) (node (node (lf 1400875) (lf 105561572507700) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8191020978444014092300) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153058410315186360) (lf 918839882200645643))) (node (node (node (lf 352267) (lf 8265060165114212745244) (lf 352267) (lf 352267)) (node (lf 135802102669479) (lf 9150503897146556252218) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701915) (lf 828747003898052630) (lf 69825498701915) (lf 69825498701915)) (lf 3391789)) (node (node (lf 5972959241) (lf 112163071557696) (lf 5972959241) (lf 5972959241)) (node (lf 106115557171361) (lf 1035951066443415638) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 7969732118148251156512) (lf 131407277777095) (lf 131407277777095)) (lf 3539291)) (node (node (lf 12953329821) (lf 8265006130714777223212) (lf 12953329821) (lf 12953329821)) (node (lf 14027382921) (lf 8559964864919107715080) (lf 14027382921) (lf 14027382921)) (node (lf 958547) (lf 7969930285327948841008) (lf 958547) (lf 958547)) (lf 1026906483658555403)) (node (node (lf 59926672416781) (lf 1117012562409111604) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502292496) (lf 7453178237092054122508) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 14093884496544902529118) (lf 1026940568519524363))) (node (node (node (lf 139275) (lf 9150593952646429409308) (lf 139275) (lf 139275)) (node (lf 34638576050203) (lf 918839882871832640) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332555735073) (lf 6494019608349008805910) (lf 53332555735073) (lf 53332555735073)) (lf 3424567)) (node (node (lf 120409073868947) (lf 15033172054) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1117012562812010586) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 7969930276531855818784) (lf 136904835916005) (lf 136904835916005)) (lf 3309935)) (node (node (lf 12013854883) (lf 8486484153190006341676) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476048404616) (lf 828759097586614280) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1728691) (lf 972891881070067792) (lf 1728691) (lf 1728691)) (lf 837764092583575563)) (node (node (lf 6936768500368374268044) (lf 8486340043499488362550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14497235092) (lf 7969759128750899150860) (lf 14497235092) (lf 14497235092)) (lf 3449251) (lf 136349911810076)))) (node (node (node (node (lf 1597603) (lf 1035913683047710748) (lf 1597603) (lf 1597603)) (node (lf 1450156) (lf 1116992771199778870) (lf 1450156) (lf 1450156)) (node (lf 16711950553) (lf 828744804740546580) (lf 16711950553) (lf 16711950553)) (lf 3211543)) (node (node (lf 12013707411) (lf 12885426228) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 8486529200181396406336) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 8781650060673777647638) (lf 15369789635) (lf 15369789635)) (lf 3342661)) (node (node (lf 103914654638229) (lf 819749693805723692) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543875) (lf 972867687720615972) (lf 15369543875) (lf 15369543875)) (node (lf 7315497005) (lf 8191246171619522560036) (lf 7315497005) (lf 7315497005)) (lf 3219847)) (node (node (lf 1368103) (lf 918836583665713204) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 5903624713299868942348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2039929) (lf 981884780365135883))) (node (node (node (lf 11074183301) (lf 8486340029205837201436) (lf 11074183301) (lf 11074183301)) (node (lf 11363716796102272647188) (lf 864793388808405050) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060489244826) (lf 828759098391920660) (lf 122060489244826) (lf 122060489244826)) (lf 3195173)) (node (node (lf 5838921751) (lf 126456051843126) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 8486529206778466173004) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040516) (lf 8191246166121964421146) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211601)) (node (node (lf 1826967) (lf 9150404810258172526636) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 6051198663690790535176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944145) (lf 1071957877524906022) (lf 7449944145) (lf 7449944145)) (lf 10469212171)) (node (node (lf 102815948431523) (lf 1026932871938015284) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 6272568601973985820684) (lf 6376005711) (lf 6376005711)) (lf 1040507) (lf 105561572507659))) (node (node (node (lf 42334217805837) (lf 981870486714236956) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1116994970223034426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 7305631311597431685142) (lf 69825364451415) (lf 69825364451415)) (lf 3522861)) (node (node (lf 50031738724379) (lf 125357211287616) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 125352782102614) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 828759099197227040) (lf 131407143297191) (lf 131407143297191)) (lf 3408225)) (node (node (lf 123158188531868) (lf 864785694911365164) (lf 123158188531868) (lf 123158188531868)) (node (lf 14564335813) (lf 6493974564656153624584) (lf 14564335813) (lf 14564335813)) (node (lf 974899) (lf 936853188446388286) (lf 974899) (lf 974899)) (lf 12214255627)) (node (node (lf 11068532857727317475340) (lf 1117015860944044084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 6051252709085342334988) (lf 6107619411) (lf 6107619411)) (lf 17249018049) (lf 125352782102539))) (node (node (node (lf 9961593105863934033926) (lf 1035913684658733084) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11585104749883086422042) (lf 8486421113790339317824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600452128) (lf 7305703369191469744150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440955)) (node (node (lf 18143888236557) (lf 1032278) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1117015861346893920) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 8560262115688654241824) (lf 136355080093924) (lf 136355080093924)) (lf 3457393)) (node (node (lf 8338730055520019054755) (lf 8486511174787770613804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (node (lf 958517) (lf 1044957171689521246) (lf 958517) (lf 958517)) (lf 981879282806915083)) (node (node (lf 8707709974640019669132) (lf 864791189785149494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106587207) (lf 7969786150348663422988) (lf 48934106587207) (lf 48934106587207)) (lf 3383707) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 155659) (lf 8412490002516081475612) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 9150449851752004452406) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 7453367388276404027404) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (node (lf 855787295844155546) (lf 1026926274868330560) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345441441) (lf 909828289865531414) (lf 141302345441441) (lf 141302345441441)) (lf 3350935)) (node (node (lf 51129505521685) (lf 14630764634) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 675614719150833672) (lf 14161633475) (lf 14161633475)) (node (lf 130857723248842) (lf 8191102056431446442020) (lf 130857723248842) (lf 130857723248842)) (lf 3473779)) (node (node (lf 55528894341157) (lf 837769590141796404) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 999900281473581064) (lf 13758980291) (lf 13758980291)) (lf 8121147447) (lf 102258474123275))) (node (node (node (lf 4630585349) (lf 7527091322972686172188) (lf 4630585349) (lf 4630585349)) (node (lf 3959857203) (lf 9150566945342316298294) (lf 3959857203) (lf 3959857203)) (node (lf 51133398278171) (lf 828750302298767380) (lf 51133398278171) (lf 51133398278171)) (lf 3490073)) (node (node (lf 7748434236364146507923) (lf 15301640244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1026932871938097228) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 828753601236353050) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 846764701413228684) (lf 1008900880973856812) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369609413) (lf 936845487771353136) (lf 15369609413) (lf 15369609413)) (node (lf 15906676909) (lf 8781650068370359042084) (lf 15906676909) (lf 15906676909)) (lf 3473789)) (node (node (lf 88859811120685952352403462) (lf 102263037575220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 828743704692031500) (lf 130306155323595) (lf 130306155323595)) (lf 141303956299961) (lf 864793387331960843))) (node (node (node (lf 319495) (lf 8043645193033766928412) (lf 319495) (lf 319495)) (node (lf 11437512784544503578646) (lf 9150449853951027707962) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869853) (lf 1071957876316946452) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 5972877333) (lf 12482953274) (lf 5972877333) (lf 5972877333)) (node (lf 175926222913568) (lf 1117004866230616140) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 4362346525) (lf 8412553061706957799468) (lf 4362346525) (lf 4362346525)) (node (lf 15503777987) (lf 5903633718300100444168) (lf 15503777987) (lf 15503777987)) (node (lf 7315529777) (lf 891813893100847152) (lf 7315529777) (lf 7315529777)) (lf 837755296490422283)) (node (node (lf 1417261) (lf 123151745466420) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8191029985643268849676) (lf 7449862223) (lf 7449862223)) (lf 893021) (lf 112158642372619))) (node (node (node (lf 112710479093893) (lf 8265123215508996046876) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886417590) (lf 981886981804605498) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 12550643867) (lf 119860458373196) (lf 12550643867) (lf 12550643867)) (node (lf 9445602264933595480224) (lf 8486511200076538052698) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266164902) (lf 8781442900588476366880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845)) (node (node (lf 6644097059) (lf 9150503889449974857772) (lf 6644097059) (lf 6644097059)) (node (lf 15637979273) (lf 6272631650169745866760) (lf 15637979273) (lf 15637979273)) (node (lf 679987) (lf 999906881764573252) (lf 679987) (lf 679987)) (lf 15301640203)) (node (node (lf 95119232770189) (lf 126452293746740) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 828753600296828940) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 105563585773596)))) (node (node (node (node (lf 548899) (lf 819740897712701468) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 8265060179407863906358) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 8781541968785162420236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326221)) (node (node (lf 5436219409) (lf 123156845821996) (lf 5436219409) (lf 5436219409)) (node (lf 12685107373) (lf 8486484164185122619456) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909216) (lf 1071957876451164182) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473729)) (node (node (lf 10478164982626875817996) (lf 15033417824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505150531) (lf 972859991139221526) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857051963562) (lf 7969786163542802956324) (lf 130857051963562) (lf 130857051963562)) (lf 3408249)) (node (node (lf 125905692565667) (lf 981884780365135924) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8560226073697495678984) (lf 1679437) (lf 1679437)) (lf 7986798679) (lf 119852807651339))) (node (node (node (lf 9463472261) (lf 9150404801462079504412) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 1008906380545622070) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961242) (lf 6125057704176870785044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 3557007381) (lf 102266795671606) (lf 3557007381) (lf 3557007381)) (node (lf 11732696719620923899950) (lf 8265123241897275113548) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 57731139018789) (lf 7674611231267590848538) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)) (node (node (lf 1319063) (lf 6863008545114027376684) (lf 1319063) (lf 1319063)) (node (lf 15369543813) (lf 5534653800828964536328) (lf 15369543813) (lf 15369543813)) (node (lf 8523735119) (lf 882806693175001126) (lf 8523735119) (lf 8523735119)) (lf 3383707)) (node (node (lf 126456052375714) (lf 1026926274868150324) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323533) (lf 7453151215494289850380) (lf 130306155323533) (lf 130306155323533)) (lf 141303956054201) (lf 1026922976333217803))) (node (node (node (lf 1122436) (lf 9150449837458353291292) (lf 1122436) (lf 1122436)) (node (lf 101717107957911) (lf 8265060181606887161914) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406604316) (lf 8560262109091584475156) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3260715)) (node (node (lf 2214764553) (lf 126456320278586) (lf 2214764553) (lf 2214764553)) (node (lf 141300197744825) (lf 1117012562409111638) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 7305649331493499338784) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)) (node (node (lf 4362346513) (lf 7527136367765052981292) (lf 4362346513) (lf 4362346513)) (node (lf 13356277897) (lf 7305586267904576503816) (lf 13356277897) (lf 13356277897)) (node (lf 1657385143260282928) (lf 1044936280431722544) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 981870486713761803)) (node (node (lf 59926403964965) (lf 1008926169741606964) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223437) (lf 828747003226963980) (lf 6510223437) (lf 6510223437)) (lf 1941693) (lf 8456421387))) (node (node (node (lf 112160656171140) (lf 981870489130188828) (lf 112160656171140) (lf 112160656171140)) (node (lf 136352328261814) (lf 1026922978078392378) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 828753600967917590) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 120409073885339) (lf 136353133035596) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 9150612001129799385178) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 972878685319921696) (lf 66527500755045) (lf 66527500755045)) (lf 3359079)) (node (node (lf 12013838499) (lf 94566456410156) (lf 12013838499) (lf 12013838499)) (node (lf 15638143113) (lf 8191093033839028895752) (lf 15638143113) (lf 15638143113)) (node (lf 2023603) (lf 1044943977549987910) (lf 2023603) (lf 2023603)) (lf 94561490010123)) (node (node (lf 130304007577741) (lf 8043618185729653817398) (lf 130304007577741) (lf 130304007577741)) (node (lf 14161584277) (lf 7010528436916257636364) (lf 14161584277) (lf 14161584277)) (lf 3293443) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 981870486713958428) (lf 1597573) (lf 1597573)) (node (lf 4362477585) (lf 981884780365398070) (lf 4362477585) (lf 4362477585)) (node (lf 8120901719) (lf 8781559983183671934988) (lf 8120901719) (lf 8120901719)) (lf 3260687)) (node (node (lf 3422773267) (lf 11543756844) (lf 3422773267) (lf 3422773267)) (node (lf 12684992669) (lf 8486511185782886891584) (lf 12684992669) (lf 12684992669)) (node (lf 6778806339) (lf 8191327228716233981974) (lf 6778806339) (lf 6778806339)) (lf 3178821)) (node (node (lf 88521223397517) (lf 136354877866086) (lf 88521223397517) (lf 88521223397517)) (node (lf 1459221259950268420) (lf 936836691275677728) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 892973) (lf 972878685588357156) (lf 892973) (lf 892973)) (lf 3506553)) (node (node (lf 125355399856260) (lf 1116992771199516724) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 8781650052977196253192) (lf 59928820162629) (lf 59928820162629)) (lf 16712130743) (lf 8456142859))) (node (node (node (lf 10000375941) (lf 8043618171436002656284) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 1035927978309894198) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 7969732111551181389844) (lf 122610245066955) (lf 122610245066955)) (lf 3522845)) (node (node (lf 85771907383428) (lf 119858981978166) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575607) (lf 8412724216084984234060) (lf 12953575607) (lf 12953575607)) (node (lf 107598678076771388835266596) (lf 972878684917268506) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539277)) (node (node (lf 1564827) (lf 8264961094718503436332) (lf 1564827) (lf 1564827)) (node (lf 15369543813) (lf 7453115184498247565320) (lf 15369543813) (lf 15369543813)) (node (lf 7449976937) (lf 972878685722574886) (lf 7449976937) (lf 7449976937)) (lf 3506559)) (node (node (lf 90067113590792198824411146) (lf 112155958018100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 8559955859918876213260) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153058410315055288) (lf 105558888153099))) (node (node (node (lf 614411) (lf 8412634117704157593628) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 918836587021303866) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 6051252714582900473878) (lf 69825498701911) (lf 69825498701911)) (lf 3440941)) (node (node (lf 1261056276323024916) (lf 12885606464) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115557105825) (lf 1117015860944044118) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 8191093047033168429088) (lf 131407277777063) (lf 131407277777063)) (lf 3178845)) (node (node (lf 15100813469) (lf 8412580083304722071596) (lf 15100813469) (lf 15100813469)) (node (lf 15638143175) (lf 828747002958528520) (lf 15638143175) (lf 15638143175)) (node (lf 958515) (lf 8191327243009885143088) (lf 958515) (lf 958515)) (lf 85770362912779)) (node (node (lf 59926403915789) (lf 119855223881780) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 8191048000041778364428) (lf 15101206733) (lf 15101206733)) (lf 14093884496544902529086) (lf 119855223881739))) (node (node (node (lf 385041) (lf 1008892086894460956) (lf 385041) (lf 385041)) (node (lf 11585104751532957909034) (lf 8043699256020504772672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287299617) (lf 828755799991205910) (lf 53332287299617) (lf 53332287299617)) (lf 3522871)) (node (node (lf 981886983818403986) (lf 15301640278) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6644392003) (lf 9150612004428334268512) (lf 6644392003) (lf 6644392003)) (node (lf 15638257893) (lf 8560226086891635212320) (lf 15638257893) (lf 15638257893)) (lf 3375473)) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874094915720) (lf 7674638242969750470664) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 135255098540210) (lf 999917876880851032) (lf 135255098540210) (lf 135255098540210)) (lf 864785690750451723)) (node (node (lf 8707709976289488486564) (lf 9150422830154240180278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118761350267028) (lf 8191120057635816423436) (lf 118761350267028) (lf 118761350267028)) (lf 3482023) (lf 10470015004)))) (node (node (node (node (lf 106663500726404) (lf 1116978477548339228) (lf 106663500726404) (lf 106663500726404)) (node (lf 1573041) (lf 100064014549046) (lf 1573041) (lf 1573041)) (node (lf 2040025) (lf 7674521155976508391444) (lf 2040025) (lf 2040025)) (lf 3227927)) (node (node (lf 14161191059) (lf 13690830900) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 1026926276613275712) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 6051252716781923729434) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 103914654638221) (lf 837764092583641132) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931139) (lf 1044925281758674980) (lf 13758931139) (lf 13758931139)) (node (lf 1941733) (lf 7969930278730879074340) (lf 1941733) (lf 1941733)) (lf 3375485)) (node (node (lf 10846928735012479320070) (lf 981886979388424244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947084) (lf 6051198665889813790732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13872496543863466164312) (lf 1008906378532012043))) (node (node (node (lf 13221666949) (lf 9150422815860589019164) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461588500) (lf 8043645209526441345082) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489179290) (lf 855785094202769428) (lf 122060489179290) (lf 122060489179290)) (lf 3162407)) (node (node (lf 10256777044238822162438) (lf 136351656640566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356162593) (lf 9150611993433217990732) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040484) (lf 7674755346455666966554) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244369)) (node (node (lf 1827007) (lf 819749698637578284) (lf 1827007) (lf 1827007)) (node (lf 12027736546106338197510) (lf 828743704423596040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944113) (lf 7969930279830390702118) (lf 7449944113) (lf 7449944113)) (lf 774704900767711243)) (node (node (lf 11611234467) (lf 1035940071326974004) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 6493929530858903093260) (lf 7449747535) (lf 7449747535)) (lf 1007707) (lf 112155958018059))) (node (node (node (lf 80999653353768227677749252) (lf 1008892084881113116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 102263037804602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 7674566193072293806102) (lf 69825364451407) (lf 69825364451407)) (lf 3178801)) (node (node (lf 10404368996933625331722) (lf 126456722931776) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 141300197630113) (lf 1117019159478976598) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 7674638256163890004000) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993)) (node (node (lf 1335331) (lf 918828887755554860) (lf 1335331) (lf 1335331)) (node (lf 15638077637) (lf 828750301493461000) (lf 15638077637) (lf 15638077637)) (node (lf 1007715) (lf 972881985465417790) (lf 1007715) (lf 1007715)) (lf 12482723851)) (node (node (lf 11068532859376786243596) (lf 123153758814260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107586627) (lf 6272631652368769122316) (lf 6107586627) (lf 6107586627)) (lf 17248821441) (lf 94568469331996))) (node (node (node (lf 1140957193) (lf 1116978477951549468) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124557991190806554) (lf 9150503900445091135552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944727638820388896) (lf 7969786155846221561878) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506491)) (node (node (lf 51129505521691) (lf 123159932829786) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235326147) (lf 9150621013826612281444) (lf 15235326147) (lf 15235326147)) (node (lf 15906463915) (lf 8560289137286418513952) (lf 15906463915) (lf 15906463915)) (lf 3482023)) (node (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 43435877294147) (lf 855785093397463048) (lf 43435877294147) (lf 43435877294147)) (node (lf 2023543) (lf 1071978769453793374) (lf 2023543) (lf 2023543)) (lf 1008900880973791243)) (node (node (lf 8707709976289488437388) (lf 8043645207327418089526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 999900281742016524) (lf 52232775721031) (lf 52232775721031)) (lf 3178761) (lf 7084324429206577840156))))))
set_option maxRecDepth 524288 in
private def p27729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16962bc85a48baf16f42eb44b98af612e2258c57b096112ce2bd84b28d8b1c4c36246758e2619d2374c7130dd11b8e39187068d631c8c35846558e461952317c7230c5d17a638585e88d531c6c74445e38e36178a34ac71b0d511a4e34a86928d031a54340466f8d2a19ba32ec6950cb918de34a86368dc31b8c37046d38dc61b4a363c6e30d8d1ad637186b48c6b1b8c31a43c98dfe0f22377c6ff0de11ace37f86b28dd71bfc37545ef8e5e17ba34ec72f0ddd1a1e343869c8db31b6437a46398de618e22f3c71d0bcd1a6638e86988c7b1c7431e45c98e561722384c7290b911c1e39085c88e071c9c2e446d78e4a17222b4c7090ad11ae638385688bdf1c0c2b4444f8dae113a1e4c6b9079100462f780108bdb17b400845e98bd200422f3c5e70021178e2f180109c57011c7154e598afa396273cc5bf1cf117662de85d89c37165470d4ea18a4a174274fc49d06153a76253801e8cb31bfc32c4e41840a022c15f82188c9739043254e858bbe39be1498d9e8c5714a41d8445b88ba116c74282b085d339bc31542e185d217341704e6b88ae25a2323c0111cd6191a30bc09b003d01f630b807c9d3700bc0274e998066013a74bc015009d3a5641182a310653a4e35d85fe9d231c0434a8693058d3a3e31486a08c2701f435586128c37186c03e4e2b840e38aa355c71d0d551846021807d0c221c6c2ff804d0006066a746c053012a090c30f4e8b8046018a30ac07d0c2a180c0264e898c2201f2549c5d3057e10a4549419b8336068234fc69f0e361a5c1884e859d0a01f2382c7230e0a15a2743c29f115d0abe2e982af057a087a30dc61b03493a1630b86858de61a12719c01100fa38cc2f346518db21942741c1970d4f05b40fd469b8d0e1a9a18bc70b0d360c5a2f9c5f300f93a0601c81e71cff05b40c94e7d8c2601f273dce6d058d06de13a81b69cf3110c1ee8453085d39de2298af89ceb01540db4e5f8af2397a739c29f058139c6398867b8e4619ea737c6f30c9d1b0636086870c1d183632886d90c1939b6388868c9cd71b642f74e698b42399e2e4870f0e461c82732c3310985398e04c80c09cc31b7c23d4e5f8b02168272ec7310d9b1c8c36647118e261c4230cc61900f9396e2be82270475380616086799c0219e22ecc58b08ae176272cc2270471395e2778da49cab08ac15382788e5b1cbc3968e129ca315f41138e509ca706e403e8e330c95190e38586428c071c2c301461f808a01f430f80be9ca308e46f982789c9f1cbc33c4e4d8afa08e470885a08c131c743044e4b8bfa1762724cd930dc938be2b48e2f0dc90d1602a804702ca0d140dc8e3d8c8218fe38e864a8c3738f432145f38c221c6c30345f1805e01b22f2c6a700fa17cc30d40058c7e191c2f285f10bfe1a940024e478c2a01f2002c00500991a8e38586a29c8b191c36c86a4868b05940d042f585ea10241a24e4380be08643048e418e3a198271fc031009d187e30f8e3d8e161852002c005067d38ee08d8e289c731bcc3154e3786ce0dbc1f94e319c6218fa71ac71b0c7d18a638e86288d771c6c34f45eb8776012403e86110c2a17942f586bb0d460f54229833c9c671c7430946218c421bcc3224e318e3617fa717c72f0e0538b62f886468337191c03e85f10c3106560ca8015033538ae0b2819e8cbf086403e865f0e361842714c03700d9389e0b581aa8dfb05ac0d645f78bee1bf24b7c58512dd38962c085d71c4736542cf4e21802e00740c94e1f8bae17f639685fd0e3f1c7c2e44e1d86560fca6cbc3cb076119de2c08d968bf717ec33b4df39be619e20bbc17502ee15da70dc41f1c3313e42d94e178896052423d4e1581ba0432709c5811be937a66f486789c231c3c333c7230ccd383e1f08e0d864a0fca2fac7110bea382e34682c09c1308441604e0787c20fd26fcc5c908fa37e43904e058b2e177413285b69c0736f400f4e018bfa1a226ffc58d0bb137f60a882c29bf71a24338c72f0ce137e639186dc9bef05341614df58b7a1762334c669058617d43464df38e5e19926f8c23b1b7f17246df86688b4715e42d146cb817a091a313c6cb0e5e18b22fcc5f90c4d37be36986e30cfd37b639786ca9bd71b2c6f4c72f0e19379e0ad84909bcb17d433a82468d871cbc3614de38c62378638986689bbf164c20a8217817a10320a7c217029e0b1a6eec52506620ec26edc41d0bb616ca6ecc52107120ec26ebc5bd0baa152c396872f0ded37562cf8dd388f21b7e38887130dbd37462c682a30489373e0b7816d05113736180838c9b97026405b4dc98bb616ea6e3c0b70032065a6e2c28f0511370e14985d09b8317243748dbf8e261c926dec16f02e215da6ddc5950b7136e622a847c9b6f10842dd4db585b2087a244c4890ba136ce17d83a5071936c62e482c10e421c8c3454daf8b0e10642d14dad852e17426d5c2950ba136a621685c90d961cbc38f4da782e607126d2c5790b4212cc6d1c70f0dcf1c8c3734da18b92196437f87269b3f14a42e84d9d8aea15b409a813704b9366e01f812a9b33110c2174d978b42175c6cac70d1b271cbc3964d918af2161420b85a29b1f15e42c385a29b1b0f8c1f2801e9b17145c10a85529b131704115829d04ed06ce0b981b29b0f110c2df845307ba10b21cec51508920e720ecc2150a2e07622cfc5790b3d) (ReplayFast.packedGroup 6 0x38a184c3090aed400e10381a6a0030fc41bc4fff866e00f42614ffd82a23c142d24f6f851a3dba7fdc70f0dce12c2313c627021d3fe62c1859e9b87177c6e1437786920dda7fbc41f1c193fd62c0859e9fe7173c7f8c127024a00dc0384fef87120ed27ebc4991fad3fb628e805d0e061acc1d14feb9bc21ba47a0823a9fd3110c22a842c9fcf1124130839c9fcb0a5c294806b03f53f8e18e832f003d3f8615182c29fbf08442a64dbf8afa36fa7eec6e90df53f6e2ee85b49d9b3b340264fd98d8610327ebc4f709793f567bf847a9fa70f5c2484fd19b26175a7e7c1871cb13f3629585d69f971c3c3338e5a9f9308ec33787190b453f1e20d83f29f8b12cc7e1c6eb0cd53f0611280af04753efe112823a9f7b15e415386769b7f36fc72c4fbb8e1e199c72c46cb8b261b2a7dcc7370dc211f27dbc7030bee152a7dac7030dd612c27d3c2471f4e16827d9c7030bee153a7d8c5c10dc53ea62c38fa89bcb37943994faf8a2a1c227d6cfa7048d3eae3378f9e9f53091c2d18fa78bf61c627d2c2271be13e8e2df86e29f431b9c371855f09653e7e38c85a09f3b179419e4f9b82e606b20ebc03b00e105ee2be86670dc6075c11f417982f205ec2bb4f998d9a1b7423d421b85b2086a7cbc4cf06853e561058e469f2700dc0f180709f2316242eb41e183c23e3e0b681c49ecb144c7b2472d8e5a1c326d1c4f30972368c2d04f8d842a36c27c5c54d1f1317dc38a4f87976603345cc4f859cba10ba7c1c5db04ce16da7c0c42907013dfe37087089efb37347bdc5210a113de60488095173539d625185990aed192e10082190c9639d27bbc29b1eeb06d41414f7383de01c27b8cde10d193dbe159822d05053db61538d8f1b2a37d27b5c06b02553da64558f6789e6229a7b2c49509653d8e34e86e49ec311ec7afc6e10e6d3d762ee85d09eb70c941fd4f598a261c7a7abc57109793d560e08bcc9ea70f841f94f51883a381a7a7c5270ba13d3614b8f4b8a4617427a4c57d0e053d1e38185f70aa53d16112866f04713d0e221847a9e8315942584f3f88360fd279ec45d08693cee1f083f89e730a7c13d4f378a2a1b5a79ac32b07f53cce11282a3048d3cc633e8de11cb53cbe0e08dc49e5b114421e4f2b8936141a172c15b05c93ca61c4843a9e4f1b7423c4f25861a0fca791c0ef08793c8629e85d49e3f11542184f1d8e2e168a78dc56704f93c662c085a29e2f1a6435e4f158e1e168a789c15108fd3c461e78515073d3c3e05a83f89e1b127c24e801e9dcb112c7724f0b87c210ea784c0ef1e0f0f8421e4f059cda0b0a781c21503b53c0614785d09dff1adc32e81dc9dfb106c70e4efb85360b0a77cc1c10a113bde36984329deb17242ac85a29de71c7c1138e4f04f93bc614685d09ddf399c2cf4eed83820a0a368c6b30da13bae113827c9dcf015c0288ee69dd3399c2d14ee7879e0e7a772c05300a23b8e0a6810e9dc339e43678edf8e22168a13fc22b054e09fa76ec0470d4a1a8c7168e470012068276dc01303251ae626986ef0d713b6601d806e856309d41584ed7807a065a76ac33f1d273a4c0264ed3804e021c0264ed18942141a75dc5290769018e041802b0732018a74ec51f1d75136e2548e9c89b3136426d85769d9f0f8422043059c7607bc7224303860a0c0c2bb41ed9c76046c0f781ec9d9b38c40d0448980760fea0f6c1ed09120574722c2df05ae17421d7c1ef075d068e72281a29d97006405b42d385a61742764c5210a193b1e2908daa9d8b126c25e4ec388861b5a760c495096d0b46168821e9d7f14d4250850c9d7b0bbc19e4ebb89361432722ce450685371e0e68dc69d73089c13b4eb78732018275ac2390cce1a2c1604eb389aa0d220f8c1f303e21742167c2cf04e13ac616785d09d5f1a641c783128c8306843208ead8d320c52755c409017d3aa66e781929d4f0be41a44ea5889a3662751c5d10a4a06520cccdbd033138ae7188e2a9d1b17bc3324e8b833e3a26120826685e70bcc2584e5589963946177833e875f0ebc03841f98a4607da0fac1f90b9e07d20b8c19302e21432725c5130dc5390e29085d08ad31b1c2b444bb89760652712c3ad00e137fe29181fa9b8f00a40b1805f0c1a06e26ccc5c905ff1a4c16142fd85fe0bf42bb472f8e121b8423c472b84061ca6040802903a21c92130c6b50e11096612c856f04c11c9e0d28e45067d17ae02985ea8e4b0144721419b808e066a30dc0470c351c8e2de8e4a800b012400241b780aa06da390c08907a91c761058e8c85eb0f0417a46778b7a19da38dc03d1b8d1c4e0288e8a868b081c1a2470b8b823942383c5c11ca91bfe01e81928deb16f471246f38b7a37fa026c043009910d62df8434886316fc218442d8b7e10b225ac57b096912de2bd84b6833f011c0cf406380a2018a0dcc0550371037e02980de81c7014c071434180920d0219fc049067d017e028805e8707015c1c1433d80920cf21a1c0490685038602980e08347011c0d141a7808e069a0d0c0470341069602381a4817f011405f438180ae0e02030c05100c10e761e7839c847b15f411e423b8afa08ea11fc57d047d08e62be8238837701540dd45a18af216822eac5bd0ba909de2e08276886716fc219442f8b7e10ba378c5bf1b3109fe2e0827e84fb170413e427b8b8209ea13cc5c104f1)) (q (ReplayFast.packedGroup 6 0x36840ee512b807201ba893c225224d08f67e1823ca1db0a8c87642c58c6e1a4c0a6828f1b8a0a0c06d829b1dc60b1402c821103f544a62c28a889c2338442cf512782fe08e2892c4ef0b41448e28c8ffaa24315f4774511f86e200d41bc42ff85fe1ce288ec22d05720a0a88dcdc5223304dc1414dc19b8212ca821c2252085445e87085a2a22b36341f983f522270bec888c0b3003d443e2c5845d0e4544367af84789623007c05b8b108c2f0fcc1fa82fb0c2d442e22b8acaa2130ccc7874edf8b023b7a883c2931eb9441604d80b6a20715e42bd89e2a2030a7462350ff8546311a81cc585207141e683c82c69e4f1b3479350fd81b63baa874c51321d143ee054823aa1f3176c2e84e7b9cf6168a87bc567047143d62c682a30bad3e962e0857d1f4937a614f8e5f1bd23ae2879ce5b1c22397a878c4f1204a432e86587329ff313c47fc50ef864e3f5a37ac52d09e21bd2876c6691f7d43ae279854ca18b16f486250e989e6399a826c6e30dae1c3c6f0904d0b41439e0a68112a1cb125427685131f6941a627a9068a04b162481250e39bc208fa870c4e70e1d2b5622e8ad4a1bf3dc416350dd9bda1b6a86dc017032d436609682e6a1af13cc6d246df8dbe16926f9ceeb1be63962396c72d0b4543562c289cca1a713e427050d180820eda867c329076d43363378fbe988f3c146c74335866a31160c884c2987f30fc62385d31889432e3888e5ea193378411d4f918a5a3e42863c17f047d4316371870f1cbd42de2788413216d430e14f870aa18316f4371870f1fe942fe28985c8a17b05340864e719ce2175a85dc52d1f793bce2e08ef2a17316f42c08ee89ccf399c2d250b78a5a115c71150a38b02161c4cc503988263ba27fec4ed20713fb62268fec9edb10647fe47258b1a3db2040c0810e4917961e185e49ff713bc7fd44d18b1213427cac0471f290ac610482b0a10b148c8424f97878a3e5a75bc0831d6d3cf61ee8f3c9e3f110c78f4ee78a2a3b9a0dbc209036d0bd602482f48cef15e433b4db9888636e21c0c3b907013d962768f649e570a8c379471380fe1c4a6dbc5db1b6d36be2bc8dae9dff147c7954b13888611243e04b1185f60fe2584c43d0aea0a2235bc05300aa3baa32dc3cf08f110e635b875b216e16fc32d875b0d6e42dc58885c10b7a148c851838f00ae014421c8b1300e62c2232dc51f0a46144402880550efa1f540c38eff0cb542de3ad857d0a2209843ad86b70cb7015c028851121460e7c1e58ee70cb6172c20d81330921043e0a3810ea16702a41fc4b1381de1ec2588c05300ae015458984ff162142be2de87028d6f1d6c85185cb0a22015c02890af0d6e42ca85ac5bd0b7e1f5a859c39f079642a2857c65b0a22428c77386b78d661adc32e90aea16315f42e08702a15f15f428887030b7a148c28f805100aa1e0c3ee90ab830e07723bfc5230a3e1e0232dd0a30a22015c02880550a46147c3bf87d9030e077432b86530cb637846f686b507420c3485583f9215b02a411f50ab80a6015c1ed83e108661f4a854c41b0915429e38885a0a147147c85150a59b42076a851d0a30a421f12851d0a50a46428a852c51100aa01440c381dd0cae378432e857d047215842e450a38a421de2850c22d04b5427e2e5909d87e615b42db509b88363d4a84cc0190026065a84bc38d1d39425628984b0a127126c28f84bea123154c7c485a48683021c001400585de0d02001c0030009400e0b29002960b163c2c2858b1609423e0b0820b033d38562238e14a11b15dc17e908b894a007a711c5811c4617521c0c2f107220e02844c521094e0e1c28350878fbe1fc40c387e0a10b07040fb4f17807601b234fc39900560eec1778f170d3e3af278bc3990056020c20a83111e2e0f52841c053012a38ca2f2c05300920ffc2f28ebca10314642584ffb8b0612547fd85a0a0ff144c2a5507d8baa36542d1501382c2404a83dc2d304e13dfe7bf847ea0f31b84348507781520fea83ac56d0aea098a839c215058d047e08f85d09e3b161420586c71e3941c61868f3aa0df15b41fa506d897a41ae2b883f8a0d3126425e50678e2a1692832c6ab07050b4e16d82d2a0c705840cf44d18a5a1342830c52d05463e4282fc66f047d41762c285a2a0b71684708823aa0b305940cd50578a36061c11f90559f8612e2829c72d1cbd198631e8660a0a33eac7df504f81de08b4142504d8aba08ea825c4950961139e333823e89c7139c2b584e2a09316042ea50478712141a822c52900d60eda709c29f1c25410e38790418cce08e27e5cfcb0b4940fe0c3851b09713b563348e5a8007003c0018ed4a03b0a4480e503d88861c8a81dc5131fa93f6e2cb82651fb53ad61128eb4a0733d9481bcfc3047140d61778310a0670a6c131503198d62db40648cd4a05f16fc717502d8b2a3862815cb8501962d32613c0c31699188631080c9019e3072310cc27018a316a05fc1a70c4202fa814c0c919e1409e5c38c8d018a3112812c52d0ba9408e15186f320430b0480fc6930e713dae14b8f6aa03b03bc0925019a032377a80dc28d05cd406636186daa02f013c00a81aaa02b140c28284dea027080c0cd4005800a06826fdcdfb058540462b8857502f9403e116900d851e0a121fbc017003a36341fb500b8756402617d838ca00f0a442e850058852) (ReplayFast.packedGroup 6 0x27404f8576a47b160491e52638462096a930cfbb1cbd497e14f8f90a4bb17840f84f47888a443a592cb251e8d496e2c288fca3df0fa421e51718b42397c8b84b098b42397c8f745ab852e0704584925d24a2126c29181c10a1a496c1c6830705f612f414b85d10bc216ac1f9525da4b6148c24d81c10a1a0e3417d83071f8d496e92881c124b3087c7f2525787ba10ca865d0cb20914956291859d0bc23c02928c1c1052e0ad49284b0981de2c24929c13f050d49460738286a49f148c6e14fc5830e3f12926c4f3054619da82ad0550471447e88f804ea33b061c8ce524b9a9635d42a08d7aa4930f8c923c31f07e549162c48ade881b162c206421788ba085a921c4511e5549062cc84e0a47f0a8c160421787ba085a87bc66f21ed483e907871ea47b162c2c68a1ca477407c2eb46ab8d561af270cc5950bb6108470c4f858b1611741ee8f850ba948e62ed84211fa548de7178f6495a7105c5695037844a40dc8d8508b81520fd281cc57920713dde7bb82c0a06f104481b83f49f530a6c7d45037815237c2819d0370965128e251908a881b1b0c6c983dd08ba10346fa80b9206548d618f83f88dd3146c3745233a44e39e2918c42323d11cb62c0872ca0cf419c2594edf8bb23b7c3994fd99fb21c3223ac2151b1611d416346e98af6061c36b84b78dd2378411f82390152159425b83f89dc3104c77051f582a23662360c6c107a943a627991f48d2b1a5430350678dd6419a78ac5871e293f462bd90e88def3f4437b522f91d2111447f522d80ce04aa915c6e91ec948a60c38896a44f036c0924f619ec237d27ccc443082a3e646c34f7f879e3dfa912c6e324471a2c83944b7861a12da910c69320e539ae22a8e6aa1c7061c87181dca14b08548524e919d22154a90fcfdd0aa53dc67b8823a8c4b199c3124efb82a23bea90ec0ef1d9d486e1128ffca3430f7422991a11cf10c0e1818348a43312f40208192a42f168c6ca85d6a42b17dc3474ee18b0a3b82051c0a30181406680c8478a33f467c6c34d9786fa365a909cd931f9942e62bc90b8a423085446c4f2788863c9c2164fb3842a3eca907cded085d48360a88fd4a417115c81252099dea481e01d8128a40b0f742298ddea40709441415201842a15328ffc88f042a236a8fec6e30e6217527fcd1bf1f123fe28fdc3cb08a211e28fcc2251be1130624c84c0a3ef08941234dd39ba6168a77ac07102513ba677a866f047215842ae8ee8a3eb08542fa51f38b1a175a8f8c2250b0e09128f7c58313cd47b68eb8282a37b17848de51eb8b02161c2c18a369eaf0fcc2e58f56a3d3479c4eb84531399479e22b84551389479620c8417138d478e148828523c304c40924e678af2399a8efc449088626e28eed1d70509476e20a896ca3b3105456751d7846608d400f465b8892196a8eac5a323a7161c2c289fc9be315f46f84ef58e323bd28e8c449088628328e7c3cf08921cba8e6c4f50b71443622b8413221a41228e5c52d1bad472620883faa1f70f6c2b390faa38f088c11c43eb8ada0fac2d95021a042175a6c8c7191b2147161ed83f2a387117482451c19f16397a863c0a9218d46fe29684f10a953dd61168f74a1df149487751bd8a4a401a8ddd0f5054640828dcc4570826388a87dd0fb07f146de5108445141d41068208730a36b036c21950e3a1c6195a8d9c1d90cb21a3c16051b18b0e44828d7c6e3235b1a2c16351ab829a4654089439f879e01741cf51a988ae385a8d3c1d1047d46960c384f30b0246728d1c1491fa9468636786c51bbd467e36286cea19343242ac85611f91467672f919b9b4a1c3c2b29040a06f157481b519981521044870d0e10b49465e0a4810ca32b15f431886371bc217248c9c561047542f622590bca323146c7fd51858a3646128c7c3dd0859442e22a910a956311242218ab0a31b0a8c2ec518b830e223a8c4c0af028e43b28c3cd8715c546160c38f44a30716642528576a303061c44a517f88ba115456b517da2fa2ba42238874a2fb110c225886ca2f726ec22289cea19f019c8675179a2f2206422389cea2f3110c2258816a19315e486451778af23ba253bca7714f211145454a778886112453b51298b0244a2568c58115a145d60c3888c95a31614568517388861fb28b8c5830b0a2b82856c66721592126423844310913bbe2bc8eeea2df15cc141516d889221ca864d1210dae1574864516b8b02160c5624fc59f8a08fa8b2c41122c945a68b48859089221d28b4c44d08962ae28b3c08b20252aee55d84490896215a8b2c0a91c0d458e22687ee95772adc226887090b7216c55d844d10ed216e224844b10b5458657c84491581457e0a68fe0a2bb45744dd844d10314576224844b1029456e4de844d103545661f09157808200f41fc4f458afa3d128aac22d0b2e15da2fac5f50b413fd66e98ff49d6b0a8c75a51538a361b8a8a8c187110d453e33791489e2b08943828f14a29b1174569514b9b0e27328a4c55d0471451e38780af09cd451611290870471450e22b85d4a2831a743864e57892a160c72b513f844a16442f7513d8b062652704c29b1c1144ee7e1823ea087410c6c751398b2215ec2778e68a24b160c89251378a5643d289ac1872267089411c4309860e0c2282fd05f0b9144c602e83a09e8b3d142e4512f851a08b41598284a25b))) (q (q (ReplayFast.packedGroup 6 0x4d2e1e7847e821b051c38486350219432605790c89e6b106c79a53498b02387a9a3c579235d40ae8158f2aa00b37bc2194f8d8a2e3e32040c02301013dc61138f70966b149c6e14b339666401459881c9166940160e581cd16d13a3e5cf84af17552dce153872296cf0a3414342f585ea3a3c8024b3396662d9c0e88b72a68b107c7ad53438a4a12f2835c33120d6469a9a0c3e7263121364288f9110994cfe14781e3267b04dc1444aeb90de112c57548499092112c2238a8a907311242268838a677006c0e082351d3a371407a838c988b149c19b8c44a6730704147933780de07f291dc49f031e469a114c29f24764a12056c229015a08ea99ac44b0dc543ae28990eaa667114479453318a3240ca7d5c5871f5644ca997d18b1211368e2898da2a65b159411c532b81de44ba994c51320654c5e28d93169db3056c2474e2f83823dba35dce2f09611a5e35d8696875b0eb476c5327892a3ed2992c13f091d4c8e2c38f04a6430a9c6f2531f8a464c762508508a637027400f5319888204e421d5317830e40ca98ac1bd1b893f3e6f08fcea62705fc6d2531189324c3e292833109794c362df86d6a617149c25f4bf586620fca4acc13917e90b3e2d782ce8cc325747c889588433021c1008163004a072410c866103154c262e78126a33b160428d919ca09311548244dd58b0a114c6ea402f805e01c2983c03f07e54c16153822b04ed4c0e0e08139050d131629284c4a603026c04f843c9ce313b4550c52d0b12375a522c56d1ce11c9e265820b0e4d28165508a45054e2812967c07f009938066c4829d1c0140ae80f8fe09f1318e448984ed122d2de648991811155198e7c485528c7313cc278891082a7054c31c866296db40ac06a80c919152d2e5a580d5019231fa5a5cb6d16952d265a480d5259d2db60658b7896932db40658b48a5ff06c40d6825502ed4bf66de8ed6a5f70a5409352f982f2071297bc22b04f14bd629b907ca07f106c248468780aa014c5e6464b82c60724325423d847a40fa307c6870c1d4bce14b92f18a4643e2439c87302a22132977c5db09214bb60b981aa9dbb0c041a4400b9dba0cfc005800f033521160a8814910894b4e28f92d28a670f1c29952eb808a011c124519b8712110222cc52f08b21752819d19b0ab640ca8cdd19b0b413d0e2298f429e2b15f478a4edf88263b7a974c52d09e23ef28d2c51723494b9e2908f5ca5cb36341f9407d88c201f2971c6ef0e694b861c5843aa5bf111c37152dd8af2113486252db811e0ef432f52d987520f62790c6dd0e623c8423c434184060d026f2c58d1bca1bca96bc521200d18560218614a5ab0eec2018ebc9efb0c047be84a106914b4e24d8508a5a30f3c6fc52cf819231aa966c32b0a4e3f5a965c4a11df14b262c58de50bb13f9e28a8fe6a58f407c94252c588921b8a814cc8d20522e1a6b1cd63099e356a961c29105094b061be8506a57f037473c52bd844e09e295dc4191f913e267c485a0a57303140618b648bdf170411385eea56f199c2e0822721f617ba95ac36307f14ace115829d04893bb61478eeca563149c83584c2a55f3be40e0916e9df3148c77c52ad86563f5a847c4dd0359191e0b08647211d46b60358eba866b14a419a51a78a4a3992842c28f21093fbe2908fee9dcf11247734a678b7a299a881c57d22050abe10782aea07715ec81d50df82f6469a0ead0df1cb505ee2e181d502f646b28d3c6e30dae1a2c6f091a7058d454e2bd91529ebf11e47af8df49f4315ec7d052ab888a1b5a954c41b091d3856295907e9bc738546f18e5a9e0b3c142d052a7861a3f1a952c2271f9302bc7e44f719ee24a12951c14d089611ea621cc43170a031464552a188aa1bca94fc5091b4e13a28efc227053e19a28bdd1df22f54a7624e832309794a6e0388122960b160458252998b32139293fd1d724fd499e2cc8d8d24cd4a5e2249038a52b04c409b8126a4ff49fc00f5287a50e2a8a949c13102454a4600f80eb23b9476e2288df4984f476c4bf46218c422d7c6138b3ea51f089c93c528d83920b02945c5c1134d299e2df85c114cd350619183e307f1342e0da8eb897fb17340954bf5827e0a125f1cbe31a822ff40e68d0e97c72f8c0e481d117e92f8e5f181cb1a154a26151829f125d49e614f8278a3df03b48f75245893612fc93c9219808212f275bc02b1d6d43062b9816f24313b6e00c8eda985715e48604b43a48a30ac5a180c9184149165b18b53019e31825b1c0c3018a2d8a183c3070719327612f813b04b52b3e8bf8acf08ae2ba2334c66904712c165829244814f0394092812f014d2e5e6808b9701923272799c58d1e654a1e539829d14714a1614f82c2a507357c6bb85d31af54a06074843ca4ff02cc07591e29f5b16047d68f18a4fb1664933ce250aed281e9338a06a4cb499444e527b94d2115c52e52759182234c14e88e29d0f49d474388b0a4f3126c2868e7f097d389611792789b0b00ec7124d819b0a36042e98d82a4f308c400f5277819233fa93ac2a3054e230a90bc581242d41f62c0907c940f291c1538a06a4e7363400f80b307e949c622890ca9ce315d412d427b853e39c413d4ef38afa3bca937c29f054627b2936cd5f1a960afc677526b853e09da934c45708aa23ca933c2a3053e27da931c59724c5499672c88c2813b) (ReplayFast.packedGroup 6 0x2c596800117724d5c00140018002002e0028bb10776001c5cc81351736014c0918ba1008e04bc5ce808d02762ea41058e470d4604f45da81a317660ffc1a18f97098e1a92003c00517620eec0918ba1008e002c5d9800f173a02340038409176a04fc09c8ba91736082c0298e470d46032459681a386de0d945db8e551755001e0028bb1001e2e7404683bb02462e840238007175204dc5cd80530346072472386a3068507260d180051762003c5ce8007175204fc5da8471077602340648b2d00162ecc0918ba1041a081c5dc8ba306ca0d0c5d586a30d7e0f542818c488347003c5ce80c9165a002c5d9812303462e82003c0051762003c5ce83bb011a0324596800b1766048c5d0820b000e068e265836f176d003e0028bb10776048c5d08641025a04cc0988b2d17362ed45d4808908121c72005c00517620eec0918ba10806032c5ce8641025a04c45968b9b1752022438e400580162cb40cf8b9d03922ecc00280cb173100160058b2d000a003c5db8123174204ec74c8ba9173e082c0b081a303410726005836b16590016324869b001e2edc0058b2d02462e841b5835506c22ecc5d68bab099600141ff84031d9a2ed20d1c4cb06aa2eb2007c00b06da2cb2005c00b176e0da405f400b82462e84128800b010a2e740978b9902662ed40988ba90436090c26584090e4e003c0d1400b84a2048c5d081c9175a132c005819b84162ea4098813b03350abe250850309c109469ae8bb50786086e5d681c986a202fa0cdcb9901922e720bacedd175d05165ce819f1659048e09182af174d048e0a28b99033e2e7409190171d2e09420a2c145177200060008b2c828b2e640ba81ad0356423c26b8241175a094459680c9173a2e9c096813302622e6c7bc8bb5175205147554175802a013c0ba9371165905d60b58173174605d45ce812d02622e6c1458ba9174e09d46da819a834b02241de861483372e8c5cf8ba503ea072444241458c3a188c31f869b028a057c0b58173173e2e8c0db81c70392086c5d24145835a423c2638bad0786187a091c0cb26d100d65d980bf165a067c5ce804f019600545cc8ba7006a2e8412981aa806b2ecc05f8b2d033e2e740658b99026a2e6c0298123009e00cc5cf8035041605840d28bb71d1e0dc40cd81450fe213043f94371817e2cb45d9804f033e2e740658b99026a2e6c10581a5176e005c26384cb06922eb20d2c0d5165a0d9c5d5835b06da2eb45d8808d0bc9000600080bf97663e1c06a812f1739000600081a5173900060648b99174e00041578ba0800302fc0008bb701922e64042804302762ea410781351736014c30c86d9027a2ed42e98533099e0d5c5d641a580022edc1b88ba6800306945ce812f1f0e00045d341a581aa2e9c0008bb2817f0f1c0d28bb5027a3e1a000c1a500022e8405f8b99055f094c1dc41a5878a0efc5d6835117610006264820d034a2e640978b9d010a00020d2c20d01922e74096813302622e6c5da8ba900a6090c0d2861b0c8a021c34282af174902fe0648b9d174e02e405f8f868c3f10241a140bf817e2edc1b8cdb5174a15041b48bb0817f14fc05f4251835a013c2cc8b99176e008401980351d1e2e9c1288ba90c3e2eac5db8bb1033e2e74046804506e20d645d683bb05de420c35086a30d324b541898ba3202a31221b8cbb1176e0dc426e93608c3f067c5ce836b00190ee60d5801901810e0e1dc82f10705067e7208bad0c82067c5db861f1766447c5d883611d32013c7478015025e2e6420181ad098223da720c12f26d639043208e97211d39065dc864126e62ea42e98b990c3e2ecc20088fc8c832e840cf8bb726c62e943208bad06aa3902320c19f176e187c5d9911f17620d845d582ef0996080c0278e9900422e7c74781610c81187e0cf8bb706d64d9c5d8419f86b62eb430f819f26d94dce5d38251202d187e5d380bf9b6a2e92006c0cb1765001e0228243000e391c30f8643001a069a003c007001202fa9b8c0c9173138c6718804ca6df131c1a15357898e14d296ac0550412391a841c33f098e132c9b78ba08d4b14d45dc419fa6ae2e84101804906de0d9c5d98bab05de3a640278b9f00420db40b08bb10776023c96a90830d4a2e6c716819f048604dc5d45357a6ae2ee426b936f9d2e06b29abd36326ae2e929b6c12f17314dae0998bb4a6d30dbc5d95367a6c615245d25365811201329b1cdb5174d4d8629e8bb8a23f13ac19c83cb0822447a9afc035009d416602a9058a6af15041b68bb0800313240009356a6bb04cc5ce80c91d9b04f45cc4001800200247664e418a922ec2538cf312579054e72082bf02a528de23b846f19ad28165028a71053a28da9adca33153e0a745375289a512280c1538a42a5130a8c14f89f293eb2814151829f13e94a1e943893112820a9c4ae5287a51224fc14e894c96bf33bc5af80cd18b5281e5039286a6b3363c5194a4194020a9c5204c1b819a034c06a8c1a98cf0a3c88d4bbf98ce07340e48bbe98cf2eec0e58c6698934d64624839317614d661cc8391175d419684784dd003a0d2235ed0650d794d5e1068610a18343040ca535582fe42124f8c29f054627c29a9d35302a205243f3535391b6051c3f74a8994be287c14e8a88a2a322748a888dca6a314740ee507982a241e423d534f869612f29a6c4491efd)) (q (ReplayFast.packedGroup 6 0x458e1089354971f11248b14b7d8b7a170453941b982ca081c0dc4b7796ee2df42a08b8e96ef14f429f8b769d2b148c25481bf0a1137fe14781c11bfd33e674a8cf910814e0e4ef845d138d45368a68af8a3f737648fd8f289f773eec2cf5381851a0a0a6cacd8f1b2a43d298dc03126354dfe91488ac97e301540288bf0a6fb070496942ff85fe3e429bdc51911114de61c48034a6ef0f9405b4bf597ea15c48d35375852e1fd29b9c1bf095205f29b8c5bf0b82267a9b6c57b0a263ec2378c9ab102603744cd42798cf61b3413c85670de137be6f78f1ea6d7161c82d4e119c22396a9b4c3cf0aa541362bc904c864f0c9c8ec5243853e39b2876d0ed1f7e050c332848f1b26490a59cc0cb167139b61618e6d1cbd4d9e28a851315814d960da931ea6c7144c28a8a50a69f0d4c9a74e959d2a33e667c8851054e20929b0c99b0e0e2622391c29f0b7a1c7c3918e4f0aba49e2527ca4f089620d2534ca69089620fa97bc29d25ed4d76279903299f30a7c14e883099cf05349424c2d985a4ae46314cdf99ce337c29f8cf899cf152429e8ce6a6b715cc73453578a2623aa50ac58714294d2e10582091a51092e12582baa68303ec9425289a5124d6a796c0db1e594c0e09c812d0919102e1ee845d0815176615385d8a5c70a9c37952d58b0e160450f52cfa47a164c51c4edf854e3b7a964cacf15e94a4e28b92009d9b13b476651438b16450a1c2c38526814a4614793029ce3144c7384ee388963b8a76cc5df1db1489e01192ce80df046c03751d98a3e3b12343c0510d0d468e14892909dd315f4774439f88960e7a7d9c5171f65434e2ca90d2842f162c10b50ab8a3642aa871c51b21c5460e20c91d896c7031c5b14f1188923c42896c22f2305380e2bc857d13a91c8601e8e028d5702dc01f8f5287030f041c8847107021aac3905125883a176c24544a3816a02cc2514d9788f2365c216511f88924d2a88dc2110796154a7afc4571ebd441e33a8244a18b4bdc06d8f06a10714b47db4b7388ae2dca82ec0bd21053986730905c8def14b437b508f883e383a841c2a704564b2282cc14d20552d7e28a8b5ea0ab06a40be504784561b2a80fc215202f162c14f8e73203e37d2805c41d07e90b9609f82e49fb33f642cf4ffd888e03749074f8b9f1616827efc0a9244d3f7624c91a69f9b14b433b4fc98a2e3eb62bc90c49f3314ec1604e338a523c0205dc0bb1c653e5e28b86d69f0f4acc1a28d8883330f848ac81989ef33de47fd4f81888625e27bcc30d224a1c3c95b870c9e6f061c7fe4da180ba11346d081de9e470a440778ef49d9b125481292e309a1394e29a85068def1bdc2a546158a5a18525dfc0551ca52ece5d98bbf17793aae05e80d69bbf115c6ef4ea5838605f274bc44b23453a3e89d8f649cd3001c12f4e5599b231bc0648b709ca311447834e418b0e183e2bc8e688007147c001431180560c4430780609b6315f438185c90dd619bc6d84db58a36061c37386671b634cb42594c758926156c7e6850898cb068c621c571233511b614f90b91e321cb438c846d1885312620c8f1898871a4c9424c1d882641725dcc29f0bb12ede1139054976b0f841c49318976701645df8c6503a231d25d8c5df1de12ebe1e08f80975b049c01b8124975700f401c81288abf1b5c2af84b097530a3c5d3c1c122351896291910680df00dc03740d7815e035c3128fbe93fb49bc4fe4ba59332277c4e691a113ad2e8e286900b03f92e865678afc973f14848234b9d803a07125cdc4f30ced2e6629181c1051e07f25afc3cf0a952d362be8db0967f157c6d24b2d828e3a92566c44d0b911c9e14b81248db3113479b46bf8036005c05b46bd92fe0f3c4b346a588a63e62324c3d7076d19166448c41018a2e0a320cacd08ae2b9a311cc430c4630740698b4c8c4703340638b3e8c3f15b42ba825c85cb177c14a82e48c3b165c30dc13504b9185628984ed092a152c7ee84b08c23081c82c45e596da2d7a299c2251f91130628e805d089a44b223bc52709850f5657283b98a3e4ab21b8c52b25a5086e148821a85d3147c0e18fe31d89091e12384010de5037e17480de86ab0a9c115834f817a105c7d643438a464c7c0fb852b1fbd09461fa835d07f1086e4ac8f22841b14ac1be8efe8393148c0e0850c83470e24764419f8b9601b41da419b80ce0ccc1da4177959e17520bac5730ad6096a0a2c29505cd048e09b9292817f0a440339290806b1484768400fa5da389c0fe400d8a563bfa005c69b0c0a4d92003c177035900161dd8e508007126c2614001800a2ec400183bd176a00049ae8b2c800300045d68007000a2ec400183bd176a04f45cc813301962e72001c00b173a000c596800f175204ec0068b98801f000c596800b173a00045d6800d17320d6409e8035176900360008bad06b20032003c3591765000e0058b9d0006014c5cd813526e1000e0028bb1000e000c0918ba103361842005c0051762001c0018123174219040968131165a2e6c5d4805304161842003c089011a0512001c4c700022eb40028bb100062cb40cf8b9d069e0d645d58bb308ee00045d68edd000a2ec45d78c4905e21af41ea40038006048c0cd8ba08007131c05f8001175a0d345d580270c2a015c0ba4001800a2ec40918ba10776001c5cc813b025e2ea45ce820b011a) (ReplayFast.packedGroup 6 0x161c29941538116054a99cc523267144fe2be913e9b7f17046df52458a3e49121cfc51d073d51160a88818a88741cc4904aeb888e26e243bcaeb0886111c43b5441888e183aa1fc443089621a2a1ec2151ce550ee96a860ea873106c13682e495a710645694ac19582113443d4fa9817a3ea2a1bc89f088a228aa1ac5cb0b9a07daa18c0c11cc60f941fa4ffd87ba11747fe542fa85e50c43f4543388862152a18c4450fd950be226844711cd50b63f8844d11d550ae508844d105950a60548f5aa84f16142c38a1aa84b320c0668b7ea84704dc6e75421864a0eda8a6c32d007a0fea502c0b7003e0c6c34142f5a216453204ac09505e927d64fa8a04a27b0d441854ad58b0e44f2320c64108aa2b52378c6f126c12e3e5c788e908961fa252dc41714b54fa614693e8a83f1fcc22688eca2db11348b651e1852e03ac8f091a2a7e70cc49f9541d889a111c506541b8b02175a078d38b01e21102a0cc9ad089226a2a0bc039007a04aa2a1c44b0a854fce275852520da131405993f28bfb11242fe9142a82b177c6d54fe3803a3f8a9a1c4f1115139a69a181758ad615cc2b88e69027605d27f1c01b002e38842938fe285a70b4ca09c4eb1d630cac8ec42c985923ac29f9c4eb253a12f42b8856b27e53f8e2758fe31e1a12f20bac49f035a05d2a08c14710e5503e19b8f0ca81b114c57d540b853e443aa04c31b24e5501e28c92c48c3f187c003514da29a2b92a02c155052a03a45d6807125f5500e5ce838ca803115c47b53ffa2ea228a9fec3e10aed4fee4e1844913bd185e9838616a7f315c425183f483f707dc9aa81faa60f4c1c1fa53f78b02110c22a8dd2a7e71c841fc4ad9882e106456c42d389e60b4a97ac09b01ed432622e8e129cc3110c7304f0f8b82454a6d0c32d1e1d18e628e8da085a70b4c31c453d888e1b5a169c8f705a616743f88915082e14f4480844708ba3da497a90c88a7b14f42cc93f2a7eb145c10a9346a7e7106c70386ab27e3128404e42d38b3a0b4c7c4510d8a2a4aaa169c91511ee14f4886841708360b9476c84510e5a0a6c88082d30a460872886c8dd11ee105c9f888cd045a16642ce8271221a0a6c30d92c2a7e30a7c886453d8a7a242294cc1a925314fbe1f083f9065a0c6c83ec4a124f914f631c88f70832245460e87170dc214f422b93ed1202196c295937911d5150e22b85790a8514f6221858108aa41f429e8dd2a69b14549a6510d9e321c6434993af242d3c862df84432071150e79085430dc5387e2de8e1e8a87150c29b910ca7db115c209907ca7d71b8470b52af851e4aba62cc15b0bbe160462c849105360f2c88082110cc54fa615a91eca377151429b91baa7cf0704143501da03a3c2213cc2a72542115406e82790e6143161c585069bcb02f411582a71bca1b2a379c2a71b26393c86286f29bcb19cc6f2867b218b1144862503d88aa40f29f2c0bd08ba37929f1c0db0e4d44062ef815b028936560da8c748c23144c7d64245854e08ac2c08d951b1e4404387870d0e321c9433d86710d260f1c98282451ce6022c30842e585ca3b6262ccc5920a54f8610a923ea7bf04d413153dd8af63ed29edc44b0c1d39862098e609ef312542c185791ef1189e31384329d57052420a8eaaa3930c3405491c8a78b14ac9e253d9842242129ebcd8d07e94c0698086aaa7ab124c84a4f7389ae327262bc3fb025600ec7b94b4996924f5466a80cd18ad4f565a48b5a9b5336a409453d388a637e29e8c38924394f3e2229176a237446c8224dfb853a05446fd90469bab110c6ea53c1852e4f029e6c21f03ed4f2e09b91e0a793052481d4e6188a639829e3c151223d3b560a380af1da948de24a858f246d4f1610890eaa53f128494f52e7852a4b9a9e1c1b50a114f06294806b03f94efe289860ea77b144c7795253851e494a8b7c1c122de07229ddc29101de48741c591dca7730cdc7ff83f8a76f00dc1fc450b8a160a048cd450b8a420e240d1850b094214d280ed01d1c0d4ed637c9292a5c34e2c970801ea767136c2bb53b1846a02da9d7c53f0581491e2918f00a42b41cc90a929286e306d41b84da9825a04aa306c5bf1b51073600f8d8d248d06de037811b016e027c7064029805207340b1805f0c1a06da920c1a924814eb672c93ab82fe4ea61958002a74f13cc98b53a59ad634dc2678d7a99c314649554c5988a23b621c8c39108592f8e1498f4a976716fc3074b5d96ba31640668ce096672ccc5f180cd17654e8e6ed841d20dd413e148904ea743108c1c6528d853a4a346c452ab8b7e4aaa9cfc4131cc14dae112936aa73b0a5c035852903fd4e6e2048c7ea7331464307501d890640729cbc5950b6d3d8e84a8f6309a14e562238fb0a7272e7c2b88f28a723125427684b0a71f070c1445207807e481a929c1c124a543962bd90e4a5f34be4286538d8456089c4c8506d8a4a0cc48364f5789f60cac20f8f570b6538762b6841f1c394e0e24e8e210646130a8f4d32f1149217e433885f08ba21da34bd1e92706273a189c39900560bbc002869706252f56028805717a910de21b8306997333c45ff80fd19714b562c292d49aa7106c1fd46839b1a0fe2314c4030802354a158c2b104ea1a0c31480e0a7170fa41f3801ea71314a43245387912a0854470432789f60c9a9c2c4910266122a9aac039032d)))) (q (q (q (ReplayFast.packedGroup 6 0x397ca76870e98b346c46ef88810a360b4c62c8ddf23622204169889f1cbe1c3c2de947ca9db16f48a951b1a75246c448a54eb85a63162a54c4a127f946c66ef82d3275246c4a7593a912ca316620d8c58a3634ea46ef82d30b0216f44b2942d0c1d377e9d48ddf236251162798914a36313cc8d8896515a653cc85c844911d546c62ce8965287216747b485bd117650b4a5491b0a857215c8d48aa69bbf50ac9d4857929ea2594a7685bd1cbe1c3ca7785bd111e2224a228882931726ec4c58ddf136d53d6a7594eca9e747a44ec9043145550ae9d494ed0b3a50e4a1554f18b424c5c85154efa33a4b1696288a4a9db225c48a9317115953ae48488eb149f1124527542b92ca397c38786670b7a50aca758db5113e51f6a3e87e0a9d71f7c4408fc1110524863fc844d124150ae72f870f0cce3eb4a15915b228b3f048a254e985364b0aa73c187112553961f0927ca9c704bc09e848ea7bf08b49ef8284a58314ac960483d903a4a3c41e54e18b7e25e29adc1a904c53c362b88f0d07f14c2e2b8935a88ef11dc1b1930aa9bf02d46d45055845e41529a4c5792691537609e8f06a92f0d8ca4b54db9f5a22b2962d2c5113d53660ad85df052a0baaa6bc4491f590cbe197831d23454786939801f07e24782a6ac5150c1d534e44e8881113650f445654d1934e268c830899aa99f0d7c1b1848a873b1c542fb870f0d620e72a66c51526d1532e2e088d2a9930a3c0e08ba2a98f4ce401d8b98a98b23c49558906904f209c7df8aeaa14f156485354c38712394a1cec39d041a2d7a898c44d226153067cd93cca97f4f7c80652039f36480a9bdc44d0fcd293e2c085bd1cbe183c3878a4f22a64deaa5ec4eb212546a620a91a8949f224428e88ea907320e452754bb80ba2eea5b5cb6b16de11c45ad4fd98b0a3f620bec57702fa3632613d4af184d52e61b383b69c7b38f40dc54b7a95a23ec20a890ca96b1fd4477805d11293e9e7d3888ea9674bb463945698b2615a2a55c515156d48bea55922e9f4f222c6c3888c8457161c1158fa6a6af14549ab54b1836a0df474e4adf95be21b4222885895bf11342238ab294b7106452d4a358a2e144c44845698ad248122c8c591143a163c51a45918b22164c56f54af8832105c4b554ad8832105c47a54ab8886112447354a9882e23daa53c5bf0b82250aa52c4eb23b1516628b851512cd50fea1f9458a93b145c28a8888a92b144ca4e419fa92a067a915d22b0dad528e1968f3aa9434ce401b8b98a8f751ec1424a8989b62a2400f50c589b6431400f549f85a6399a6e0c55b1b815136a2683b0928f144c4a34c65a5ee31946c449478a2e251aa4ec51712f529ae28b851312ad29060a8814710e927c653589f11481526628c851b12c531960da80db18c92a6654c949902a221d257ac5bd0b7e2bd2993c57b264d526e26d93fca9332a64427533d807e00dca4552b989423dec6d384e0968b4cf414149838a2e144c4c1449989324ae45a2549786be12425bfc0d316fd5256184801ea4df4e2c21e51fd81de0f9c1c58440973b129c544cb9d28fd29ae5358a9b053a28ba4fec9fd1511441e2c685d7220e1cca4fec9fd054e49bc51e4afb8b7a47f2320c64115f5524e2de85bf145152461808e52a91f0c2c1a38e5289c7369c271548d838a3b22a12d4251abd522e1eb8521076d2a660a481471531522628a8513157d211620a8844a90f176c2db548588962aba6e0c57b1b81520e26b85089cef0d241b94af19cee2bc2a40c38b26312bce2328af28def162437b547f870e3b22964c4ff05112bce5678d7695c30b7c97d49658a2e145428989648c831904579845315c12bee3208afa97431444a3a4acf959e2e84964845315c530b62909474984732246ae82431a69126661680cf0192308a0bac49902e94ae695c8b54a8e751cc45f547d889a454a9f2c2a704564f92a3dc13504b151e629083b4a72f17749cb54779a6e033463754758a6a142267ec4db0a112e4e67e8b9301923262a39c0bd11f551c605e8a2c85d70874175546f842a22228a0d1410b4151b62248445089a219a85ec15717592bae85e844d15d551aea35844d088a200aa35c801088e2582a34d469089a111441b5469949a111c41a54679042111c4eb4855888e111442a54658fde111c47f4eef8b0a104c7775341a51e4d0472d4f419ea602a41868f4120b5209ea0e8827088a20a2a2ecedd076120ae415844714414ac6a2e92b0a36f47448db5463a5aa16822afc5a10e1e1c44373855ea8c34bdc0818fb0a0e302a4838545fa0d60cc491d945d83221a0aa2dc17f1f555166572844710e142f640a8445102d3cb69518f2d2179515e1ee913ea8ab149ca29c5e11b5951462f09006a89f0a7497b80fb2645513676e8372a89708cc0de8c66a893087c9ce5447a0d6469c786c0b501663c3288dd11b273951162248e40a86704d4731812f25354e460a39444a59f36340de9010814f030405080a6a56f50cc42945ef8afa17ba920c585259d102e2c5840a8b8715642e14dd5882637526f3c5df1bcd48d62529240a2df144c9c850df851e45ba5eac05317a9435e1f192349b2f110c6cb40bb8afa4ada022c0450175091e2c582468c3b15f486f426584ca18722afc57b0abd191e0238646858b112c1624ec58a26435a59fc5251d89170e2e18b3e8a67) (ReplayFast.packedGroup 6 0x1c3c33d866704d64d044624801935228ec3f5c0af21e502ee02d82d31cbe1c346c9870f0dce16040798843102a17b46338523106a1fac05d90948d6b319c4b245ed90022052187ceed1c124212135c99d028e490a115c05b045608b428c82d304d61134222830f262e17b47fd822d18ce200c4048599295117b602d82d3262e11142268449061a319c401909b10090c3e226851905a620848ae8aeb1cbe0f8438786e7254e3fec2588f73092616649fe426b80b608ac16980f304d6016c169851918ce0a862af830d1dbe02a479d93171f5a53842f6426b8a323eb441089b50abe0c3486a85bf0ab2275c2d083e11ea63cec38787171f8e1044054862f0dc23cb44ef422b84d6016c169851904560a84187844d088a1ad47bc8887107a216c43e916c910f21bc435887d9bd20a7c0da86770a564c7a41ec5190d6a3de4226805b05a60f8470e841b1e7e4c1c05490f320fa21f23f5cde9053e365235ac44d0fc90c3e28c82d31f5a157c76f830d01523cec53386b484d70a84115805b0a320b4c135830f089a2bac41083e11cbe0a7c38787150e32414c33b867b0bee1a4c228852b1ce610f42a080db237e20f49b28f38861f146416994da8543016c18782a08fcf157c76f91c91ccd0c3e1698519262e0c3c2e085ed089a1f7a2f6d3171f5a25bc307430f8ffa4b744a642a18456016c28c82d304d622b428c85811f5a0a7c874892084d7204496e89a6845703cc02d88c30b820b4c9bd85190abe399c1868411113a41dc76f40e3836a49aa02dc4f300b622cc2c380f311aa1fa42bc85a10e1e19ec071889f262e41444448c6728c22312071c05b1166161c07988d50b421c3c33d87e92752259444f905118ce513c462405b89e614649d480e304d640cc02d844d0fc6421c63387e5053a1fac05e822a80b7038c28c826b2066060c0c48fad0abe3b7c186830f015208dc15088c10b0e39042d085bf0b821c3433892eb00b63cec6a988fe85431f8c79d8e410b7e1fb2135c0f301c622c407987e7089a146498b8e41110e170463388c281c703cc071844d0fc1038e28c889d0abe0c342ce88991c8216fc45183e11f8e09aa02dc5870b421c6434987170dc21c542fb870f0cce18bc056814d1dca37dc2f685e9054238e40718ee300b60e647238b5f078e11f2135c15d04d64e4458a4fb59f560894926923f0546374429791672645157e2bc855f0ab615647da48278836354c7a980a9104d258698b946b17662582858c49528ad42a611693fca0ab16f436b487190e22762826d4af262e4792438c8711f8228aa7d7d3171301200698b88009e8346fc81283cb08a242a2752ce5f0e1e1b9c7528f411c0d3dce4df844d103914ce20b85329ebf08942de8df09eaf16f47f64edfa09a15642b0905a9d4b397c7d6870f28d636d45754e6989523a9270ec3e129013706a3692b681e3004c0784c57894a415242ac44310a92e8e253947e96e738747ab4abb866239a22a1c58b0a852ade28a91ce956316647b946bb8af61aea553c58b16e529be2e78c568c4f111c31341cd806e0732528c57b246d293e2918ba282f7171c0bd49e1857a50420dbc037036d26f61dd834090af162c7af43a3a602381a13cc225044e22ba079c3a309e64ea452783a3288a370416980f324a2242446688bb1dbe23da079d3a9137a167452783a301e6370455d82d30b7a242446687f1117609e448083e126ae40da079c1c12672005c7c484a1258a0ad40798b6681770c3405d46b5a4b6183a1d1c85711e2215c4f089bd1b82293c52882930a2615e453785c1121e11247d790b10d6a17dc1d14a6f90ae293c528925111a529466e089e110ae216c2898a5111a617044878eef11f929466338a4e93c3215c52793a91b822be48b0936713c229bc2e08eef15b927869288c6690af27846e088571cbe1c542fb870f0d62199c38685810b7a26f4527829314a2144c55383a3118a396c7bc860f11da02a491786f327de22ca1d1c52326d211245af83cf042214ac0ff8e9500b2019478883a31b1a0df4186850707f202cc26d4aa7937a278452885131b82397c38786670e221c342bc88e91196396c7bc910d0152242c47f86f327de22e2528c9e11b82397c3868d930e1e199c2c085bd137a4ea49528a51156e396c054910b0c1e2ac43798aa71422482c9f78abca2174ea42e3841922154a962c085bd254a1124a6a52a59b824ea4484510b954e160422b93ed0a72374a4f0c85724a2293a42bc9bd275237044f0910b0b022aec7d694ab083214549b192a510ad319e0e09339298e528400b8f3b258a15cc63349e19b82293c4f0910b8a26442a962c38d0391442e5c78fac93c316042de93a91576183c9d494ab298e528479d910b20a6278486549bd937a22b286ad0d50c1d377e27e8374937b4ea42ce8f69113e37046ef89bca36307040738b669bbf1464a6b88a49b83493c52749e1853614ac95749bda7523d9c52793a91cbe1c3c38a86b10bee26f492789d90526148c28a9369079e2d7c10891bf0a5607fc4f08ed100b20df47884a4f9bbe46c45278dc105a64c5c44b4dc1949e22b262cc5c31b82183a527d1b11bbe0b4c62c919d11124ea496282d3233a293c44752c585a64b144b294eaa58b4674444919d0a324b743ef4c599bbe46c44408c590a360b4c72f870f0b7a15e4962547d85a6)) (q (ReplayFast.packedGroup 6 0x47c40b283850b8231946c492f7068a12547c8913f0126109c403438590821d1c41341658b0e16843868d9310a220cc40d884c81ff011c06f81c701fe1c3ca3140ff81fe11840b283850a7a28a4223936c8a7b08ac72f438594ce27e44f785130b0251020b2c4610cf60a8467c8823106220a40b29053257a144c212868c842702bc72d4207861a4f520b2c67b0cce03fc1508cf9104620c43a182c3058219dc75c8e590116084c2978183177d03fe1508a0913d61fac412404781be071c15080ad21461684387870d0e321c4433d8d930ce21a4c1c2864d0c7e299c29e8d8925ee0a7495982c30582011c0b2820701162efc33080ff26d91986410852f21e914f62bd899f1022144c29e463f871231944d3924d0c7e5342326c9b513364d84378837f01b6310a1c2c2a1214616843868d930e1e02b44c48999130e0a7c709867726da114429593930709037e15080ad0c9a1684387870d0e32199c33d8d930ce21a4c06f9317250e20549b5866105862034a2781070c222532406c80d0e7e209e8308fb48cc325744a08661103712841bf4815927e1fec4989341125d037e150864d0b421c64349870f0cf61c3405680df102a1bc4413881b25ee0a7428982c301fe1942413c2a119f243a43fc48158cf62054632881b923e4f844d34815936a1bcc4cd40df931226644c3943d1239024e41b8d8925ee4acc0dc809301bd20262df90b0900b2e64187806923ad1bc637889b48ffb24dc7f489348fcf070c8f6464d8b02161c35a90a2854b168498b870f28ce0a921c2c80f088e263a152d31722a616fc4eb42a189e60a82078c4a10c9a0e241c281a3037e03c400f42a1854202b4152924f0ffa201428588770a2606ec3f34807906221bc2c385131765201615282a1015a493c3fe87f70a262014225890e900b1f9c5da8a668ffb02b42bd88212146277c22585a10a261c3c7d889a70a163e8c4eb4753836a09f2150c7530ffa0a9498b8981101a144c22582a08ffb1d4c15287fc900345e432847fd815a15ec4ef8821125a53c428b844b0e1e4cd42af85bf061a275c7f78e291e751d4e3a980ad054a14845d880ad2146269c2e093bf176a519a3d0c97d126e25ac85889708ea70a9435a92291f551ad698b893e8ca315ec3718fa126e2061ca53464d80d20ca47f7463f8a5600d230cd04925823fa2285c3890392437c2b8850a88ff20ac225847e854b0a9423086110bdb519422591728bd317a42218447100917a64b8844b100511fe221882888c32ed4056433b9cbe1c346c9834f262e409449d42c592e2250c2ec8968854b02b42908dc30b7a397c387857b0a261b8c0568667054a128419d82c5088e0f441bf8fc10736267a1e8c0ad079a4c5c1cd8934879b263c1cdc3e107910b1605682c506fe0e6a1e4cb9f1e5214ac938439b8ffa4694408437f9cbe1c3c33d8fbd260a14ac0da8f7a854b16f472f870f0af6144c37180ad0bbe199c19d82a5088e0dfc7e08e5f0e1a0e6c4e986f313450e6e72f870d1b261c542fb8f4086ff397c3868d93015a0d3c98b893b1ef224ba1a7c98f132a40941f09332867714845d842a5858a12ac19d931705490cee40e90bb10210b163fd91a5101d0a963fd87f9210e3eaa056c4ab015909ae22b885c848f106423f41bb8b7a06162df89068303070416240ad89e602b40b1c05b02fe4ca2056c89f00b605fc28c935d1ece146402d817f18b211340568820817705fc99840ad80b605fc28c8e5f0e1e1b9c25c830d0cce40cc7d0882722b9016e9d4805b11d6016c9d4816315821ad49d4805b02c6456c05682d3089a21842c285a10e321a4c38a85f70e1e19543a987550a2a17b413980bb100e08546c5929307360f441e6853103be3c0c30c81810ca206ea0b1d3a900b602b416985151f5a058c4f280af1dbd058e1698fad10f5052e1198e68815b0d3c0a580ad02c614cc02d93a91465058e9d4805b15b9052e05693a900b62792056c34f089a4ea402d86b50a2a15e42de90b90e3e202440080ad044a0a8c13540ada75203cc02d8515089a42e42bc85bd0dc619cc398868b0b921a0436b8de12682091c056865d0e061e8c3d08c671272017410a93f51f1a3c0c0ef814b054a058c0dd81850c9a18fc2f48e7d06fe0cec1e6852f08c20f22123d28913e6089412348018af216f437187310d163eb44008a1a901315e42de86e30e621a2c7d68993100348fc29f90f4869f4ea402d86b5103620b4430880115820894151834e9003016c9d4882d044a218428a887b0af216f485c82a304d61c7a35ac6b505a603cc9d4805b1096145496e8a9e8d6b03cc9d4805b109626bc5018533150d17b63868d930e1e19ec40d886110764a3c8648e1301b63944434426b9b2619c4123422b8e1e1c64333867b0d264d0205dc22d061d016e02d82d3045602ec40493170d6a200463385ed12c6112c2af8edf061a02a479d826a90131ad440080f3045602ec02d82d3135220548ae89bb029a1a3463394428d1b15e4345868d214e1b8a35ac80127521ad2400c22b0176016c28982d3101220042e08b8f0fcd200641c8801106b157c8388ede901326748ae89bb0b8240e44db4801a8d21f9c2df8a4c817708ac05d88f084d7257c2c289608177016c16985810456144c05d8c67113e106c75240bb81e6016c169822b0176200472f87190d26) (ReplayFast.packedGroup 6 0x481c1fc47e785524b6a1a3c521068d1e8605a94a28eeb165c3b9c57519391d0e09a94dc8deb0e1c8d646f1a49249cc19980b507f51ad61168eec8d1b16f4841464d8b1e14b43264661807201b232fce4922dd19462de852d0bf9193622b8afa8c9305e499b455ba8da156a31fc5bd163e27a40c389848c3328dc69046118a42530a2e2cafd08922b1a2b1c3891fde523400a806c8ab7370442a94848a7b06fc0a044e980ca537a271c06906524e22270c3070a19118615990a088b35024972443f9c1a4ddc7ad44359c5e299a1e4c521063e0e1c1d8437f8cce19ec1a74217842e0f5c1bf8411042e148402383c90b3a024c023837f04de148486784112862013c2f2442780ce43421bfc2170a42011c1bf806b079b0c94324437f842e1484023841b06fe0f261928f5b023619221bfc59d012609bc11082170a4212ac2798d7907ae0dfc74d94b886ff065468b8cef170a4544064926d0276322a19dc1bf2781085e2798216858b0e1c00f42178126011c2ce8217048b1484a29407f80fe0c4210bcbb501261484023904d0b3a514404985a50e1e144c38c8693042e194426394d3262e16943868d9301260b14221833b128a25541228936858b25e41628934842f1c6434987150bee1c3438780930ca2085c98b837f1cae26c423a89da86ff1c64349870f0cf60dfc221898f133e4a344d5437f8e321a4c387867b135a264494689a0842f085c4928443124d085e2e287a1088625d47bc8942828347bc97040bf89d20d5c270409389e602fc927809281bf05fc6d14093808e055410b8325008e085c05f8f6b01660a540a080930e2a17dc8d68387003e06fc74a93c51fc902fe02381550b3a02fc023826d29b102fe0238295042e05041e480df0a4202fc15283e3063e0d1e1c3948e85570d1ca484141816a48b206fc217064a05042508047052a085c06f812501b6024c387852107f20fec79d83db0ada1044155837d079a0dfc295929f06ae4ae21bfc6cd21961a5c6da87fd1cd60dfc4a243cd94ce0cec5d28fd11b6a3e02155c4a10a420ec4286836906a2369c2724141842e0c940238295042e037c09280db245a024c3868d930e1e1b3433d8521057a1a0c1fc83fb1e7612a41ed841114ce51d472981b506fa05041558db50f423bac30c894285571a5c878843513a5050633d84ab174a36d477582aa81bf085c1928217008e148406f8e6301261c542fb83c9079a15b41f08465028204641db83cb1c2a148494f835325710f3610b8047016a02cc29080df09b6398c04987150bee0f241f98bb508ca050408c83b707960da41a88e1509c63dea06fc217173a011c05a80b3003e136c05483c925aa167425583cd07c20fb423280df087e14d4213443f94b643cc8f2442789fa36021e6c59d0b36024c386870f0a424b5497c8179071233f406f852b21961a5c6da83cc87930ad414d92d5008e085c14a813f279602a41e480930e1e199c33d80df20a61a5c6da834f1cd6251206fca6701be0cec9df936b0886275a1e9cd8d2765024e72f85a50b42161c04943d1a1123dec0e1801e817f0a5425484a7017e468c6cd84a9094e15cc2909381017e14141da43cd8b7a39ac3d042ab928a1dcc49789470eea2534155894887930e24074843e842f03cc0bf821707920f342898da50b0228521e6c51925aa36921e4c55b0aca393210bc217095602b492791e4842f03cc0bf9329042d0e1600e90da842f03cc1c284ab015a011c14a817f0b4a144c83385650ac61c3436184ab2132085c4c589c2842f011c2d287170dc21c3436186710e2a17dc10b865b07921a5a10bc9df1322271c1aa82170d9626844e7829b05410f26291911f16be050c29594171d2a43121c2c4ab249e02b21a7ce5b1fbe4af2155ce5f0e1a364c2c084590a5a3fe437a8f8b07a60aac32f433b9f5e277a152c7e723450a8607793bb016a481c79d4207a03a03bc8fe921d016a475c96440ff86be0da41f940df8d6a2662056c19501e5024e5178413143d011e27980ad0542011c04980df0b0e0a842d0870f0cce02b47d5817f02ca3f0407f4165851e07048428b99174601a48eb933f23d903fe98b85870b421c64349870d0ce2364c40687fe81bf161c2d087190d261c346c987110af6037c07f89b50a260594496850b13ae519c98641658b421c542fb870f0dce148494982a51b1614ac1c483cb173e081c1d840ff8b0e168438c86930e1a364c29081650382144c7d6844701fe48fc151821118ea4c4c84241658b0e168438c86930e1a364c2898fad088e03fc795923f21ea114410a852b2726249207fc9ab07120f8478583c908a2128481289b081bf204c410923f21ea418410a852b103a4b2c3fc4093808e02b4049931701be03fc49f85130a16524c5148447287503fe05682a1008e024c98b80df01fe15ec2de8e5f0e1e1c6438886670d26059419d85130dae40cc083817f27b20b1a19dc23b047e088c0bf830e82cb02b43088447126a0f441c483e108761284228833a81ff24c4504850b0b7a1604289944113fd037e1509317015a20943fd88310a26070472f903317461c640bf86931009024e056857b2146266440785a10b7a144c38687110dae364c22383cd09420d3a023c0df008e03fc2c385a10e1e199c7e082a10b0e168438c86930e1a19c46c9870f0cf64dac0e380ad19f2))) (q (q (ReplayFast.packedGroup 6 0xdc69c8099048208b41178e25016e0bb407c926f057e34a49a5827500fa29642148d33060234c41e18f9c80fb09d4029845b04ea014c07082b11c7201f215fcd2d028607140e381e31a560b8415f815311b2114c46b46c187321b0475b4611a8ee031430849398a9234aa301c603244d20561f88d2e8deb108c8044695869a34da326c135194d18fe09e8e548c230fc461c45f18af63d622c6c4ed167514f609481b521f913fe398814306fd03b607683e9233507e6291829703fe07e4032853c89af05fca5e433b842a3ad219ac5950b650c86a2f80b30642126c19a8aff0676007a190c3210de9126606d900e88c309c43b9443181de494c784439382860d3a197c21103f10ca62c682a720790c1e22984430e123f54369814324650ace20a881484cb15f47d84259940e085c944406185e20e4c5d7869500c106ee00a8eca833f108c23240a5958640945634035814a3dbc0e180351c5e067c24d81bb0c2203cc8ac81928377067c28f849b04b239947b781c3006a067c24d851f037615b4717832884b300d4052819f0936147c71780f3162a394a0ddc1ad05662d5c230419f814a0b4c14680351c5e0acc13284fd032a03cc290819f1a362ec42a582d30ad615fc30885a108ca1c3c69286e70c823d9417a419f814a38bc0ca80f30a42099401a84fd05a60a347b781c3045a06b489782b31c862ec40cf825904c641d416e856b0afe168438787110d9a06ec009809b127212620ddc61123d214842bc8307210e112c729837d03763e5c7d34307a21214d41e8419f826a44ba052c28d1ede070c01a81ad1c5e0acc13280a516ae15b42b5819f0ba22ec416e830726561194567843109ae0cbc26144d7a82e064a218cf8909fa06545bc8d24860f10c47c484fd032a0c1ca618465159e33fc4f08d2488634ea4194d3b903250c1e8b494591f1213f40ca91030c9a18fc27f419f85660a348978e2f0b962e92052c2b3051a08b4a3d40359c5e1664250843105a60c1c7b781c3045a44bc159828d0aee029456c819501e6148401a8e4327be04d430d84d705ba2bd40cf8329076a17c47148498833f007c17e819e95eb14846c6922d00ce0fbc1da4ad99c5e1664159828d1dfe491426b93de903b02d46c64431a25e08b42cc8431060e172c76885df04ca2ecc57a8e2f05662ff409a917d04c6135c9229103130613fe37186dd103910c614682b3225e38bc5d243079ede0a3427f85d11ede140c27f837d176612842cc912f01b6070c1168e2f04ca177c2bb830907b6029400f8bfd060e10c41698ad90e1e1b342f684331672241c7e48970967310cc48391831856145c40189691cd605249cf4ad99cbe2b642d24431959e45f421889dd12fe2ba42be85170c1910c659c843100723f7488189830c192ce64bb89d510da145c0579195232d10c62188c1b01522ce41998411076e0f2c7934c1b8daa18dc8cb87f497fb039c8974bb3894216648544ba5843a436259ccb3907e9194628a8650973f16548e64b9b8b92453c3074b858a4e126c2d581c1000653240d194c696c74b1c5dc4b57851a152a5a3c0af0292378a3f3c51f1b55152e116920327bd13be277851321e214b42a58b9b0fce47025a1c29b0d692cf6169919c967736d49da491f923e237259cc3e50ae20fec19983d0964b13e45924b278aea15b49ad4b258ada376c0ae841f127e16ca08ec11d05312c7e349866f0d024d0258ace2107192bfe0c8818f003d2bc6133859704e12b768eb828a958318a46a84a9f91c2234414f891a952f080c8314a378b960eda519c8dd02a22422517d1e902a245420a2c5dd02892786843814923d121ce43989e102922a5a514c89f262e222250fd10920f9261e5c3842916ad0d06267834085eb261c17a8adc942b032c0668b64941316f49a449f98a2648aa32fc65f204927ce79785730391038e2b280e318e927be39c8bb8937b0a3c24d81c1066a2e8c8eb8ba69363061c76049a38bbe3a824d0c17f1b7d26662be905e932b106c7ad49938bca04f4246498b9f3651d24c3c2f515e126066ab86298c5232041ff8c7c92fb2d0c60d897d16c603445a3497d98362ce459d497986060dca4bac1eb044125be743927492c3028c1fa495d9116085446b494d8a5a48524a4c3090719251645c80bd11e925062cb9486927f17345fe893b825a04a249ccd8d0d060d941fa47738ada1dca49bc3ed07de0dca497d2b507e90f0e69883c31a7124861698676923f0854448491d99be33dc681854119c9193657b8aff16062b6c4c1864c910f127c42e8fc689ef13dc155834890fb087c0ff44bd86563c3425e4877883e3812135c45504d5127e293849f031e130a42ec571188a36321fbc6bf07ed14e62de8eef2372104c29c8ff48c9336f4324485b88a2375a428c5bf27a521361eb841b2709210e28f9414908305fc001446ba37e11ac812483d8b7e114c55b483b88ae2ada41cc517112920ce24d947490632c9c592482ba81e3c3230dc22d0c360a12413c4a11b4e520a412c57d114d208e2cc8c9c903b243448d87f5235223ea40dc57b280d205673c90dd1e85203e37e8c9c901b15d41178231260e0fd422c80b6901716f4a65461f8b2e187c12c480798622cf46198c35137a30ba3ffc0af1015099611682b304ca44ba3fec6bf21ad1fee20a8ab68ff302cc9d947eb816a) (ReplayFast.packedGroup 6 0xc0622486e885e3061c6df42dfa8e22b5a16bd19f24090b460578874857f379c76c83cb10b50ac627a833484eb00d4049426986563cd420d825b807a010a12bc56d0aea203a11ad219097d083e11694be83db16242c78ae28397127426141c5889a147436b41a59c4239fc84b415f856a406a080c94b130a0a7c4ad40fd9132220c0c388ba81db4dfc48a40e1856a4e02053caa315fa053443f40a389424f0a04fce6301460fe204bce630146029a046d30f06623c32041d431178901f624d81c9031e064499d838b003d01be1f080ed0736442426d406388364cf47ad4061806e026c08c80b680bf246c470822911a1012614b806b0a7a4f02019c5832282134a016c29f1241002e1519020800b08840ca804900c20014005802d262e00cc10a889c805b012403080050a26002c8198880801700b4024915100160854002851300c2440c0378063064a45440058215009200147a9888b27fe105c02f40639102018c444406f8b42161444540638e1e1c4437392ab27fe3d4c703937f061a02a42c090810aca416a016c02d083647a202fc04900c21694388802d23d200142899103255628a420d83d7064a2654138948b1d3638ec4c9402da2a2002c10a80050a260184024888b005a3c849ff402d842a22042898bb51112112441a400b80160014024806111424c5c445400b80920884016804900c2001428985850cc63e2c1df822104e2353c27e836f06c60d5c2638b751a8a351c01282ef00160cfa016c271082e352a002c221123e017c03184fd098e00b40ca827119ba00145ba80cd025e31ea002c36706da0d6c002402d80be247c110827101a2035461e8e3f16e900166868d451a92351c0168313000a0bbc5fc86a11d5e00ba031c91f00c20884031405f923e0184110805f09fa018e1388d4e80bf247c030805f0442131c1388d4f1a960d8c1ab83691a8a351c6a4802d05de001475686a080bf247c0ca805e80c30124169826905a6088427988dd1176247c2c388f7082e352c73d841b1465017e1108032809308840ca938716f200ce1388d0c805738ac9134029802608d4797806c804f108c6d94023804633640198b71005600a45f3803316e2009c69a802319b204cc0978d3918de0d441ae8d31078634bc20482ef067a1a6c30292268067009c69a836b0066017a021c0b7013e0fca019c0271a6a0d8483b4029804e34d40118cd90052046c019804316e20dac7ad404380463364014811b00c230e2019c033004e0f6469a40299d362dc402180271a6a0eb4697802319b204b40998131025e329c69c8d2d18de014c0628c3903da01bc695838f0752021c1028d3305e20f043098bae804f009c01480339d36008c66c812f16e2106ca3b402780523a6c0138d3100463364019812f18de04cc69c8409025a329c02981311a5a05741dd804900522dc404480c518720c146958541040a34f472385350d464dba019c0290046336408d8c3900c63a6c014402780523a6c0118cd9025e00a40118cd900fa30e471d8b71006634bc013947702660d5c69c8d3b025a04c46538d2d00a624e40f1934b034901f60118cd900c72dc4030c0c5025e31ba019c02319b200cc61c80d30d2900ce09783f128ed00a6030803318de00a4697861116e10186014935f1a5d00ce011812f19b100ae097947680532f9c0158033004633645b8804305a2087410f802319b20b5c16f81c700c6181c696802900c24d2c0f285d080c3020c02886a8806700ac5b88d2b17ce00cc1cc860b0d5a1c4c2a081cb1a7a34a428183831a6500ce3018b7080572f9c02780330062341461c80611a7612bc1cc802b062e008c66c860b1d6e04040968ca680c30dbc1ad8d370d3e34c2014c3bd026634e2011c02316e200a463780c300bf38fc61c4029826a008c5b880291872034469b83651a5e329c61c80fb027a34e41b583591a6a0f0c04684710d823a6c5f34029804638fc5b840238286012c06780d51caa30e469b80990c7e34e40118029018204d44118ca71d4e3b746978d3306a210a41c08d348053008c025814301aa34dc31f8d39019e30e472a8099010a34c40148ca700be0fc47838d2f004e0bbc05b86bf006e2f9c07e8061062234cc1c7838c80bf04ec961809907e234bc0608241148a096c940857f1a620bbc01380f9027634b465383c31a720214021814300be2f9c093827500c20c4414b807d1a660e3ca01405f81f204ec6968d31010a010c02f840500fa0afc1778027027634b402980850086038419f80970c02013204bc16d1a0a057c00e82ef1a5a014c0a18b2116461a642f39035062a025c1c784ad095e0e347c986b91a6634ac1708a9281c31a8435186991c8e40d4102838f1f2634aa02fcd31004e02147498ebc8053012c0a181351ca9008e025814301aa34dc31f8d39019e30e472a80850aea15bc2b980e117ce008c22d824104ae08b41178d2d07e234bc0148d31078619340118d39010a03f40308d331a5a008c69c80430562017c03ecd29269601f202fc051038a140c0e38d3d00be083c2f94029813204d465380fd00c234cc1808edd0e4202fc6828503005234a222dc04b0286033c61c8e631ca90ac640a82759a5a008c02880431d7a1a8435186091c8e017c10281c7043a34aa070c04b028618fc0678c391caa02140218e63026a329c029813b1a5a)) (q (ReplayFast.packedGroup 6 0x1aa61ee86a88e2714b427584572416197c39a84fb0bee2d7c47546e98bba16dc054906e8d8b105442b46b995e2376a356c57b104915a672d88ca8ac7114c4374557852a049409a8d530836379c2a1c36112f910ae8d082d7085615a2205c4f3122d0f0e9a9891c8767222410a88d483b723144748dfb1165068e72c88ca81e3115c2de80f10ff6052423381a301e20e3c1ec83cf02662c5a0d1c0f1071e0f3c233845707b22caa078c6b901e22ed42a140f187861c4c27c85950d72148425086e9089603e413985bd08160e2407893790346369c2b1852b036a13941a6834b228616cc1d987310bba016432a86a114d6255c48f81da88171c4c27c85950d721284374844b08ae16f423384650d5a037495f8f850d9e1b546f6852b0d8a1a047bd84df036a0ce413e840b0aae104438f85b30a7614dc2ee821f1ab11ab620a84f90896115c2c585bd0d5a1c8c51182a702923d82391c44b08ae16f49e446ad88963f6c9e48a8c8a87150c35686e9089616f436686a1257e2bb2389c6b90dd22ed42a18539089616f436686a1257e2bba374cb730d7243bc29c86ad122d1b06054945e81f74af407d8e5a8d731ba4360844b01f2115c2de86ad0d721c4c97187310e6e1a84370942a8e27112c22b85bd082a052481d8abd142213e47ed46b9889616f43898bb90d7229ea389c44b0b7a1cc439c86a10d26339c53d46e996e61b0629c86c10d5a0ee448b46c18a72112c2de8abf0d731a842a1c6dd235114e622584570b7a150c29c46ada4161cdc37091a88d53105480c46a3974604dc8f646a18af6392a34fc4210bb613ec2d98af10b751a6e0908ea08d33157434ac2d30b41135e2c38de10e2244cc26b85a08c2b3784893404380860fea304c57d169a36fc2e4821102fe1a0468581f6857f0a9c8f942078c2a08bc1e58451224904762ed8e1b023a081c20e942f286e171c47688f10b122dcc475852d09da0afc46a8b3b25e62222117c41d0cbe39c4766830d07960ce41fd8e3f06e5081e08e8445120e50bca1b85c711e6162c70c8903040e2dcc4804207a5e6223420e852d09da163415f88d8823b10742ed8f53061a182408e82070746114470d865f283d081e08e86090bb61a54103841d28624bcc7a88e3f1ea608bc34c8267057625bca1246999bce056c6c292fa845f10742ed8f53061a3d4405480db022a4bbc1e586151c3622f411788ce8d2b3d44059841d07c24c1c2cb880d293508be6f282a714e2228208ec609023a2dcca16411d8bb60474103d0070522081a08ec41d1ea202a42ed822f023a1a54466411d883a0f849838f53064604749394695914e23dc46e8e5b0b160a7c7b886650286364c8ed848e845f10747028843117623346f288f6823b3d4420e85db29c64bcc0598e3f07c24c1c28f88430ba204742f2826715e208bca4d4609915a23c422687f70c12198e5b989148c134bcc20e8f53061a3d440549229112e08fc82b866b09d61bac6ed86090b2a24621c8c44507ba117473890250e621b9c366839122dd193689d86088c7f02bc3f146138b9621f2308c15116c5182e2c391f68c13146c4d846078656221a274c29709d10a8614882a08c0b13cc83f46038ad64c2a2fec51d226117d67f18384894b129494c41ed8b0607b22c8d1eb0b2115a62df85688be7148ca6145e7a6222aea2a1c4130a8514f62df8ffc89eb16f42fe424d849a480a277c5232991134e28b8f028557129c15544bf893e4ac218bced91bce04f40ad829506da25f405a8139024e04fc18b41d3889607440e991aa893b02bc225919688bf025c641445ba5a606d40ec40e3853e038a206c57917350f062c38eb5054605fc1e043c3829a2d8a1e0d4bd0be90efe14a8f5c877b0b4c72f43af81ba401479c43ad85721ad21cdc52328a50e6640e8128870716843878715070319542fb81df83b20dc494941998332024c01a81de8333249c1dc89d9033226440498587135a277c15190e883330ee42ce892713b2146c0cc8004863b0c747eb41df93b60b4c584870f0e2a17dc289859d0702232c2bc81df10324e545da89ce83bf395c0bf859d03be0c341c082d3223612ac8f4438193ba0b4c4e385850b421c444dd85190af206641c092ab139d0e060e3827511960af416987910f26277c1c189db09420e6c1c0438385a6397c38a85f709dd0e061f084ab225a03cc8ac81968333277425582d307020e0c4ed85990942277c0cc839b01e50e0e4ec89dd23d2395a1c0c9dd04ea0e044ed89df0d2e43c21c0c9cf05a6166425089df1cbe3eb4386917b22f2364c5ce8a1f0aea271c8e1852b1ef6369c8f2840c83bf144c7fd89dc82d3144ca55410b8b7e1724340872324f23ce422f8169177d04262be85170e11041e083851b030e08540ef857d021208fc082810b2449042633786670b921a2c0849072820f061c28d857d0cae197432c8de10d1e08fc11c90730ac2041c2e4407d80fa2e121b1c51710610d6e19283d7109a38a451b433f9ea6466479d433d842a238a0bad1a704e205d219ad45b27510c5629684f123810c4e0998315052a04e45d692fb062e11947078312862f379ca0a83af22010c560998295027204f40928e3f0bc90c4e09983131bce50548808a6f016a04e41d792fa86271194a0283e11ea61e8418d907d0c4a09b2188c0d5165d0c1652e80bd13ed) (ReplayFast.packedGroup 6 0x4160b5935481632f1c2018c0c810b190434b8e8f05e9020e42f84570ac500c61fd80310085020615a8284802310142ee8e050102004420a8b731c361ab40a280831c1e10fc03188a5016222e2041c5dd080a004470d8b73082a020404188a7114a22a404283a308a20412042c4050022105404188a50bba386c4548b73114e228c0428105845e22b2042c45d1159020e70284050bba004470d814516e61ab420a8081010602140589431249e06548a28073285e199408287f10fe620243f641058cda18d433280bd015e044c0b3805d11da041447541679122041444941138002044c71f8310820b125406b9175111a52ec47340d78b7e515a058c2250fde23fc4858909015e3efc2df83dd092a3a32042c083080a00445b986ad082a02041f08f531c0e189418680a90d56259404d8fbf088219ac6f0837d0d6602143f7888f0bfa23a2042c5dd1c362dcc08e9055068d020e2ee84050022386c5b984150102381445c88bd0c7e22ec92787348023189400884051c0a02144b08083113202bc5b9854c8107381410384050102004404289610bba02f40588c21015e020c16c82d518fe035c5e2848900d9035e02e81d1113e3a8c6354083984231844be81051d36020a058c0bd110202bc0f240858022020420285dd1c0a02c40dd86ff1cc602f46358b731c36035c04288a881af398c05e81bb1c3606bc63986ff18d62c3c35f8b730152059c0eb81a1110222447558fbf01ae4cbc24a8665028644fca4b91c4834302f40dd86ff18d638a410e8bc503a231fa0b3c4cb0692324a058ce050bba2dcc0548899117603f470d8e8f1179004604084051c0a1f8c05e80111cc606ec31286ff18d62dcc843401181021f842be8e050fc608942028e070fda07ac05880ab00221fbca1883fb26be05644be4011817a164c39e873b240a10ac16b86c905ee17ec36582490416059c0088e2d034212545b987f083d71f8c05e81e5a8623082040c405010210542ee8e0516e6386c356814503ca0fd47038f5b07f60f6c18683eb09d609e49ab89091172229448588ff092a12c4112902e83cb38fc05481e51c0a101414a80970102177470d84151b5614440f588a9117a242c11282e302b604741028df083d7081c2028295016a02a4040841503d607c4166815b022a229422c8225003a47744658e5b0cca19c436582a7121d07c60f585dd03ca38142028295012e36ac05a80a90102386c0a28b73082a06c422c801d03e2229410281f307fa0d2410141f3921214440f94205961a035458341f389da089424a80b5015207cc79286ba8407317406a8b4e83e7089424a83db227e2944332817f2316396c96788ca83e30a540f585dd03ca381404b8dab0a2202045b982e3023a0c5c0f784ed114e3d7c48a41ef96aa035463141eb880a02045b984151c0a22ec45c8ed91bce11441e58e711181079620280810bba386c5b984151c0a02f406680cb128a22ec45e815b0aae0c5c71f84ed16c902062ee87e70101075e64c8e63189d05162c7859311790206702943125ce02040f885dd17c623ac44f81951112061c6354085a9ce2442040ce05286208140f881d7052a03e410384051c0a0af4630808505360b2c63f808b028a020463581e51d362d4c1df81e918f2192c10c904706fe19ca040c2bd1c0a081c0f882cb18fe071c07c8e271d3231cc5a983bf040607cc04041e5978a31fc0bf872b296607d20a2c1f103ca0f2c0ca8c6b010a0a6c202814523d2112436280ec828b04fc76c408583ae0514042821c83cb06546358de7192a0f3c8f440858d3a07c40eb814503d631ac6308c9101f22d4c04283bf03de07945e28c790412371a0f5c5dd03d636aa102c1f11c0a4b9c312819501fa31ac0608013286507c61028385032a05fc7028405017a226405c829503ae177474c897d1dae00f40b68dab03e24c240f580db05ce0a6c38593e9115d081620281d71c0a1b9497982048dcb075c3568405017a381497388b3128a0f3c3728b1926991b96064869d07b22e2a34ed35f1c7e0fea102c0bd017203f48188cd51c7e030c2a641d7840e4b9c20285dd1c0a0af416682d902b62f8c0eb408181022f120ebc12f028603e40ca869d18d6324463f82050e522f1408d81d707f51a760ca86ad017a251445980fd163a4d322a6c195184230dc05e80fc880b228470288b5044a177470d8b7311f223dc3128f3711150d1e3c88918863302dc2ca93f085cb08740af42e382b648e213cc29502b6379c092836d026a25f211ec319068d081e13c88a105c608f413c85dd0b7616dc2b688ad1c1a227c1c888a31ea60c34389820711490b8e13c85dd0b7613ec4534279847a1ba4391830d04f21cdc171845105ca1c8c2ee85bb09f623dc22b94cf12110b8e11e82e5204a1cc433382790dd23efa13cc5dd0b76381427d88bb1c0a177411e82e50b7622d4391852d0b7a0c3427585b70afe1254289916f0cbe1b943738d930d3a1be47c884d10a9a0a6c20282110d760b8c14682788e6f45bc86686ec85cb08f42ee85bb09f61cdc48a849511fa0894391830d0afa1e4405e82e5121e10542158c8b0e86241a3c8c7f7122a3f047e1916e8e6f3814460473581fa3a3a391c5dd213908f62ee85b70ada0fcc31287230dd217742dd84eb272e381427d8893061a22f44888225030e08f2391d3971151))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c443688e788233046403581db083e0fd2017d2f3005d04865f58c19099e3032017c02f05ee055c2108ff30bb604e4247402f85ee10842ed90f9062e055c24781390bb6108424782911c320ca4090802f027a25f2194c76900a6014402a8bcd17aa369c2818bcb17b6133c2648bd306a62f6218bc5db27090c465e584cf1dba2f4a17bc5210bb610847e9811f07990bc679c879685c74bdc3c242d980a2015426942cb883a0042156cf310d6d0a863b5829d883e0042139c44b08921d2a117d0df026e27ca0edc3e507c20f8c0f984e9003d06e614e8417053a024c0ed8217008e06e453b821b045e112450088cb06aa2a6a117c1b90126076c10b804714ee086c8ea870d1b260a7453c89fb1476176454041b98126076c8ea870f042e01bc1178a79129e06e451d89a90a260992117c09303b6475438686710e1e1b3414e804700de14641178955140202f4452860b04ca0a6c46590df054207041be8a8b05b20f748da422f8e1a1b0c023829d03b6024c03782cb043606e4498920512a506e6023809304361c3c366870d053a076c10481b913fd0826770822f1b0d06e6023859d01260a4413780970382086c13986c30ce20a740ed91d300de02f49028c77135608943058249053608240dc92af0c9e14ac34293ed05590b2e28c829d03b6024c94b90b90b82292214ec09303b6474c10b804700de25445428a750a3211241658a83086228f42e0829c859716fc0ed8093150a085c53a84490a32474c14ec41922ed076e10b804700de076c10d82cb236e0a745058a171266286428c85bf083205444c6934722c63ba214ec2cb042e011c0ed821b236e161414e8a0f1442229428c85bf082e448214ec217053a28340a88e60853b161414e42cb808e076c10d821700de0b2c17882e312c625c4a4c82f685c70bc4171813503b6011c165809304360a4410b859d038209bc4528311155e16fc1ee8417017a3c548218493095a05fc5278c84862323fc28c82f78b0e16fc222841722ed0bc60ed80470596086c10b806f154a2b244b585190b7e111429181c1114a40dc2b884e085c70b2c2c3804703b6086c10b82e305e2146418881f305ee116456484110b7e4f3a188c51900de16744b885bf088a309c8bb42f783820b642fd8d9085e30b2c02381db0522085c0378963154a070479782870446105c7d442cb808e076c10b806f05960bdc1888c1d0e1e1c3433386710d860b640e082f086230a444af81c1050e10640a8829b188d0bde165821705ee10640a890ff15590bde0ed804701b60b2c10d8217183a3b843868d93231a2ad2178c21b05220b8c77a80a9240a3efc49242e3816a36842ba91e285b30a4414382890536088c36542cb8b0e0a7622484f3079e168438b86e108323c4a0edc1db05960b6446589ed14b60a746d742d98596076c2e082d91432112420c8fd085b317040ed851900de15e42c382d90892206c2e491390ce61a047c342d991ea0b2e0ed851900de0b2c2e09297111e011c04982d58b3a0e6a165c1db11963074209829d8e2e1b849e342798956167400241db842e13cc0ed8aa51416292c14e8f6c83b7085c0ed422f81b60df44f94199852e07e4a0b814080df09e4037851b038e085c169822f05aa00d498b819905b20c341658443176a275a16cc21705a64c5c0e3851b2322157c4f3844313ae0f84884912d0de210442d2870f0dce12c42498b9d29c90b5613c821705a64c5c03788a5136a47940a885a524421c62117c279042e0b4c037822f262e208213cc27900de0b5460e88fc85ab13cc38a85f70e1e09e4037931727f6270c78794cd134e085413a89b480df0b5403780f3038e12ac0ca406f976a0b540498b3d00de0ef438782d30a36071c01a880080df0b5404982d30b0216f428d860f00de0b540498b3d038e066401a83bd0e1a364c38a85f705a6146c2218b9d0a4211ac4e98599143e0f6c8f38419138a432c78e852b06724a7a037c2d501260b4c03742d585b20b8c16a82d3167a0bc417b88a5088601bc4d542f7a8fa0b52178c2d5167a0b4c17185810b7a146ca0c860e85ab0b8c16a821705e20bdc465844914750bde171821705e229dca0c81871cb2199433786f30e32312445c42f185c60b5428d82f706220bc44c443118a3615e42de871f05c616048c286f3054e229481e89aa85ef16f44f5918513350b8e27985810b421c6434987150bee146c2de860f233a11d445242d985aa16042de822f0a36011c1698b3d077a183c3868d9310262294408846d08d2384a16ac5810b7a08bc28d82d5008e0b4c59e83bd0e2a1c642fb86931026229423a860e85ab13cc28d919d114a106410d859d217245ec290945084370a441f091fd01de086c3f591d6859f14841d883b700ce0b12166d1d7276509e69d388a4845f03e402382d30a364c5c13c822f0abe0c34169817f045e03e402d88a505970b2c45185bf1dde2282165c3e11ea610442d287170dc247ea13cc0f9008e0b4c98b851b18b208be22588a4843330f463d80c516e9082e28b8928840f15a445242059d064e72101c6a703fd07ce00e8523095206fc0e841f194622bdc5778b03065229b20f7c01f23ae4c520f5c2d3153107968ab819683af06b4167826283a30e3428641af847222920d0cb93142a07ba0b3cdf1044e23420a2c7ff1255044e91e924115c5) (ReplayFast.packedGroup 6 0x14c02880e50fa6111c087407982120394150807902221ee422382a101ca1ee43b585db00a6048420e8f85056214b43b441118ed60424029805700a201540f1844703c2069c79c83af0cfe0f6c31a81110152402a0d3c76b0bb6069a0f1c0e50ec501e6072876300f204220d3c1a71e950786029805707ba01440d9c1470c4d01e6291876b0542014c02b81b321f20a3c03c87b70cfe1b4c79e41b3888e014c02881b30daa18dc08741b380a6015c02a8f3d0366069c3c693bd0f9906ce978876a834f0a3c3d5412185421eda084c00900761d4407280090e9e042c36981088217014c02b8f3d0e9904263b585230bb619fc78081088077039400482a100a6015c08587490eae1d3c78f803b0daa1d143498681021208b477d8eec82170a84072805300ae014408587d70f7a053431383dd0f9d042e072805300ae0a840858ee50c5a37b478f878f08960c5c3188de10c6e039485a8009024226f40d387d48243319c0bf9133075a1e72085c0e50542014c02b87890f723c7c36a8637093903963b680090542042c090874901ca142c3d380f10f6d039609082a1021600243a4844b0b7a1ed477385150d660392090c05300aa042c0908ee50c5a393c79c86330d6618dc22585bd00ae014478881a70366142c3d7849b21de17ca0d9c7a900fa1f120d3c57b217d048608585bd0012015c02881210a1601f4139874b0eaa15ec28c82611e210486004810b0e8e04243a6868113dd042e291876b00120a84029805102161d243dd85db1e021e9c3c486b70cfe18d47a88bb501521ed422681108217148c2de876b0012042c147850b00fa43e43e187d90a321d44226857b00a6015c02887030b921acc31b83a120e20442085c76b0012042c3a388cb0f0e15f42de805300a22ed43d48515089a1c2431a811101523d42085c05300aa3ce4340873924be1da43b58e190ec9042600482a100a601543a38f390e9101e6150807881cb3d243c440b180a2015426980b11bda194a058c5bf00a6015c0178555086501ee20d8458805f014402a80b0803702cc0f740098ed60a84017876500120394084801b0ec642d40288055088601ec01d87830f2e15f4058c517214901ee221805300ae1e943b880b10f0900ee151805300ae3c7c72e92a0803701ec08581c3045a165c01d927f00360f4a01dc1210216165c03d8291007604a40d3828122aa186c250854a807701ec090810b045a165c084829100ce00ec1fd91e3026a0a0412e85af0ba248bc21c41a780f604840858597052204ac0948b250502186c2cb854a824301ec08581c3045a165c40e80b50ff1042e03d82912239042610d807a81cb002403d87770f7603943dc93d10f6a147422487890afa1ef40858ee681cb1eec00487770f12110c2df805300ae1ef4058c1090da63c7a03dc76100a601543af876d1e720a7c33d868b1bfa1d9203accc51952133c65e400980ea02c45ea805100ae002409b8c028013015c058805100ea002460b81e3068e0d541c68c12801301d4028805701620d1c5ea81371806078c09a8bc306aa304c0f484090802302c608834d180e14d400482f50a4e41a2004c05100ae01545f9800900f6131c26e84d517d2305412184af034e2f8471a81e10bfe2fec7698359166d02c61aa834703c601d4058868700a2015409b8bef24b201540288687026a2ef45fb8dcd17e210240f440b186aa0d1c0f1807500a2140c05885970b2a0aec3b48edd03660394090813503f103961aa834703c601d4029805117ae2f6c1c68bd081630d541a3850300ea0a5c029805101624a540728bd717b604a45e885d301520ca2072c29721123a5403a812d01ca04ac00f803d289107e61df83a281630d541a381e300ea01446e690091292092c09a8137074607a41df8b0b178e303460480b1080e07e417b87ba83f3015c58983170db611e40fc87c70fae0e5c30643bf83d201441c68c0f08122f221d1c051180a30045e084090f961f3c22a87c884970d541a381e300ea014c0288bd717b60e345e8824b179d0e362e981e90fb6114c3eb435583c611921a3c07500a6014402a80e71ea90ca63d882ad0f2d0bde3ed829f119507a63db87cf053e1eaa0f1c075052e0466074812702663c1a085c6b3215d01e63d386b70f1101d603581c700ea01e403d805300ae01540f181e9023207e43dd87c30fa6232c28a84451e72042c33f85551ded07e6029805700a2015458983170d5e3c4419487b483d31f6c17b87c682330a5c08c81e3216a01ac0f487c30a2a01ac3e187d3088a0a5c02980551e5e070411682870f3e04c4452813b194247e40618c5283d3014c02a89f303824b646578287026204fc65084711961078e08c806b068e0f64035805300aa10c41aa81e9071a32bc65d81e703c604fc0fc438d80a601541e787c70f523ce4340873917721efa0f4c06b03d20f3c3e3829f0f5107a614b805300ae015465f8caf03d2078c28185d11966330c29f8cb50b5a33021aac05300aa1ed43d384490a2a3bcc3c443478232019421887db1d9e1eec029805511963ce414f86810e72497c3b4838b09420d1c937938b08a249f4971879e868f014c02a81bf195604fc78343298f521f046f78f38862f014c02a8e4f062e1ee43eb8f390f590c5e7278ded00a6015c02a8f1f08663c6c3d842f780a6015c02887d70f9e)) (q (ReplayFast.packedGroup 6 0x1a5202bc05702fe044403c8b9900da00240b2805b00ca04842d18411086207cc14781c1168a15cc88a81c880f319ec01d8053016201e41718786816301b433d80090d2a16143c686b70f55015e036800902160444333828f0336015c3c2823904462e9a02bc667033602c4088852300da00242c38d8f2266168420884eb00ae011c3ca849b00fa4a74962405782221b3402b843103b60fcc0f9822f22ae0bec8f040b1833a043c0cd81110cce00244de804701610676087819b0222070401d82bd00121674028805500d609bc5f6419b80da199c00483bd0d2a45243cb410f80da0024085c10b0cf6199c01d8053021e4bdc35b87848217042c34a4111822201b432a800903d21e0427985a10b0a1dea088c6550076014402a93a902fe134c036866700121dbc89982390d321dc2087c78722661e62085c67b0cce014c02a855d04fa08e43c3406d821e0444036870d1b26070401d80090f1a1e5c2c2810b05360a8c35a878480af07040298057278210c43c5878d0f1e111492b411180da19ec01d805300aa0bc43c3410f80da195401d805100aa134c3b740e586560cfa036c67b0d6e1d7c36686670caa014c02b805100aa043c0368111033605fc11f82390152159c79d80e5036607740f787c081cb014c02b877901ca1df20cdc11100da043c00487110d9a199c32a857900a201549d4805b21f6066c0fc90ab0ef233843be419b85223cec07791fd016a02cc8eb938f003d0446036810f00121c4432a857900a2015408893a900b60a440f190ab0ef21464955877d01de47f4784920723ae2562088c30d0caa05fc0cd832b0221066e00486670472159489986550dce014402a90ab096a0b4c3b841118f0206cc3e2406d821e01b4088833103290446333806d02fe08fc05482390ace043c79d81110ec61b3432a805300ae014402a84330b8e111c0ee873e82230fec86b852105220654046809d0d06508c152409d86d2109a036c521021e199c0368333000643ec0888389013a401c05a8067127d0276366865500a6015c028805501390446333833321f61484366865500a6015c0288055033651e401b8f3b013b0444855877d013a1cfa088c05300ae1f543aa809d888e10ca036c52100da0f8c9248387094e0c7c1858351076101b601d8009021e1954373805100aa086c2b28225033a070c036906b0d06085c18682d3013a000411b84b503c102760ce81c30d06014c02b81110756309411b8ca480db06740e1801f016601b40e1801f013600ec15e80090b3a014c0288bd5179e140c282826f17b6499c04e876904aa0c420cec2250aca090c12e824b0d0e026c00f93a9033a085a12ec05300ae01546568ec90136136a125c3ab0006085c0ce801f016601b210bc2170011090e1128565001241ac121824b07561a0c0ce8217842e1e8a125c05700aa342411b8c3a8487014402a8bdf046e00020cec00905a600640a584a918ae0f440ce87690a5600ca10dc10f0076002433382bd0b3a08ec054906b000904460e1801f01d63c5a087c03b0e321a4c33381c102222e8c08788048223199c00481110862043c02d411180761c643498667022205fc1878575044615cc11d84ef21650446333800902221b3411c85650ace157476281f980a6015c3e280e50fa907be2e3843283d30b6401d41e38caa00ec028805503c3134c3c041b380a201549a840e5888a10ca01dc0090ec200ec0d9869501261d9c004803b0366168427887690eb613ac072805300aa147c849817f1be612842758235212617d43af90ef03a24b1473f41b3801216040d3c5850f9d04860d3800881cb00240728121034f161c2c2879a824300240728761012600ec2d094130ecd0396004803b077a1e5c3b08035001200ec1de82d30f6216948b282ac81631e8c899879480771d84058870f01ca0024049870d1b2619ec01d87a30fba161c0d387af03820484085829b2361042e2eb8f910215069e029805504fd048638786cd0cce002402980570f2a44cc0bf924f00b61f642858f1f0fa9042e295931f0ed100ee004809301ca071c3bf870d1b2600ec295810b0f0a1e5c15f8787021226f45c2933b063a2bfa085c0e50e1e042c3338111970a043e0bf91c71751042e33d86b70cce1e649d5913282130704419403b8936002404980e5038e1c3c3bf867b02122cd401d410980a601543c2879726fa09fc3c3403b8e1e1ac433d862f00a61adc084803b093a042a01dcef90075042e9be874682134df446540e58012024c07287810ee24ea4387866702fe44cc3b740e58a2e0024049870f0caa014402a81dd02fe4ea43b340b18ec21d6c387803500f319ec35b875e80770c84a0a87a91dce232a004c2a10ec2002401d8758801300240288055042a134c32c868f028e0b1a017c6791ce50026004874100121d5c004802f0e9e0144150874900761cfc02a84d30ca637b4085402f80120144150874900761cfc02a84d30ca6393c35b87470cae3784017876b07c23d440548fbf0e8a4554871849b0ea900be004875700f21d3c3a8876b005e423c139402f8b7a002415087490afa00ec017873e80f30a8400487490ea200ec39f8443016100ee01d80090eae0a843de80e50fae014c02b80510f9e0f740d9403b80760394029805700f21f4c084862d1bda3cf43e54109807601e408482a10f76) (ReplayFast.packedGroup 6 0x18c38785790a2e4cd20e2c4ab00c61c542fb82d31516145c18583968207096c1aa890500c6241c3878667069a040c11b81c512e22cf45728249a75a00d446541c5846e040c1aa8905120e16f412d80630e220b4c701824900b605fc9308035149a20dc0e289428493040c1a2423782060d3412d8355120a018c48385bd0e22380c40b88a5124a07141a289b88207493c08181c7069a096c1aa890500c61c542fb870f0cce241c2de87111c060af445288670fa21b6455782490ba60e844658207055202a4a2f8ae50c0a08dc87543a1806a096a124c0630e1a364c387867b120e506c7c8852b15ce4c7c01a81b50491040e291825b06aa24141698907219614ac1a680630e1e16f487881030d42370c1cbc3d515cd040e291825b006a0d341aa890500c61c3c33d86671b86229443388cb040e2b9c11381030ea64c7a1adc92500de27421a6c25b006a119c2f68355120a0d6c12d82d3120e0e5c930817f00b643cc05485bd00c61c3c350906b069a21a21cbc355120a241c41b838d8a7229621adc355120a241c1ad881686ab21dc12dc29d04b62412051c52b0145096e1aa825b069e241c2c085bd28260e5ca2f8331166a48ec42e80a907e610441c68841222d0e361c68906872f016c0bf860f0a2a26e47d58a0c86ab096c1a78355249e156a1aad45f06622cd405494a522f24dac23f425b869e241c12d941306aa0cd41c6c817114a0d6e29c89c486ab16042de8829144224d428b93da84b70d3c79a832b0836096c9d4434f808e24021a6c53915950d1e2ef9384868b0d6c4ca43418cde0b8a19ec241054a011c4258a870a6626ba160c1c30466446415a42a5854a511416082410b0e011c2d0870f0cce0a947e0887a8583090402389e5054b0cf41518241008e161c1608341068a0a94795902b20b21cb439887330286199c33d8675123e24240e38347027e4a447c388cc854b090402382c1068a0d041528fe10286457c22889090546161c19f853f242e0d1e2ce8411091a0f5c02d817f22663da2152c2a30b0e1a2490982a4868b161c91f9023001614ac152c2410682011c22886930d1616f42bc91bb05c60a921a0c0470fe10b061518241008e161c2bc85a10cee414c38787190e221a4c16087f108a214ac2de853b0db20a9615288eb2726240219ec2a306790cfe33286671b261a2c9d785d6867b13c47e6433389e20ccc1a291f1220e19d429f8e0a86673ae470086810a7e1ce4a0d42778b0213c418e85372042506c4d78a0314861cc4112867b220e0d1413b43298afa22aa18fc3c506810c7629f854514110c5e276840a862b3d1445f4311853e3662187c0db29d1030e2bd85c90cde1b8c3398fbf05463ccc0618d98861714b490040518a5a162414f805124bd0bde9218143053e0d3a178d06101150b8e28a8acc85b315f428a89a100ad0b462be91351bc2085a0c2c0630e1e199c0c28e59128d0b0e9a18ad5113a0e0c44042b584664e3a124ceb91195035e3618671044a035c05e8249099a103a0f0c51503c10ace28a92d085630b4445242ad8b7e483a152c5bf25bd0a861fd83690cc20eda141c6df08f50a068f481a284d7145402240838106217c13588648347068c452427f82920374159427d91523964467427b8d7236da10dce3d2005022e87a8f2b078e0a8c11286930cde17ec16082c322663744045821a84e7165c27d8dda84c30fe46a091e084ab4eaca098faa84970b4c02242178b7e3b0a019c52d09da1254289824100c600cc18a8e5712421c5454b86ef0bee190c26891bf0776023c10b423585220a920cec1870339072e19181ca84170f8c74f41858a26082a095c29101de2eac79140e58a2e0276031870f05a615e43718fad0309018e1698e5f24b61a52020c2d302fe092c32b86fb03be071c71080e5038e145c0bf809d0a3e0b4c0228e7f1d0200f4020812b067e018ca17412ba82a095414885d10256121c1fd409d9c42126c28f82d302fe01140728e7f046a00f4020915907f617b404e922e81cb05fc13082d301c9098624d851f03a243bc29a92d284bb210c134425585a6238c93088c28497378438886990471011620685590ac23932004c0090089090e0048646846f002496d421b8012404a10bc0091f2907e600485e283df0cf444b41e996962d720f1c449079e145c7d9870300ae14ac32c817f08b5078622486d70c2a015a0d9d31d122d069e14690c10505067628d8db0833705240a38a8a82cb13cc99441638a2a4a5a0afc4f302c5049624d91d9261e4022090caed1c322b92088d2111119043e0a183cb25dd042e8638f3480a7145c0a680528163469c27e40799afa132c6b6406d852a0ad4073815f024a049c96b8f9316cd01762ef92a880af0f3c28a800321260c342758fe7041a3eda02ac0a90091014e99a922280a313fc114403b9382207c02e892a8013002402b870f00f21db401d875d00ae015402880530e6243d4295937d0eb10156028800900761d7402b870f0b0e1684278876909e6014c3988781259644dc3ee4051801200ec3ae80570e1e161c2d084f30d16085491f87dd001200ec3ae805100aa134c32b84d70eb5014e3b680570e1e00240368e5f00a6015401d80090b0209ec02b868b0a7e39ca036c0570e1e002401d87991cbe1cc487a868b0a7e48fa02bc06d0012015c03cc3bd034e))) (q (q (ReplayFast.packedGroup 6 0x140c0da837d1d36016400583db07ca0fb46c683d1289a05b40b983b921a61dcc0e88271068e0b2418981df114a0a0499788cb292a19ac0d98df30cb210940ee8c271a45077e00581df03f3115422988fc83bf110c21686cf0e22018c5bc86191a45074601b8042839f24dc0e2ceb306f506ce00586650cde37b438c842d00c62b3a037c92300de27220d2c575276e38920cdc32506a251720c0c50b001504460c88aff016e3502087c00b01061a5c223840c81870e0c44b40bd8cce44cc33d8af912f6232c98287070e4a073c212826480fb3c649ac40498b2e16d2020c50b00f9002e020800b0842004402488d88017010414e80c3120e1194024804100162a0c54589ff08ae105482e80bd147e0a4420f8097192d030e02488d910ee0102024c0491145022e2de80c28093022c08881510092241c2de8041030e043c0c090730d16199c8a9841f047e50a48e84181895601240e3800b008204444838151030e477c0ca88c9052208b44ac841f24d2066a088c08b11fe01240c384ab038e0af40c08195022208841338d0c8303010420e8049030e12ac0e382bd0b2e376c2758195022208846da8d0f0d160b1c0a180d525de0db45b4410f844a0a8c33440498302043c47f800b021e0af402482970116241c2de857d24d223cc2898415241a087c917806b0a52080c378419b9a4610544794049821e0124483897312e211944b48e6b082a06049ff81951a45060620f8040821f043c4464165861a197a0afc4211f05043e087804082430a7c304410fa5e6002a045c90100932dcc020c041120a043c02488b711b2161c45184d70e66241c1e0906121ea022c29f8f9e809324040208048821f043c480800b024216ac48280630e1e199c9d4817f114639644644121911a0104002890500c61c542fb870f0caa0b4c09093a902fe077a090c04111b1043e02084ab009300140208049001605fca24852303e636b40ed85e100f7368403d4049914605944824041920a010404989070092223459e88a280932414020851304ea493c46489050082024c031870f0cf60b4c483800b1146043c879826502fe02a4024922e8083228c0908901120a4ea40058843120e0104a0983350772288450b90b714490486480888d120a002c19093a902fe149c48385ab1086504c72f87150bee04849308a4d11962d7c1ce852d061a3f5c53141218e2a17dc293800b0642241c45289b9079e0e7428a91bf061a3f5c4e9410f920a241c45192611191028e72f870f0cf63ef40519304802f126c28f8e9d03a20bec00b81a500050436295852d036503c62de85790e1e1c3438c86e31b261a4c7cc941a81cb113405dd41304d5002e072800b017603c402d817f04d20d3c43489d10207451c03140bb81ca03c405d800b008e0b4c4838ad10b7a2bac9cc89b88177002c02382d301ca040c078805b0176214a081c00b008e018c387866701ca02bc11f817f00b603c60e283448017043407881810016040c07889ab015e043c4a980e5021a386454781871d1d03c6078812102be066c4c7415f8242144c0058147021e039408681030b2e376c9ff811109d60b1c34586e70cce12cc99688a2824303c4483800b028e043c08680e508ce04846ed859702bd03c6005814701ca043470c890723120a8c078412189d613ec090894d12e5066e00580af021e241c2de80e5126a146c0c38999068a5072005c10f021a200c48380e51c3221ac2c48103108e205c29682150b1a002c43482731051043e072810d1c32108448381030d3e07e4434884710d6144c27685890a5a066c41b829f0452043c37b419b833604320fcc10301ca3864210890703f226ac4e981470b1214b417f822905360a8c4cf898f051e165c4a0824d041d0606081818083f302bc483819b03f2051c7b888c883f3040c46c419b81ca176c923410d81ca04340cd81c589c6106c21f419b821a0d14072410d93aa241c0818a9110da02bc0a38f7114ca46245138e030b7a2b7c55982e30a2a1a4c596810d20e60a6c24c89768157168c38782651c22113c05581f881e30bfc4e940e5920e23fc0cd810301ca28fc42380f11505066e47f80e50336205c4cf89c501e2241a0cdc0e511fe1fb40e28907029a112c2be85bd00a6066c11b822b062108de1c68a6484571454113829f04563dc4334817f046e52f473689770d822aca11bc10315de018c13b8e5e8337066c28a8237053e3b5211bca61064e29320cdc57d0b7a0534225819a838b0534225857d0a26241c533819b86222322072c9070fda039408188a323122362072c0e5116d057e5b98a2281cb1fb4072815f075a22320afc9070b7a040c0af89d5114a26ac029857b16e627420afc5bd020615f40e2815f1092112c0838b7315c9057e08185bd0afa07140af819a838b2a440298ae88337145c2be86e30d16040c0cd907303032dcc546415f8206041c46c40e580c61c4438781030b3a0b4c2bc89070bc216f4072815f03020d6c0e288490bd2041ca1f41c58d423e5c4b9418185a6040c2ce80630e1e178448385bd01ca057c38c822d038a027428881030d422a340c08ae4838b38cc2ad415f902e21a498b815f1c66200a072c1030b3a1784072828f1e9d039648380e512e2200c29c896881cb241c03187190d261c542fb810305a60714423886708ea03920e2c1c50b7a) (ReplayFast.packedGroup 6 0x31b2058c03d00b20f5c0378005268a3fdc20f8465016a013c054819500160f2c05880c5169204d46c680cf01ee2dbc06a8d2281ef001400582f50d2e15ec747823f0a2619043358de109f248d42fb82170a5647fc2a740cf99ae327c2148cd0818b088407691e9145e115467d8ce3082a2572058c03d00b20f5c0378005268a3fdc05a804f07c615c41ed80a9032a002c11083cb06fa0e9c96c80b101da47a45178fe921ba36e2058c465083e2d2409a81270b9a386c4c583490a6a02160428b6f1a22341c68e831f1a4d01be01e805907ae0f2c43b808301623d6c70780351c7e002c054819508ca01bc5bc8acf16de348c06680d518da04bc66b406f85a6018c38786670502375420c806f27ee3f2c52f40b1976a002c02c8411010621dc01e83d7079600d40588983292a06149fb80ec8163002c2df91030162110ca4f800b088616fc567872e81630a04337871900c62432041c059064a0224041914d06d22cfa044c32517ea0da426240838a4a43bc01e8e7f106501fe8778059064a179c1b483f304ae2fd201ec32500b20f5c03f803d0822107c1a88369048a09c42f38089094a087c05880690752363498c80828163166413885e71d7640540fa871b1e76020e2f68082811305741388f8926a633ca041c00b0b7e0574232809d19e207ac6be403d901a2ea4192852900b2383c7ad807f011210fc1f98571043e00dc01e81ff0b9a51e41be8fff07ae057400580a90ada0f6c1e580b104e2386c2d984eb010617b421686cf0d9a378436e820708f2211423e408380160bd434b80830c8215ec22385130d1a3e9446940b19eb610fc01b832528f20df41f985711ffe00c4707800b0b7e02a42b683db00b20f5c2db85ed0366119405840898a5201ac14b86f1043e080a03fc3250a520a4c01a807f07e6367c044806b0de2080c16d8d9d15c102261498325006a01fc1f98d9f0a52383c21a805907ae11947ad80a907b6022443b8031087e1c6c2f6803703fe51e416d8e4506fa06cc058c20701622b3c20c809c816335dc5c380d519e101fe02c836b08220224149852910ee0f5c1e5807f00d6031427480b1159e0bd416985132122084410240c580d60a4c08c40b180d60a4c294846509d2367c10282db1c8a2b8409a902880ff0164208808910ee0f5c0628bb50bda10d404e92f500fd02760678ace80ff0c9402c83d710ee02241b58369052614a46cf809d071e002c2f6846501ee3aec0ff837d05b639140588bff19722e1c6b383df00fd03de06283ed0376016443b808906d60da414987fd1b3e01a4502809901ee41f47c440f79afa2e5464d82dd24ed0316192805907ae21dc044841106d60d441b4852907963cec1fc800b0bda10d41ed857107ca031456780b106fa0ed40348a05094a394a062c46505a6018c38b86e1018a033e7e882f4818b31445ca8479018a3f6447a409d82fe1c6c79d83f908ca0f6c2b880f705a602746be8b9518a20b740678cfe81ef17b40058529159e02c41be83b503ce3b22044c059064a127c42e8e0d06d2476202cc32500b214a482294211d3601a4044944d0336107c1ba87fd034a13f424f945f140a026407b8e6f02ea043c23b856b03ad043e27e8529021d05f6332866d1b261b842ea8e1710fd05de4e58863168e29720bac5290c06469c087c1e7106503de02c80890a520c94a108e9b289a107c0cd837509fa106c92e81748113022400590ef00b214a4a108069064a18ac1be90450ffa010c0d2841f083617b4250907d075a499c1ed81a926e605fc0588acf05a60272058c5bf085a1b3c6f6871100c617c443c89e315ee2d1c536409d801616fc56782f50a26043a044c3251bb101661928dd900160c94290942107623a6c1be8387034a01640e280b1132a0fe41ed856d0ae23dec044906d06ea06548818edd09ba05f403385ed146a027405fcacf0c19022602c832501620fe42b88f7b07ca0f6c1fd84110a42508474d81c5017e265401a83b1070e06941be800b071e13ac1ab8177098e0ee44138ab1032a1194808907b05920b3c83a80f70bda04bc0d98089050227845b580cf100d05de19280b100b20fe42b88c2c81631484a108e9b00b2071419283b101624b4c98e8f7d1bbd02c629094211d360c941d88387006e073c1b9841b0a02069449b85770afe0dd4275907d082214ac0548059038a02fc01a837d001602c40bf81d103ba22ac11f86651b2637b40bb918715f907760318e230e1e199c36690e12296081a0e8cacf21c21a5a044c08916f203b48f484550505073e7598edd06f60fb483e41c5864a14841d88387268a3fdc20f8571126e07147bd40bf80b20c9429083b1070e508474d80bf1c1a0fe401b907d03360dd40e78cfd0a1202641388602839f0e1c19283f9006e41f47e385010162065437f81bb0bc21a6a05fc059064a14841d8838728423a6c2b88f7b017e0fb40e740bf8a42508419280bf00721a0c0b58460817f15c48d38004811333246678cd319ae2d6c6668c9f1996080417780890bd5016602c81d1064a0fe42b6934507f614841d885050a06508474d80351d02369c8d380bf0336377a0e8c32507f24d14290942103a21a0c002803920d507460b9846080b30c9429083b10a0a50841c38e9b006e01647068ff720fa066c1ba8e810161016629094211c7600dc19283b10a0a)) (q (ReplayFast.packedGroup 6 0x11741ee93290312060c20b814f0a5e14c40048fd8828b432417b89b681c7033c7a682970a2613cc00189c314ae4ca472d817f01520d0c1fa81b5090e4f8c775403394ce002c031870d1b261c3c2bc916b01c61254019870507ba2ab2071cac514a6432455440ab80c61c346c9811f0006033c0a2803303b602ac27480e314a62aa48648a7c81c739d483e40ab80c605140a48003023e119c2c0870f0dce1c3407c851309e6002c071802d0f6629d44d4808da65206240c1808d082e02aa0a4c2d5019d0516067859d0736047c06780031386018c387866714ae076c72d80a91e7d04a679d800a823f033c001811f0252011c117841b0862076c1fa83f3260e07cc8894129875a033a08fd255019d046e7bc8ac4821f043c45240e380062312016c0cf0a46018c38c86930e1a364c387867b0dce0b4c0018e13250a39cc01680e308a2050c108852b09663a540bf819900b5046674d81fe821f2ee44db40f794a639644df40d79cb61f92067c279095602fe00180ac817b10ec005409f9e0e002a046c49705e617ba044cd9301c502162bc86e31f5a4a2a03fc30d2556426c005407d9cbe1c346c982f10e3101be2888e5280cf019c30e91aa80cf171c0bd90e70c6218d46f08691047e074c163402f805e4a3a02ac28f2799010e42e82608073454445888dd113a486c46f4037830e1932015ce591cb605fc02a4003806e000c20f80111fee15b4015815e806f000c20f80110056099c001841f002200ac01b803905760c9404f9345016a3fdc2b6909f0b7213e4027944d06a6509429a89fd13e227d40d88415274900e60019345016a3fdc1f1807f24fd00de001841f064a00c4008815d0056027c00882670bc9000e01b83250a4a010c87791d900060da4a108e81106500de015808d006e06e4a13807d176a50fc569800b0b7e0c9403385a322ee1c3c2888084806f00dc01c80438a4a01f419283f31eb6010c2b88ffe807300dc8778917005616445da800b007201f404680f7082201bc43a8a2d15ae3f041ee80d70cc901be2088037176a002c01c807d011a03dc8be802b02ee114c037837d1bba0f2c1b4808908f241b40bf90ad0db901be16b86a5029220ba01bc02b011a01f40378513006d02762df80cf016100de2908bb5001600e403e808d220645f42df802b006e104404e8709017a1b1c0bb8e97240a20ba01bc07d176a02348be832507e63d6c02183db006e0ed41be80bf001503de452881f134a09fc4e540cf8562051405782d1105d02c68fc88be811b14844ca83cd006e106c21f807d807200ac192809f00fa106c4ca83d71bce522c137811b0576023412c8ce91906032c6af408d932a0c9429083d7083643bc71f944c80fb00ac192809f00722ed400580b107f60fe4208857100fa43bc292808d27e6469c2c8826d06de0da40bf86212842191408f84650bc2409c7228acf0d2e08642bc859f1f76151c3888217119502f64658a2d15ae4f9457e407d976a00e419280b107f200ac2328067019e0a546d4806b07b60fec208800b220603dc0dc807d0e1e1c5c38886cd0dc202f410b85111b2d02f645280bd145503de881800b130607c407b88cb271a0b7c516932115f903de2df8307042e272c52e8fcf12d902c601c8bb500561194058806701ee033a058cbb508ca02c4054802b064a027c01c800b21de14949f98f0d234e16442cd826d1d3205bc2bb83ed289a0f2c9a7810f159e2bcc6468d6d080623ea087c5a10e1e1c5c33386e1040e2db4221824681ef00ac5da806708ca00ac192809f04da323405a804f170e03240aa8cf0819f0aec06740b1864a03dc29080b080cf019c56740f7816a02cc01c806b1511033e13782591ac1031613682ea80cf06e417a403980720314192829121ae019c3418235026e0ad2033c29100ce039c09440c5864a00e405980b500fe1bc440e801f070e0f2426d913c816302d405982c5076901fe05a829103861a8c15a4039864a00e420d8995068a3f1c9c4944b07ca073201cc52100fe0c945da802b037200e47808ef1016243bc00191d9282645c40bf870f0586199c11f80a9054102c619e943f05ea20b45158a1b140605349cf40398b9a00ac0dc8325176a0b0405890ef000604248ec8193229a00e41b4942081634b54005943f05ea2b4c03e870f010b199c3668ad310e2374c1e583b106fa10b48c7856713924aec4304083983a37ac104407f805623ec45587f5121a3aac45f406f93c628c457b8adb1d5621e202cc9f714d247e201ec8fb037223da015c03d00de020c015908f000900ae041803d00b201bc1eb8241064a002c03f815d000a06549a2841f0b2e38a401880b1010a40b427c85cb076a11940628b4904a60abc9a98cc9198e2d6c0158bdc810b02c4192807f00b2020c037803d000a107c0188ff7268a06ec71480a90ffa0f5c1bb85ad0ffa0d240188575032a0574005822128f206b472182990572119483a8135018a0a2c28180848163020c037803d000a3fdc03f93450376165c20f85b90eea13e40d6407f80de02c45b9827100fd02c600585bf007a0164037822107ae0f2c0028195268a3fdc20f80a9016602d42b8857507c6013c23280b1028606dc08a812f003e04c49618b2720ea05cc5d08b33019e03b48f49151110a39ac221829f165237e2067c465032a03dc5b78d23019a) (ReplayFast.packedGroup 6 0xcc0218017245e527417484eb008900ce01e80090056119c5c787df0fd21474019404381de023201ec02b007a145c29c888a807b0024015844b0067504c7d64009801200f445d8915000600cc02d817f005623ac2248579114e44cc9ab8de120a900f601e8035005900f600489150b0200cc3f8802b000623ac224802d11ba0cf40a688bb05a63eb47828b4312c900ce0048915006600b4148802b0012000c47584491e321c5c370803d001603bca00872d08f6010c14d814311ba0a1c0938e8101e5010e01e800b00663c643868d93005a00243968f2b0536413c45d403d80663c6438b86e10012000c475802b08aa196a019c419005500b60198009122a00b40048033119a00f438786671cb205fc3868d930056000c07988f71772237201ec02b08ce16740318c1d007900ce016802b08ce000c9d4817f282652b42d2870f0cce39644628449017500b6001889f113617040158163114100ae021802b0066018c3878667005a02a4023806b000601f2035c0430066018c3878667005a02a401580470e2215e444d85c10db2000c44f402d805a00cc02180630e1e199c9d4817f1e6a068a023c0d70fc1010e001804300d600b401980630e2215e403e889d113e1b642de8559075a011c496407d8056016c0bf8103006501ae016802b0066018c38786670fc21fbc001810b00b5010e01a8032805b00ac0198009114e1fc40168043006a2332021c0630e1e199c109402d805600243f888a70066018c38c88dd005a233458f8914805b002446e802d00561fc4019859d000a245402184470301010e0318b4301e100b60158009114e00cc169805b285a05fc9ab8044805700cc031870f0cf6199c38882d3001216742bc802d114e010c46e8005052e00ac475910d0016245417b8431119900ae03187190d261c3c33d8667001200ac03588cd1bfe382435a4043805a010c2ef924f1d8e02b2016c043108600b43038042805b0ee4001949d275201f49d4817f0066018c387866704fa00b4932407d8066018c38a85f70e220b4c2bc808d01de01f2046c29117563aa203ec00b298a4aac44488d5061623b2021c03300c61c3c33380090b3a242403e8043237a4eac0d140438086223c004890900662294031870f0cce4ea4474817f0a3a068c11f824b015204ac91740438012242401988a500c61c3c33393a902fe063c0c881a3047e02a4021407d8012242401988a500c61c3c333824880670024019807d011a024c05188a5121222e4465890f054e135c33e8733260a0dc4a0d40a3852a16742ef815b0189024e046803300fa02fc0498899115a226c97488a90a3e504c0514093817e000c06f80f2811b00cc004924f011901f601980090156024c07c924f00fa2422049c0ab006600240468e8501262cd4079817f001215e445d89150fe223ac89985bd068102ae01980ab018602fc1468579134603cca4e817f019e037c45688810fc216f422684c10c723eb40da831d09d6147c14d81a681bf05fc067825501ca1f8a067c89f04aa22ca061c009011902ae019800901560236452808d121102ae2ce94388127002430388a680fb16ac30387ee806701f4019860700662294046c255117101f604680330a3e01f444192ad23d6011a046c033113a0954458407d8b0e09544408047a8264ea40bf8382806700242ce88a711760014112800911ba0a942c381c7052e245403e82a3067e0ccc11c88cd02fe0704042402d80c61c346c987150bee0b4c016925f0a5a4a4c442402d8b060b4c06140098af2002402380630e2200b41f08032808f00b400180cf03b6011a016c0cf005a024c0dc80471b423f1c20d8297061a116496a81bf01be021629193cc80673384005402d806616741388003005a016c042892f05a6018c00483f9061a033c7a6912307ea00cc38885190b3a15e404692ab00160a5c2918241038e184ca6080650046086c6a181bf028212042f0408d8006016c16980630e1e1b9c00483f9061a420424980cf052e3d340198599225a15dc309823100ca0c6c00f4085805a000c02d803305a60024255859d016a09c4042830d07e2448c0558d79011a13f2055c41711f202368968458810b3f1c06783ad00c61c3c33380a905a6002428c820708923b7c0424033800603cc016c0090a320b4c031870f0dce05fc25c830d1f8e12cc2b285c30cce206c0d740098012033c016809300c61c3c3338513000609d40ed8033225a03cc0bf8e5701ed00ce01680cf000600240ed84ab03ca03ca016c4f30006016c0bf93290006002404980630e1e033c13a924f133a45749b6400989e6144c001800900b605fc8198c59005a0f84575402d8a2613cc001800900b605fc02380630e1e1b9c25c830d0966124c08f8c592066395c8ab83f900c61c3c333805b02fe03dc57586bf29c9002600180cf09e60a5c00481b908364b540ed85a11b423f1c38a8459061a17dc74a81bf1b4614ac0bf832f21d500260678f4d0006047c055857500c61c3c373870d01f216742f084670012108c01988c500c61c542fb870f0cf6199c2898003005a270c071811a8067000c08f851309e61ecc53a89a92252023451d40098006235406780ab023e13a471282ed001615d47a6859d0bc2000c11180630e321a4c3868d930e2a17dc387867b0cce0a5c279803301c60514525899d2386)))) (q (q (q (ReplayFast.packedGroup 6 0x1211ec10b0546047a036c23d0b9601b2128cf7703b108f6a0a81bc8387007c0e18237a742143211ac51b0af6061c1018f4702e9086600d80ee824f006c02940ef852203bc00b87eb052203bc11b82b522223bd2040c21505120a140da829b236500ae077802a80e30a440aa8bad024e006c03880810aea08648eb402b8522174401582b5046e08f411a90bd003d08f6148801b0016091c24282451fe100ae14885d1046e0a4415a823d175a468c00f813f005508f60aa85e0846f08dc1208246837b006c0024157852203bc00b8247056a1fac120927e81cf036c8d080ee8037039c14893e7037a08f4148815727962eb400d801d00f608f20dec575052237140de839900ca363211ec5231b5a49442f0422f879e033a102c1af275209740d7403b834e084c01d41af840a3a140e88009016e01140d78e8e840b493c05b800903a212540d28f890012014c7e28044826f08740ac823d04da0b8409b809e8403177c0ac82e48193032459841b3840e08ea05bc0a90836354c2ef815900ba124409e8542804f0cb4275809504b616541ae834b205a172c05b8571002e363426f84e5004e12949768ebe816f025412d8251065a0c6204ac32d012900ee4cc803a8133084c0d940958656098412d800904d6025417d83a52742106c250801724fa02dc9278098816f02541d280090af60f2c18680b700fa03e40298f57028102de12d809505f60e949d08017094249f41178260812b00242bd826104b60f2c275830d00060d7418d834b012a01f407c80530b7a3fb41388140812b00241a5825b04c20c6c1ae826b09d60254939924f094a02660898045000601f407c804304020104151833f088a09a47df409584b60d2c1ae836109d602549eb84a504b2081204ac25b06960c6c1ae836104d6131c1f780b701360264123907d01520114109826d04aa17940998257130e033465b8d771ad63e9404a4271a4e61294117c22f000909ae2898008840b09b431141b380b606cc102425b84b60982134c0a904cb005c1fa426180060f6212dc35d0656098412d88a709da22a212dc4eb1f12376c2bf825b09d64e8c05482cb0bb6099413486651f7d09a61658d93122a418446e4265953a43b4580425b89d64e8c05482cb09da096a130c32b09d63e246ed8597117a13b445d425b9152237c48c8fbf05460cfa12cc019094a030212bcc550852323212acd73170203540668ceb025e321a0c1c183019e114c06b424b888611140a2419d82b6057c07185bd033902f61228247027202f2124c0170179002e21e800a848f110400542458712002a074c0e9001509061c5800a847b118c00540f581ea002a077c0ef001508de1f3800a846b0fa40054081851a0202112c49b044908be1659438845715ec670406d82aa01b2105c323041508a62218850844b147c27b421b8af627e210cc4a70479085e22e81748213149c08441e7879e056a0efc103089207ca03fc191038a01fc0ef8213089250e408141df81f216f40e281df00ff073c0c88035011a011472c8de10cde13ac2e081e700122edc2e4807f0892040a109c0030282113403e420f8fe2229c4848b471199077e0e781df008908266de81e4840f089c11280ba840b016c8fc80aa8407056c0c3815e80d344ac6334029851e0b0403483ab003e1a0c04d802884030104021808b01f107d602080f9011a2a9c03141f3800601f20f8c449154d07ae784800a80cf053403340098012244a04ec009013902c600480b080b3002402c41e780120ca20bec00902f90436004810c83bf002418a403b801200ea0eec00924f5044e004811282cf00240b341d780120c120e9c00915310406004810080bf002402f40a78012029a0e8c009122d073e0048b78839b002454f40a5801202920e2c009107106e600494b4836f00242e241b380121ffa0d7c009230106a60048a40834f0024a2c41a5801252220d1c0091305066e0049472833300245be419180124e1a0c7c00926e9062600486bc830b00245034183801245fa0c0c009143905ee0048a5c82ef002456b41758012272a0b9c009148d058e0048a1282bf00244b3415b801227020a7c009155505260048a7e828b002455c414180121fd2095c00910b104960048874823f00244d9411b80122692085c009132d040e004890c81f3002448d40f7801225fa079c009130903c60048a2c81cb002455140e380122b1a06fc00914e5035e0048ae2819f002457e40c5801228e2061c00914a902fe004894a817700244fb40ad801227a2055c0091279028e004884e8127002441f408d80122342041c00910fd01f600488ee80d700244b64063801223ea02dc0091255014e0048894808f002440f4045801222aa021c00911c1010600488be807b00244314033801220ba016c57d00a500ae8f7800a802f0f840054009802e00f44608587006600249d4802d005615e402094a50b421c3c38a87110d6217dc00188970a2e23c45af852b1dfe0df41cf87f700865312020c32b001100f60198017112e00249d4817f005a0b4c03180350e1e1c541c088e2806700b401580090082002c04188fd002f002401680170082002400b802d0056002c22a849b26fa072429590cb09d6049200bc00300124ea401e802d0056005c3f080430016115487883b91151005e00493a91db605fc016802b08ce) (ReplayFast.packedGroup 6 0x84c0cc80a302e6011411380af1be100160028001806600045d885230401000602280590002005c01980b700a602f40d382130069014e03a80590002005c0198137007744b403d40358332059a000c033249e014c01980350bbe3b1c000807c806b00042df8033016e084c01d80350006069c0b3815a8077000c10980010b7e00cc05b81a70162056a000c045006602dc28e8445000216fc058400180660564019838f0b7e02dc15b821d220201cc01d8001027a017201dc0330bbe087415b82e70b9e039a000c195039e00ec5ee8001177638fc064407f8056084a02cd24f0065015e06b92e3030100ce077800300ea0ee40d280330496015c88180e08067000c02c80ef00ae069c03a83b9220602640cc8097015200cc05881b3036e01fc0404099818a056a019c033012e0264001805901d23fca04cc1150266027a04bc059002e00cc14a8da1000603a477a405980660a540778017012e0164054826907f20d940aa826d0c41016602b80ef008a081c001852300b206dc040823b00ff19946c98e4f01d611240a785d902c5016603a805700064b340d280ef008a081c0cc8df08067000c02b80ef00ea01fc02292cd034a00cc057805880ff01d41dc8003034e015c07782130332440c36b80dd018a01fc04c40819196112406140578006015c02280ef022615f40158c6700ea12840e492cb0a560274040802b04262bec70f81830536005c1208eed22ae475a04ed2cd034901fe0048213030e0274052405780ea015c28892ad0345015e001802b01de01d402b83b92205015e03e807f01f202ac10985bd0206015c0a040ab80b603dc07980ab0b7a078203fc2130012073c0788fa10df206740ca81cf020653340dc807f00e62f92078c07d0282018c07c810300a613d42de853f0c7103be01a81090a3e0424291810b021203c4004819901dd042e290810881e3000c00b85110496148c07841098006039c881819900c601f407c8103296e20ea078c1cf01e1039e956807481c307d408140dd81c6053c0a28163154e030a062c175015a229408d81f10215029600b84b68103035c06780831d56031203ac075024a0cac11291d880eb04940708045249e0cac24f80031d6201d442e93a9021205fc0cc892f07e602a4208808115fe082c120824b1332060c0b5823f0cca19b46c986e10cb60292040c0450656127c42e83f3082202a40848199275205fc29580030a4e07440f680b30136084c4198503133208fc123816b030605f203ac12501c20cac25f81251d6203849278125008a000c24d8ef91dfe0664073824b033e060c9d492d31d0206d40bf832b093e217462286fd03a238dc03a815525f6036c09a8df3172e14b406f407581522c4404d89990a2a01d404080dd0255039e9d4817f0656127c42e8003025209041f980a915fe1044059809b0426027c4cc823f08a205ac040866d27d6039a0b7c22f01c503861028125275238840bf851f0656000c0f981931cfe05c40b793a101c204a40cc80a903be085e0d38999008907ce00181252752388424d851f06563ffc09493a11ca506be1f183f2824b03e40d7910303a2018c081865103e503c60228dbf011900ce0418033024903ae06780eb01e107ee46583cf018500ce019803d20ba024a0f3c29f0b7a1724188866f0d020e4a0f2c2450a42091c2b88e528397072c46541d9848a126c28684c3076a3e3c00986608397053404941c3842a15848398e910d1613ac333823902fe061c8498008837b036c228809e82d714540a2411183f605aca1a4085803244b4060406991f21174a06402982ba0f0a00dc01b010a07042918ba90ae6143401482330aea07945cc402980d20e1c014408b81160112042c01b051e07044de933b0222021202cc2131f4a066402c416d846605b45a2409981e616f404c41498006126c9d48fff1cfe38849d08e9c824f2e242148b8c803f192400f411f85fa0fda086c15f02b6030c0a2814902a208540ea40ef808a014c03e8301020503ae98282bf036a043202bc70300ae1acc0bf839f29621302073c12505b204aa040c515018501c60f388a480db05d446b806b042a2d32015c0130a3e0102009c041002605fc0e5801b0936130c19b944700560a440368ef50166070a036c041002605fc24d84c3066e511c0e580eb0055004e09385170006004ca0a825500e2036c01a802b030601b4452817501ce042a036c5bf0afa172487b82ac8027010401581270522000c00984450292056c071833b02c608b404080ef01b61b5439c814f1e7a11742c5837d001a1752009c02b0b7e049c1488013015a03942be8f450b92031411680ee8027401c020801b0bc200ac148806d023e004a075c0eb0385047e2be811f0082006c2aa80b5037a4e0c8eb41bd8056049c148808101b603bc36a8217085d03be10a86930cba0942036d0070bc200ac2df81270522172432e806d0152266408f8f8d03b20a6c7ba823c80db401c015804100360a44009cd4100263bd4075849b0385004e009833710560fec2618487282d01060de8003024e002400d8035043201b4020851b04ad01b6036803501e200240938219030e44cc03681450012006c6f0822b01dd086603688a502ea000c10c8453006a096400181e684b301b412a801b00821aa4077425785a203ba12ac01b049603ba036c01b00da)) (q (ReplayFast.packedGroup 6 0xd60978001002a2e0c64480cd0043107c6ba4015802a33b40198d7501a238fc62040158002005401a801b000238fc74d815d025e24fc098804909f2187a00ac00100363a6c71f812f1d32013c9af8c411912345400a80211aca031c0488d7508420d640ae8d690356048c17780231aba308c1214035883a00046ba8941006a31047318c89019a38fc5c1403581a2031c676812f191100ce20f8000805f172c00b820902f2006c9e6402b8036238c016890f115a00bc01587f7007a00cc01a81570152234c0a881ef03a900f62df8157101500d600d802f112e238c456857d005a243c01982650822054401a800311e100d6224851d1efd00ce00d88fd005a243c2298443005e238c20a81ef20f100ae00d802f112e23f445688e3005a243c0a6844b015e1054033802b0ac219b411d402f800222b4016890f00661fdc01786628067000400d88fd11c622b42be802d121e054420a803302ae005c469880b1bf64d3446088f10b2e0c8410494488067006c016890f11fa10544718151115a15f42df844308a620f481d88f106422452016c001006600b42df801707e60c3413280a90ac200ec48a8e19123245bc376866f047622b2016c0010076176c48a800311e21464456802d1e9a03b470c8919006a086a01dcb73000100d60008003023900ce20e8000805b006c00087f7089a0e3c057827b09f200b448c8e8f1f4a05fc63388d2805f006c00188f1089a238c0a380af0a3215f447e8415005619b48c98708805b006c47184ab032a225c9bf81ef04422c6c083402b8c6a1b8424e92a31e8606f2013c01b1352043c4ce401b853a0002009c40311f100461558348801b33fc671853f1a01002600089650022257448f857b000200449a983b323fe0f3c11440058b7e4d5c9ee400180020014303800880030034000800528aa0022006c001000a002407c92cd160a074400d81d30a5a017a004c043000a002400b8efd0026084c00681a7004e01c40c4816f0afa16f42e48693035241ca013c005004e0ee40e84027801a004c013821302ea229402380ad08ae05347dc920a804f069c10980050afa009ca09868c804f15f4002800101c603cc06780a70386078a009c00527523884002800900260cac0944013800a147c0068013033205fc00080b30152002400b80050e422bc40c8822106563bf425e8d45021a03fc6a48395042d003600480050a4a0cc40ec4009838a00242758eb10009002600480050a3e052479a4009800600bc0e881ed030600242be80ad00e2472a004c5bf0006009c004802b005a0f740c1807f001900b60ba8177005a00f2017c3b90009003638185f70c1a4a4c1be800d0009009e002806b00b6057c07983dd0afa111422e858b0065002607c8005004e00bc004817b0236162c1ee845d0afa00ce57d820d0c1900262df8001053e01b4a05857d001100be013806b017e016c2be940a804f00040028213088a009c035815f017e040402d858b08ba511c6fa822702fe4102013c44500c611141098005001201740bf9447005e053a004c17508ba407a002c0090006010c07c8005004e00cc0208035088a080c061805d02b500d607c8005006a00cc020826b008600242bd940b011900d60138033008209ac002804301f2000c004814f00a601ac0bd8175088a08d46df4027808a009c1358005006a000400d81cc804f001400180730a46076c7e3807b063612a40df8236800b000c0d280050002006c00b802704260a5c01d805100ae01ec1cd405781f2010c14f8001002e006c8968085057609bc0cd8c8280a3074407c80430002006c0138213052e00ec02880448077005c109800301f200ec00480811f8e01ec1868057225a074418b84951ec5015e0008074804f02240418103008603e4004857b0b7a1c7c6c98027052e079c0224027802e3f1c18d830d08364c1c07c8043053e16f4004852300fa009c9818059013e114418b907d00ad0226041804301f200242de80010036005c465841b1f8e4c1c186831b21ca074483e808b0175020e000801b008603e42de8003001215ec23385e1010607740fd8df91e9a072a041c04301f216f414f8043001215ec8fa407d8af6172438f93dd0d020222017c215005d010e000804280a7035c14f817a806b000400d8199042600242bd807d006a014c06f910f02f501f6004857b0002235c05180e50a7a05ca039c001073500ee000803b000a0e6c019403b81f2020c0398033000a0a5c02280410012024c04a803b00fa074204ac0010226061415d826f1bea3584398866706fe396c241908a8077024c01d80328127000c01981db0009020e00280330006076c00181a500e600140228033008200240008f3f1b423f1c054830d0636396c33586650dd6364c03d8083209612c40e88523037e41f40c28c74810701140398f3f0152396c333868b0cda17e47e3841b08a20ce400084eb012a4004246804b02864a1406c83ff11ad01f60b28fc680eb061415d800104de075c22f40738066010404640638006030a02ece590cca364c14f90c301b6018c02cc58b1bea114422e809e805f405c017845108ba036c04f40338002001400d8003042606940198045006a0234004857b0332172458f80f880a7172434086d71bc203ec6cc40358002006c0cc82130106063c0498523024100ce000801b034a) (ReplayFast.packedGroup 6 0x3a022c075001d00fe027800e805300a4007403d808a003c1f7803f00ee0d7c024803d0166013640693b2808b40040018045009701cc00a404581120f6201ec05f02660242011c05b004500e656089810c524e6a01bce9b1c7e24ea011c0330045009622288e88047003c024802300e201fc03d805f27f2000c40681db0aed008e038807f00f6173402f93f9002a000c40683d9004615dc71f8024806b16f46fc804d08ae46bc020402387f60fd490481170149006667a803516c10056024800e8027003c1b9804f06e900467a68964801f00cc00a800f00f6021401e835f0ada3f1a007c00f002a0d4c01b8003011d003e02280830102012c2e6856f00e6004401c833907fe0144011800f027e14d44ac813d0025003e01b8083001e01e400c8d4c80a3012c0398083036100e601b80990141004602580730102172c01b8083001e23e40568d4f007200446a340398106132c0d88022806f003c02c4019912608540294015810600ac007808d002a0214028807b007a15b401c807b09160fd41f9808b08a202a418681432056226444188bd006e22ea00ac015011a00ec02a800f00b200ac0ca801900721ab451a80030126343481180fc812702b405580a70a8213d2046c055001e01cc0258051032a025402c80150032024c6a68d190156000c04683cf28dd024e09f813d012500660078195008a016423791e91a26028c686400f801e025404b82610031028600180b0803300640418534803302641b9800f01063a5400c8073065a0c6c71283d28133020c02a400f816e003c09a8097010600ac09e80c11cc602848068535250630fc04c8b7e816f04ec007c097016e020c29a808300aa003c04192af0025025e02180968027008c04c8c831ac6356c0098d5e812f025c1b38e99001e0fcc1fd856d0ae215d41f193732635025e74c80810b96173408c400f801e02e49768043017601c404b803d020a50d205dc1b10173010c05c8073007a17342e5804b00a2044205cc0730176012a007c00f00e600f402585cb0b9a02e405dc05b1f3502e60fe805b0df9003e0d88071007a172c2e6800e816f04c409d85e4811f0f640228083016202dc05c8015011e0eec05e80bf0a6a04cc05d80cb027a323a05fc5351afd02f600a8045016e150405c40bb808a33c409c813f194633a409e809318b606c4201871d004502e66a6813319ba04f40658c7a816f02c402283ff016e11bc47a40b1816202de1ec80148163351c2a485411ade35c402d853481470ffc0564045808a020e02d8082808b01146bb85350086492c0cf83d902720792022c04511f200ac22b890a809b02b422b80aa808b14d40268d7a803b01ec2474007808a38fc0018007008a00740588b50803b001c051801d20ca2e44019805500b6010c5bb401d80660de402d801c814700cc5c580a301962d82051c0b90066005402480a3101a04c413140b1802a398c1278135027a028c5ac809f024e0c249d0405586923a9c0d7401d802a01140d692ff003a0d2449b401b8036015201cc01b007102be00d8872815b006c4ae40ab803647fa053c01b0765000608e8000814b000400d8b248147006c578409d803625d204cc01b12dd025e5cf8000812b250400040938c3e0002048d1250001023600d915081174bbc00040899bb60002043ce1b000102166e48000810736ec00040818b76000203fc5b3000101f62d6800080f7176c00040778b52000203ac5a7000101ce2cb800080e31654000406d803628ea035c01b11a9019e00d8a7a80c7006c54a405f8036057202ec01b135d016e27c800080b3006c11040578036236a029c01b11bd014627d8000809f16c4000404b8b72000201ec5b7000100a62d78000804b0fbc1bd40078002001c022803d083e00042cb8ddb00960dec1bc803f07de0be40278e250aee128c18140078002011400a85b109f2001c012804b25fe06b41f7801d1ced009600080150b620142003c00109f213ec2758007004a00a427386f90aa615442898911009b14b401540299152229c289921f1ec9009600d8015004a0584014863b0c7a38d4300804d00ee3a2a014c01b0002058401284fb002a16c427580070052063446e81c70a2e08841b18e911aaa050c23992ef23d100a6000801b02c2009400a85b109d6001c28980290316071c1108d550aa61c04349889d01aa0b1a014c0010a2613ac00385530df2199c37d80150b6213e42d4804b1fd608ec186822312f1001e00380290002006c20f801500a63a2402b40539a3e014c066812f18d1015e04380251c622a5a029cd1f01aa334a014c00100362dcc0018045002a0e1484c819515e21c6c0ed8720800f08440228029000213e400a85a9083e012c0288f9b000e0fcc1b9857107c63acc76e850e800f0fbc00340519a7e03540668cdb025e31c2027c01b26a6372c0ae8cf5019a317a014c0010036107c025804506f60de41f7803d0b2e376c40685771d4e136425180288093006c133404780364d4a022c001083e099402293a3033e313402381f911e9011e22e802a808b000420f83fb06ce2d04000841f1896033401a812f183d010e00d821e807b006c01e40418036235a01ec267002900d606a80d3185100864538e711151002e09f800a8033000411880190b2e06b412f813b24c500560008015170600d467680d50041))) (q (q (ReplayFast.packedGroup 5 0x46275801115421174463401389d6004c22289bf133a00444e1401389d600ac356868d1151004637b8aa1053e1174020400d800a001c00a8073006601fc0018087001a007407f84370ae215d4a71932504c614d40294005802a001400980b3016a004401980730099004600280130152000c00380870076005c2df80110032229422192311136229400f89e500ba18444e4401f914a15ec2f88d93003e009c1e78020803f27343fd89c28033007c00c88ca803f110c7d2857d0b7e231c2298415241a20f40364011800e004200cce5b1bc215f40b492ab11d1004e003801500e600cc03f800307f600f4196836712fa04d4393929a800b00540038073006601fc2758003010e00ec130800504ca0fec1fa85bf10aa0c341b38571008614d437a820f00264c9c28885068027067c02f8069015e34046718541003100161308015000e01cc019807f09d6000c01d880d00260c341f7832d220a372c00f8263001621542bb820f0926001200fc0070376021c0d640138d7e00cc003808700620d24009400da07e001e00a8003009e01ec0148023001a067c00382651c7e010c09e81e90a920682006c043007600dc00f802b0072015c20a803500f6162c289857b009e0114014800d041245340cb8017246a14ac0128afa801b00ec01b801f005600e402b841500b6015403d80230b16144c2bd85cd009e172c0ff81f71d36018c474802f19fe003429f850315f61114124402f838e105403d85cd008a00a4023814702a601947a3802f08b1018e67180d516f5016e03d88a500b20654055918b1a2100d603d801f007600ac01c8057082a00dc01a890b072223a201cc5cd00f60114014845708ba005c132809f04920fcc983813501360bec30b8e25211a00bc1a48059015600e202bc01f0046015401580370a2615ec027807b008a00a46c18cfb008e13b40a8880d11d2242c9fc857707b6005c222940b1e8e0ab418788ca80ab00ac2de801f006e15ec03d806b00ae105441d400780f600a41ec819f04d2001a01ac0450052005c132809f260e026c026401f805601ec47a80410b7a00dc289857b0b9a01ec02285cb005205444728449079e0acc188803508a21154463880d03d6027c00b811f01ea4c1c00f4037807623dc03d8037082a242201bc02b00f616f401b806300ba019c22b857d156d00de453807b121215f42de8151269a23aa011c5cd009e01ec014802307b2017c02a803706f1006e29181c1003500f601e82650006008c37a853507ea15b42ba8571004604c4097801504c6014e7cd850e807b0c6c01183491c7e00f2007c24d001d0146129800e809f01f4007404980ee) (ReplayFast.packedGroup 3 0xe007803f000a001c006949700060004024803b07de4bf41b3832d1b96006c004805903d1003e0008049001a0fbc18d832d01660b32006c007010e00ec01f800107e600348038291016a00540078d8d002202746e7819500c237fa008cd8d02960002006c03f07e600342ba80490006001c0438001002a06ec018837305720f640d694e304c5003601f83f307c6001c0438348800b000c01f803d025a0fcc1f18017274215d42b88007010e000409882850b9e394a000c005005a005401d8007010e000c039803300fe0034002803d1f8e005c2ba83fb1c7e25e41e5857107c64e840378013015200440008fa5119d)) (q (ReplayFast.packedGroup 1 0xcb41fa80011b1a00244be80510295002601f800307f600040b6828f0975000e00683ef00020124196800f276215dc18d8003220a002c123850515b9) (ReplayFast.packedGroup 0 0x40198007009601fa000c03f000600141fd801506ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27729 : (runProg 6 (evenMask 217) (s27729,get4 s27729 0) p27729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h76 h79 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27729 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4926,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),Z5436,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z7002,Z2196,Z2196⟩,Z3352⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,(R Z5607 u127 127),Z1487,Z1487⟩,⟨Z2486,Z7245,Z2486,Z2486⟩,Z3596⟩,⟨⟨Z657,(R (R Z5166 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5856 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2757 117),Z7487,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3832⟩,⟨⟨Z869,(R Z5297 u127 127),Z869,Z869⟩,⟨Z1893,(R Z6842 u28 28),Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z7792,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4231⟩⟩,⟨⟨⟨Z35,(R (R Z4951 u90 90) u127 127),Z35,Z35⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5481,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u100 Z2285 100),Z7049,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,(R Z5646 u127 127),Z1558,Z1558⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7295,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3644⟩,⟨⟨Z695,(R Z5197 u90 90),Z695,Z695⟩,⟨Z1744,(R Z6409 u28 28),Z1744,Z1744⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7558,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3874⟩,⟨⟨(R Z940 u20 20),(R Z5333 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1949,Z6888,Z1949,Z1949⟩,(R (R Z3093 u28 28) u64 64),Z4345⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4978 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5514,Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7132 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5742 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),Z7390,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩,⟨⟨(R u79 Z754 79),Z5222,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z6743,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2888 56),Z7639,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u117 Z1058 117),(R Z5371 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),Z6908,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3131 57) 62),Z4523⟩⟩,⟨⟨⟨Z269,(R Z5023 u107 107),Z269,Z269⟩,⟨Z1392,Z5560,Z1392,Z1392⟩,⟨Z2418,Z7198,Z2418,Z2418⟩,Z3546⟩,⟨⟨(R Z623 u15 15),(R (R Z5125 u20 20) u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1653,(R (R Z5810 u107 107) u127 127),Z1653,Z1653⟩,⟨Z2661,Z7440,Z2661,Z2661⟩,Z3762⟩,⟨⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),Z6788,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2944 57),(R Z7738 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z1103,(R Z5403 u90 90),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6953,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R Z3315 u120 120) u127 127),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4932,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R Z5442 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z7013,Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u7 Z341 7),(R (R Z5062 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1498 u125 125),(R (R Z5624 u107 107) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2500,(R Z7252 u28 28),Z2500,Z2500⟩,Z3614⟩,⟨⟨Z667,(R (R Z5172 u20 20) u84 84),Z667,Z667⟩,⟨(R u65 Z1704 65),Z6079,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7506,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3840⟩,⟨⟨Z884,(R Z5314 u90 90),Z884,Z884⟩,⟨(R u117 Z1905 117),Z6869,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3029 57),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4958,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1245 57),(R Z5487 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z7077,Z2310,Z2310⟩,Z3443⟩,⟨⟨Z440,(R (R (R Z5083 u20 20) u84 84) u90 90),Z440,Z440⟩,⟨Z1568,(R Z5720 u107 107),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7329,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3661⟩,⟨⟨(R Z703 u110 110),(R Z5202 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u100 Z1751 100),Z6589,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2818 126),(R Z7568 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3878⟩,⟨⟨Z958,(R Z5341 u90 90),Z958,Z958⟩,⟨Z1954,Z6892,Z1954,Z1954⟩,Z3106,Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5520 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2362 62),Z7158,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3506⟩,⟨⟨(R u12 Z551 12),(R (R Z5107 u20 20) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1633,(R Z5789 u107 107),Z1633,Z1633⟩,⟨Z2620,Z7399,Z2620,Z2620⟩,Z3724⟩,⟨⟨(R u12 Z771 12),Z5230,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6750,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u56 Z2897 56),(R Z7692 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4071⟩,⟨⟨Z1077,(R (R Z5384 u90 90) u107 107),Z1077,Z1077⟩,⟨Z1998,Z6916,Z1998,Z1998⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4591 u107 107)⟩⟩,⟨⟨⟨Z292,Z5030,Z292,Z292⟩,⟨(R (R Z1442 u84 84) u90 90),Z5570,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2455,Z7210,Z2455,Z2455⟩,Z3566⟩,⟨⟨(R u79 Z629 79),(R (R Z5141 u20 20) u84 84),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1657,Z5821,Z1657,Z1657⟩,⟨Z2665,(R Z7444 u28 28),Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u1 Z828 1),(R Z5277 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1861 100),Z6795,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2948 57),(R Z7749 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1112,(R (R Z5417 u90 90) u127 127),Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z6965,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4938 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,Z5458,Z1182,Z1182⟩,⟨Z2242,Z7023,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R (R Z5067 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1536 126),Z5630,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2506 u110 110),Z7261,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3618⟩,⟨⟨(R Z677 u30 30),(R (R Z5178 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6247,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2772,Z7519,Z2772,Z2772⟩,Z3860⟩,⟨⟨Z909,(R Z5320 u90 90),Z909,Z909⟩,⟨Z1925,Z6877,Z1925,Z1925⟩,(R u57 Z3033 57),(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4965 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),Z5497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2319,Z7084,Z2319,Z2319⟩,Z3454⟩,⟨⟨(R u12 Z454 12),(R (R Z5089 u20 20) u84 84),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1579 u15 15),Z5726,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2581,Z7340,Z2581,Z2581⟩,Z3672⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5209,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u106 Z1755 106),Z6717,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 Z2834 56),(R Z7590 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3882⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5347 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1971 u110 110),Z6896,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3117,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4990 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,Z5536,Z1372,Z1372⟩,⟨Z2401,Z7170,Z2401,Z2401⟩,Z3524⟩,⟨⟨(R u12 Z559 12),(R (R Z5113 u20 20) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1640,(R (R Z5795 u107 107) u127 127),Z1640,Z1640⟩,⟨Z2634,Z7405,Z2634,Z2634⟩,Z3738⟩,⟨⟨(R u12 Z777 12),(R Z5238 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1849 100),Z6759,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7714,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4095⟩,⟨⟨Z1088,(R Z5391 u90 90),Z1088,Z1088⟩,⟨(R u56 Z2046 56),Z6923,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4621⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5036,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5580 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z7222,Z2463,Z2463⟩,Z3572⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1666 1),(R Z5827 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2671 56),(R Z7450 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3789⟩,⟨⟨(R u65 Z847 65),Z5285,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1865 100),(R Z6808 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2961 121),(R Z7753 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4195⟩,⟨⟨Z1119,Z5424,Z1119,Z1119⟩,⟨(R u106 Z2177 106),Z6975,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3326,(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4945 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1203 u20 20),(R Z5474 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u12 Z2261 12),Z7035,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3388⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1547 u90 90),Z5636,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2535 121),Z7288,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨Z683,(R (R (R Z5186 u20 20) u84 84) u127 127),Z683,Z683⟩,⟨(R u100 Z1739 100),Z6335,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 Z2789 62),(R Z7528 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3864⟩,⟨⟨(R Z915 u90 90),(R (R Z5326 u90 90) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z6884,Z1937,Z1937⟩,(R u121 Z3059 121),Z4315⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4972,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5508 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,(R Z7097 u28 28),Z2336,Z2336⟩,Z3472⟩,⟨⟨Z493,(R (R Z5095 u20 20) u84 84),Z493,Z493⟩,⟨(R u79 Z1591 79),Z5736,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2586,(R Z7359 u28 28),Z2586,Z2586⟩,Z3684⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5216,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1765,Z6731,Z1765,Z1765⟩,⟨(R u56 Z2881 56),(R Z7594 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3886⟩,⟨⟨(R Z1046 u53 53),(R Z5365 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z6900,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3121 u122 122),Z4439⟩⟩,⟨⟨⟨Z247,Z5010,Z247,Z247⟩,⟨Z1388,(R Z5551 u107 107),Z1388,Z1388⟩,⟨Z2409,Z7191,Z2409,Z2409⟩,Z3531⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5119 u20 20) u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1649,(R (R Z5801 u107 107) u127 127),Z1649,Z1649⟩,⟨Z2651,(R Z7413 u28 28),Z2651,Z2651⟩,Z3756⟩,⟨⟨(R u79 Z794 79),Z5242,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1853 100),Z6774,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2938 57),Z7730,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z5397 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6930,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R Z3234 u64 64),Z4651⟩⟩,⟨⟨⟨(R u7 Z307 7),Z5045,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1470 u30 30),Z5601,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2475 u64 64),Z7234,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨Z652,(R (R (R Z5160 u20 20) u84 84) u107 107),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5842 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u100 Z2700 100),Z7482,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3827⟩,⟨⟨(R u65 Z854 65),(R Z5291 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1869 100),Z6835,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7764 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4211⟩,⟨⟨Z1125,(R Z5430 u127 127),Z1125,Z1125⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6982 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3337,(R Z4921 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4929,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),Z5437,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z7003,Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u7 Z338 7),(R (R Z5058 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1495 u125 125),(R Z5617 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2487,(R Z7248 u28 28),Z2487,Z2487⟩,Z3608⟩,⟨⟨Z659,(R (R Z5167 u20 20) u84 84),Z659,Z659⟩,⟨(R u65 Z1700 65),(R Z5862 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2761 117),Z7488,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3833⟩,⟨⟨Z873,Z5301,Z873,Z873⟩,⟨(R Z1894 u53 53),(R Z6843 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3020 57),Z7849,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4952,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨Z2295,Z7051,Z2295,Z2295⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R Z5652 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2547 121),(R Z7297 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨(R Z700 u110 110),(R (R Z5199 u90 90) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1746 106),(R Z6411 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7561,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3875⟩,⟨⟨(R Z941 u20 20),(R Z5335 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1950,Z6889,Z1950,Z1950⟩,(R (R Z3094 u28 28) u64 64),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,Z5515,Z1358,Z1358⟩,⟨(R u62 Z2351 62),(R Z7133 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3501⟩,⟨⟨(R u12 Z547 12),(R (R Z5102 u20 20) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5745,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z7391,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3716⟩,⟨⟨Z758,Z5227,Z758,Z758⟩,⟨(R Z1790 u36 36),Z6744,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u56 Z2890 56),(R Z7650 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z4061⟩,⟨⟨(R u117 Z1067 117),(R (R Z5372 u90 90) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),Z6911,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3181 62),Z4527⟩⟩,⟨⟨⟨Z270,(R Z5027 u107 107),Z270,Z270⟩,⟨Z1393,Z5561,Z1393,Z1393⟩,⟨(R u79 Z2431 79),Z7200,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3548⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1654,(R (R Z5816 u107 107) u127 127),Z1654,Z1654⟩,⟨Z2662,Z7441,Z2662,Z2662⟩,Z3763⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1858 100),Z6789,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2945 57),(R Z7740 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z1105,(R Z5406 u90 90),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6955,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3317,(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4935,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1146 7),(R Z5455 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z7016,Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1499 u125 125),Z5625,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2501 u110 110),(R Z7253 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3615⟩,⟨⟨Z670,(R (R Z5173 u20 20) u84 84),Z670,Z670⟩,⟨Z1706,Z6089,Z1706,Z1706⟩,⟨(R (R u117 Z2769 117) u125 125),Z7508,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3854⟩,⟨⟨(R Z885 u20 20),(R Z5316 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1914 117),Z6874,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3030 57),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4959,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z7078,Z2313,Z2313⟩,Z3446⟩,⟨⟨(R u12 Z443 12),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1571,(R Z5723 u107 107),Z1571,Z1571⟩,⟨Z2560,Z7334,Z2560,Z2560⟩,Z3663⟩,⟨⟨(R Z704 u110 110),(R Z5206 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6677,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2825,(R Z7578 u28 28),Z2825,Z2825⟩,Z3879⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5344 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,Z3114,(R Z4387 u107 107)⟩⟩,⟨⟨⟨Z141,Z4985,Z141,Z141⟩,⟨Z1368,(R Z5533 u107 107),Z1368,Z1368⟩,⟨(R u62 Z2364 62),Z7163,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3519⟩,⟨⟨(R u12 Z553 12),(R (R Z5108 u20 20) u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1637,(R Z5790 u107 107),Z1637,Z1637⟩,⟨Z2623,Z7400,Z2623,Z2623⟩,Z3733⟩,⟨⟨Z772,Z5233,Z772,Z772⟩,⟨(R u100 Z1845 100),Z6753,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7693 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z4079⟩,⟨⟨Z1079,(R (R Z5388 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2030,Z6919,Z2030,Z2030⟩,(R u126 Z3201 126),(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z293,Z5031,Z293,Z293⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5571 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2456,Z7211,Z2456,Z2456⟩,Z3568⟩,⟨⟨Z631,(R (R Z5142 u20 20) u84 84),Z631,Z631⟩,⟨Z1658,(R Z5822 u127 127),Z1658,Z1658⟩,⟨Z2666,(R Z7447 u28 28),Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5278 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),Z6801,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2955 121),(R Z7750 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z1115,Z5418,Z1115,Z1115⟩,⟨(R u106 Z2164 106),Z6968,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3322,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4939 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1191 56),Z5462,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2248,Z7024,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u1 Z392 1),(R (R Z5068 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z5631 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z7274,Z2507,Z2507⟩,Z3619⟩,⟨⟨(R Z678 u30 30),(R (R Z5181 u20 20) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1735 u36 36),Z6271,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7524 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3861⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5321 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6879,Z1931,Z1931⟩,(R u57 Z3034 57),(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4966,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1279 121),(R Z5498 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,Z7088,Z2320,Z2320⟩,Z3455⟩,⟨⟨(R u106 Z473 106),(R (R Z5091 u20 20) u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1580,Z5730,Z1580,Z1580⟩,⟨Z2582,Z7348,Z2582,Z2582⟩,Z3675⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5213 u107 107),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u106 Z1756 106),Z6719,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2851 u53 53),(R Z7591 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3883⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5350 u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1974 u110 110),Z6897,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z3118 u122 122),Z4425⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5004,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,Z5537,Z1375,Z1375⟩,⟨Z2402,Z7176,Z2402,Z2402⟩,Z3527⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1643,(R Z5796 u107 107),Z1643,Z1643⟩,⟨Z2635,Z7406,Z2635,Z2635⟩,Z3739⟩,⟨⟨(R Z782 u15 15),Z5239,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u100 Z1850 100),Z6760,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7715,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4097⟩,⟨⟨Z1089,(R Z5392 u90 90),Z1089,Z1089⟩,⟨(R u56 Z2050 56),Z6925,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3231,Z4623⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5037,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1447,(R Z5586 u127 127),Z1447,Z1447⟩,⟨Z2467,Z7223,Z2467,Z2467⟩,Z3574⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1668 1),(R Z5831 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2677 56),(R Z7451 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3823⟩,⟨⟨(R u65 Z849 65),Z5286,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1866 100),Z6818,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2962 121),(R Z7755 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4197⟩,⟨⟨Z1121,Z5425,Z1121,Z1121⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6976,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3328,(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4946 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5475 u107 107),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z7038,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3390⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z5637 u127 127),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7290,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3635⟩,⟨⟨Z689,(R (R (R Z5192 u20 20) u84 84) u127 127),Z689,Z689⟩,⟨(R u106 (R u100 Z1740 100) 106),Z6359,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u62 Z2790 62),(R Z7529 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5327 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1939,Z6885,Z1939,Z1939⟩,(R (R Z3069 u107 107) u127 127),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4973,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5510,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7112,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3488⟩,⟨⟨(R u12 Z497 12),(R (R Z5096 u20 20) u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5737 u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2602,Z7365,Z2602,Z2602⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5217,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1776,Z6733,Z1776,Z1776⟩,⟨(R u56 Z2882 56),(R Z7595 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z4049 u20 20) u84 84)⟩,⟨⟨(R Z1049 u53 53),(R Z5366 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z6903,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3123 u122 122),Z4443⟩⟩,⟨⟨⟨Z262,(R Z5011 u127 127),Z262,Z262⟩,⟨Z1389,(R Z5552 u107 107),Z1389,Z1389⟩,⟨Z2412,(R Z7192 u28 28),Z2412,Z2412⟩,Z3533⟩,⟨⟨Z599,(R (R Z5120 u20 20) u84 84),Z599,Z599⟩,⟨Z1650,(R Z5805 u107 107),Z1650,Z1650⟩,⟨Z2656,Z7418,Z2656,Z2656⟩,Z3758⟩,⟨⟨Z800,Z5245,Z800,Z800⟩,⟨(R u100 Z1854 100),Z6779,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2939 57),(R Z7734 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1100 u30 30),(R Z5398 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,Z6931,Z2083,Z2083⟩,(R u126 Z3302 126),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5046 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1471 u30 30),Z5602,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2477 u64 64),(R Z7238 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3591⟩,⟨⟨Z653,(R (R (R Z5163 u20 20) u84 84) u107 107),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5846 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u100 Z2706 100),Z7483,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3828⟩,⟨⟨(R u65 Z856 65),Z5292,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1870 100),Z6836,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4219 u107 107)⟩,⟨⟨Z1126,Z5432,Z1126,Z1126⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6986,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3339,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4930,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),Z5438,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z7006,Z2200,Z2200⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R (R Z5059 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1496 u125 125),(R Z5618 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2490,(R Z7249 u28 28),Z2490,Z2490⟩,Z3610⟩,⟨⟨Z663,(R (R Z5170 u20 20) u84 84),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5868 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2764 117),(R Z7491 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3835⟩,⟨⟨Z881,(R Z5312 u127 127),Z881,Z881⟩,⟨Z1902,(R Z6844 u28 28),Z1902,Z1902⟩,⟨(R u57 Z3021 57),Z7851,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),Z5483,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,Z7062,Z2299,Z2299⟩,Z3433⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,(R Z5718 u107 107),Z1562,Z1562⟩,⟨(R u121 Z2548 121),Z7314,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R Z701 u110 110),(R Z5200 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6513,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u126 Z2815 126),Z7564,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3876⟩,⟨⟨(R Z942 u20 20),(R Z5338 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z6890,Z1951,Z1951⟩,(R (R Z3097 u28 28) u64 64),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1363 u28 28),Z5516,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2356 62),(R Z7134 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3503⟩,⟨⟨(R u12 Z548 12),(R (R Z5104 u20 20) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5746 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2612 u122 122),Z7396,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3719⟩,⟨⟨(R u12 Z769 12),Z5228,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1791,Z6746,Z1791,Z1791⟩,⟨(R u56 Z2891 56),(R Z7689 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z4063⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5382 u90 90) u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),Z6913,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z3182 62),Z4531⟩⟩,⟨⟨⟨Z290,(R (R Z5028 u107 107) u127 127),Z290,Z290⟩,⟨Z1427,Z5564,Z1427,Z1427⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z7203,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z3563⟩,⟨⟨(R u79 Z626 79),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1655,Z5817,Z1655,Z1655⟩,⟨Z2663,Z7442,Z2663,Z2663⟩,Z3775⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),Z6791,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2946 57),(R Z7743 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨Z1106,(R (R Z5407 u90 90) u127 127),Z1106,Z1106⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6957,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3318,(R (R Z4907 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4936 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),Z5456,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z7019,Z2212,Z2212⟩,Z3378⟩,⟨⟨(R u7 Z343 7),(R (R Z5065 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1530 126),Z5626,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2502 u110 110),(R Z7254 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3616⟩,⟨⟨(R Z675 u30 30),(R (R Z5176 u20 20) u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,Z6175,Z1712,Z1712⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7512 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R (R Z5318 u90 90) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6875,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z3031 57),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4960,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2316,Z7080,Z2316,Z2316⟩,Z3451⟩,⟨⟨Z446,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z446,Z446⟩,⟨(R Z1577 u15 15),(R (R Z5724 u107 107) u127 127),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2570,Z7337,Z2570,Z2570⟩,Z3665⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5207 u90 90) u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6713,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u56 Z2830 56),(R Z7588 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3880⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5345 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1963,Z6894,Z1963,Z1963⟩,Z3115,Z4391⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4986,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1369,Z5534,Z1369,Z1369⟩,⟨(R u62 Z2368 62),Z7164,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3521⟩,⟨⟨(R u12 Z555 12),(R (R Z5109 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1638,(R Z5791 u107 107),Z1638,Z1638⟩,⟨Z2629,Z7403,Z2629,Z2629⟩,Z3735⟩,⟨⟨Z774,(R Z5234 u127 127),Z774,Z774⟩,⟨(R u100 Z1846 100),(R Z6754 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7694 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4087 u107 107)⟩,⟨⟨Z1082,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1082,Z1082⟩,⟨(R u56 Z2033 56),Z6920,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u126 Z3203 126),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5034,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5575,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2458,Z7212,Z2458,Z2458⟩,Z3569⟩,⟨⟨Z632,(R (R Z5143 u20 20) u84 84),Z632,Z632⟩,⟨Z1659,Z5823,Z1659,Z1659⟩,⟨(R u56 Z2667 56),(R Z7448 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5283 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1863 100),Z6802,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2956 121),(R Z7751 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z1116,(R Z5422 u107 107),Z1116,Z1116⟩,⟨(R u106 Z2166 106),(R Z6972 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3323,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4941 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 Z1197 56),(R Z5463 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u12 Z2249 12),Z7025,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z5071 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),Z5632,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z7283,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨Z679,(R (R (R Z5182 u20 20) u84 84) u127 127),Z679,Z679⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6311 u28 28),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7526 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3862⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5322 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1935,Z6881,Z1935,Z1935⟩,(R u121 Z3046 121),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4968,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1280 121),Z5501,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2321,Z7090,Z2321,Z2321⟩,Z3456⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u79 Z1582 79),(R Z5731 u127 127),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2584,(R Z7357 u28 28),Z2584,Z2584⟩,Z3677⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5214,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1757,Z6720,Z1757,Z1757⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R Z7592 u28 28),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩,Z3884⟩,⟨⟨Z1023,(R (R Z5351 u90 90) u127 127),Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z6898,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3119 u122 122),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5005,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1376,Z5540,Z1376,Z1376⟩,⟨Z2404,(R Z7178 u28 28),Z2404,Z2404⟩,Z3528⟩,⟨⟨(R u12 Z564 12),(R (R Z5116 u20 20) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1644,(R Z5797 u107 107),Z1644,Z1644⟩,⟨Z2645,Z7407,Z2645,Z2645⟩,Z3741⟩,⟨⟨(R u79 Z787 79),Z5240,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1851 100),Z6762,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2936 57),Z7723,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4099⟩,⟨⟨Z1092,(R Z5395 u90 90),Z1092,Z1092⟩,⟨(R Z2052 u36 36),Z6926,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z3232 u64 64),Z4627⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5040,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1461,(R Z5599 u107 107),Z1461,Z1461⟩,⟨Z2469,Z7227,Z2469,Z2469⟩,Z3575⟩,⟨⟨Z644,(R (R (R Z5158 u20 20) u84 84) u107 107),Z644,Z644⟩,⟨(R u1 Z1672 1),(R Z5837 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z7479,Z2694,Z2694⟩,Z3824⟩,⟨⟨(R u65 Z851 65),Z5287,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1867 100),(R Z6829 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2963 121),(R Z7759 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4199⟩,⟨⟨Z1123,Z5426,Z1123,Z1123⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6978,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3333,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4947 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5479 u107 107),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u106 Z2280 106),(R Z7043 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3424⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,Z5638,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z7291,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩,⟨⟨Z690,(R Z5193 u90 90),Z690,Z690⟩,⟨(R u100 Z1741 100),Z6387,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 Z2792 62),Z7549,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩,⟨⟨Z917,(R Z5329 u90 90),Z917,Z917⟩,⟨Z1945,Z6886,Z1945,Z1945⟩,Z3071,Z4339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4974,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u28 28),(R Z5512 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7118 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3489⟩,⟨⟨(R u12 Z503 12),(R (R Z5097 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨(R Z2607 u122 122),Z7380,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3690⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5220,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1787 u36 36),Z6734,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2884 56),(R Z7596 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z1054,(R Z5367 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6905,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4467 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5021 u107 107),Z267,Z267⟩,⟨Z1390,(R Z5557 u107 107),Z1390,Z1390⟩,⟨Z2413,Z7195,Z2413,Z2413⟩,Z3534⟩,⟨⟨Z609,(R (R Z5121 u20 20) u84 84),Z609,Z609⟩,⟨Z1651,(R (R Z5806 u107 107) u127 127),Z1651,Z1651⟩,⟨Z2658,(R Z7434 u28 28),Z2658,Z2658⟩,Z3759⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5246 u127 127),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u100 Z1855 100),Z6782,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2941 57),(R Z7736 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),(R Z5401 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),Z6932,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3303 126),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5050 u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1472 u30 30),Z5603,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2478 u64 64),Z7241,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3593⟩,⟨⟨Z654,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5852 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7484,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3829⟩,⟨⟨Z859,Z5293,Z859,Z859⟩,⟨Z1871,Z6837,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7766 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4223⟩,⟨⟨Z1127,(R Z5434 u107 107),Z1127,Z1127⟩,⟨Z2191,Z6988,Z2191,Z2191⟩,Z3341,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4931,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z5441,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z7010,Z2204,Z2204⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R (R Z5060 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1497 u125 125),(R Z5619 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2499,(R Z7251 u28 28),Z2499,Z2499⟩,Z3613⟩,⟨⟨Z665,(R (R (R Z5171 u20 20) u84 84) u127 127),Z665,Z665⟩,⟨(R u65 Z1703 65),Z5963,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7498,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3839⟩,⟨⟨Z882,(R Z5313 u90 90),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z6845 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3022 57),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4955,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),Z5486,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2302,(R Z7072 u28 28),Z2302,Z2302⟩,Z3437⟩,⟨⟨Z436,(R (R (R Z5082 u20 20) u84 84) u90 90),Z436,Z436⟩,⟨Z1566,(R Z5719 u107 107),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨(R Z702 u110 110),(R Z5201 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u100 Z1750 100),Z6515,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2816 126),Z7565,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3877⟩,⟨⟨Z943,(R (R Z5339 u90 90) u127 127),Z943,Z943⟩,⟨Z1953,(R Z6891 u28 28),Z1953,Z1953⟩,Z3104,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1364 u28 28),Z5519,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2358 62),(R Z7136 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3505⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5752 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7398,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u12 Z770 12),Z5229,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1794 100),Z6749,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u56 Z2894 56),(R Z7690 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4067⟩,⟨⟨Z1076,(R (R Z5383 u90 90) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6914,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3191 62),(R Z4551 u127 127)⟩⟩,⟨⟨⟨Z291,Z5029,Z291,Z291⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5565 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u79 Z628 79),(R (R Z5140 u20 20) u84 84),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1656,Z5818,Z1656,Z1656⟩,⟨Z2664,Z7443,Z2664,Z2664⟩,Z3776⟩,⟨⟨(R u1 Z827 1),Z5266,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1860 100),Z6794,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2947 57),(R Z7745 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z1108,(R (R Z5411 u90 90) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z6961 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4937 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),Z5457,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z7021,Z2213,Z2213⟩,Z3380⟩,⟨⟨(R u7 Z344 7),(R (R Z5066 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1535 126),Z5627,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2503 u110 110),(R Z7256 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3617⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1718,Z6219,Z1718,Z1718⟩,⟨(R (R u117 Z2771 117) u125 125),Z7518,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3859⟩,⟨⟨Z897,(R Z5319 u90 90),Z897,Z897⟩,⟨Z1924,Z6876,Z1924,Z1924⟩,(R u57 Z3032 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4964,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R Z5493 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2318,Z7082,Z2318,Z2318⟩,Z3452⟩,⟨⟨(R u12 Z452 12),(R (R Z5088 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1578 u15 15),Z5725,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2576,Z7338,Z2576,Z2576⟩,Z3671⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5208,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1754 100),Z6714,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u56 Z2833 56),(R Z7589 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3881⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5346 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1966,Z6895,Z1966,Z1966⟩,Z3116,Z4399⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4989,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1370,Z5535,Z1370,Z1370⟩,⟨(R Z2370 u42 42),Z7168,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3522⟩,⟨⟨(R u12 Z557 12),(R (R Z5110 u20 20) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1639,(R Z5794 u107 107),Z1639,Z1639⟩,⟨Z2632,Z7404,Z2632,Z2632⟩,Z3737⟩,⟨⟨(R u12 Z775 12),Z5236,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u100 Z1848 100),Z6757,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7695 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z4091⟩,⟨⟨Z1083,(R Z5390 u90 90),Z1083,Z1083⟩,⟨(R u56 Z2044 56),(R Z6922 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3208 126),(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5035 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5576 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2459,(R Z7217 u28 28),Z2459,Z2459⟩,Z3570⟩,⟨⟨Z635,(R (R Z5146 u20 20) u84 84),Z635,Z635⟩,⟨(R u1 Z1663 1),Z5826,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z7449 u28 28),Z2668,Z2668⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R (R Z5284 u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1864 100),Z6803,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2957 121),(R Z7752 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4191 u90 90)⟩,⟨⟨Z1118,Z5423,Z1118,Z1118⟩,⟨(R u106 Z2171 106),Z6973,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3325,(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4944 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1202 56),(R Z5473 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u12 Z2252 12),Z7026,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3386⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1546 126),Z5633,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2515 57),Z7287,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩,⟨⟨Z680,(R (R Z5185 u20 20) u84 84),Z680,Z680⟩,⟨(R (R Z1738 u36 36) u42 42),Z6329,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7527 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3863⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5325 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1936,Z6882,Z1936,Z1936⟩,(R u121 Z3048 121),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4971,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1296,(R Z5502 u127 127),Z1296,Z1296⟩,⟨Z2332,Z7091,Z2332,Z2332⟩,Z3458⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5094 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u79 Z1585 79),Z5732,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2585,(R Z7358 u28 28),Z2585,Z2585⟩,Z3679⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5215,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u106 Z1758 106),Z6725,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2879 56),(R Z7593 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3885⟩,⟨⟨Z1044,(R (R Z5364 u90 90) u107 107),Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z6899,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3120 u122 122),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5006,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,(R Z5541 u127 127),Z1379,Z1379⟩,⟨Z2407,Z7188,Z2407,Z2407⟩,Z3530⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1646,(R Z5800 u107 107),Z1646,Z1646⟩,⟨Z2646,Z7408,Z2646,Z2646⟩,Z3742⟩,⟨⟨(R u79 Z788 79),Z5241,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1852 100),(R Z6769 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2937 57),Z7727,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4119 u127 127)⟩,⟨⟨Z1095,(R (R Z5396 u90 90) u127 127),Z1095,Z1095⟩,⟨(R u100 Z2067 100),Z6929,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z3233 u64 64),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5041 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1469 u30 30),Z5600,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2472,(R Z7228 u28 28),Z2472,Z2472⟩,Z3579⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1678 1),Z5841,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u100 Z2695 100),Z7481,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3826⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1868 100),Z6834,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7763 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4203⟩,⟨⟨Z1124,Z5429,Z1124,Z1124⟩,⟨(R (R u106 Z2186 106) u122 122),Z6979,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3335,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4950 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R Z5480 u107 107) u127 127),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z7048,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R Z5642 u127 127),Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z7293,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨Z692,(R Z5194 u90 90),Z692,Z692⟩,⟨(R u106 Z1743 106),Z6395,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7557,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3873⟩,⟨⟨(R Z938 u20 20),(R Z5332 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1948,Z6887,Z1948,Z1948⟩,(R Z3092 u64 64),Z4343⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4977,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5513,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7128 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3498⟩,⟨⟨(R Z519 u15 15),(R (R Z5100 u20 20) u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1614,Z5741,Z1614,Z1614⟩,⟨(R Z2608 u122 122),Z7383,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5221 u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1788 u36 36),(R Z6738 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2885 56),Z7623,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4055⟩,⟨⟨(R u117 Z1056 117),(R Z5368 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),Z6906,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4519 u107 107)⟩⟩,⟨⟨⟨Z268,(R Z5022 u107 107),Z268,Z268⟩,⟨Z1391,(R (R Z5558 u107 107) u127 127),Z1391,Z1391⟩,⟨Z2415,Z7197,Z2415,Z2415⟩,Z3545⟩,⟨⟨(R Z621 u15 15),(R (R Z5122 u20 20) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1652,(R Z5809 u107 107),Z1652,Z1652⟩,⟨Z2660,Z7439,Z2660,Z2660⟩,Z3760⟩,⟨⟨Z811,(R Z5259 u107 107),Z811,Z811⟩,⟨(R u100 Z1856 100),(R Z6783 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2942 57),(R Z7737 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5402 u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2100 57),Z6947,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3306 126),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5056 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1473,Z5606,Z1473,Z1473⟩,⟨(R Z2480 u64 64),Z7244,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3595⟩,⟨⟨Z656,(R (R Z5165 u20 20) u84 84),Z656,Z656⟩,⟨(R u65 Z1695 65),Z5855,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2755 117),Z7486,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3830⟩,⟨⟨Z864,Z5296,Z864,Z864⟩,⟨Z1872,(R Z6839 u28 28),Z1872,Z1872⟩,⟨Z3018,(R Z7767 u28 28),Z3018,Z3018⟩,Z4227⟩,⟨⟨Z1128,Z5435,Z1128,Z1128⟩,⟨Z2194,(R Z6998 u28 28),Z2194,Z2194⟩,Z3351,Z4924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27729 ok27729)
