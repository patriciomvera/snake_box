import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s26454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026915279751708696) (lf 57349) (lf 57349)) (node (lf 11745452195) (lf 1116987273641639980) (lf 11745452195) (lf 11745452195)) (node (lf 119311307415701) (lf 118757323137046) (lf 119311307415701) (lf 119311307415701)) (lf 3490073)) (node (node (lf 1302673) (lf 1116978477548240924) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457250336) (lf 972870987395973132) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673)) (node (node (lf 12215107735) (lf 8412697168098940895260) (lf 12215107735) (lf 12215107735)) (node (lf 9371810785588483047582) (lf 1008916274136924232) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 109412288176132714901618730) (lf 882806692101259286) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441021)) (node (node (lf 87046201075363972919820304) (lf 1053958868151468072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564335817) (lf 9150566961834990714964) (lf 14564335817) (lf 14564335817)) (node (lf 7986798679) (lf 882806693175001126) (lf 7986798679) (lf 7986798679)) (lf 1008911876090232843))) (node (node (node (lf 2483134469) (lf 1117002666804314136) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 9150620983040286703660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 5436219409) (lf 819740899860201500) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 116561118134336) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789635) (lf 972859992816402452) (lf 15369789635) (lf 15369789635)) (lf 3539291)) (node (node (lf 8043492070650799079562) (lf 9371999917527620468764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 9371972920119112007752) (lf 1597507) (lf 1597507)) (node (lf 69826438291535) (lf 972867689800564762) (lf 69826438291535) (lf 69826438291535)) (lf 196619)) (node (node (lf 11476967587) (lf 1053965465221333032) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 1008926169741606998) (lf 5436465227) (lf 5436465227)) (node (lf 136905708208312) (lf 118759605272624) (lf 136905708208312) (lf 136905708208312)) (lf 17046790270))) (node (node (node (lf 581639) (lf 1144030862041055256) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 9371846809433940754486) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 6272568601973985820684) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 8265123235300205346880) (lf 16644571321) (lf 16644571321)) (node (lf 15369543845) (lf 6272631656766815633428) (lf 15369543845) (lf 15369543845)) (lf 3424615)) (node (node (lf 10537361549) (lf 1008906378532012072) (lf 10537361549) (lf 10537361549)) (node (lf 55531042021443) (lf 16643981398) (lf 55531042021443) (lf 55531042021443)) (node (lf 9372022478413690945710) (lf 882806692772347936) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1008892084880637963)) (node (node (lf 6778363941) (lf 7379562415175108132908) (lf 6778363941) (lf 6778363941)) (node (lf 14966972615) (lf 1144042956669141078) (lf 14966972615) (lf 14966972615)) (node (lf 140203773386943) (lf 122060287705182) (lf 140203773386943) (lf 140203773386943)) (lf 1053965465221333003))) (node (node (node (lf 1155085) (lf 1144037459110920216) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 9371900852629469298742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862875) (lf 7453205258689818394636) (lf 140202833862875) (lf 140202833862875)) (lf 3178821)) (node (node (lf 5704425477) (lf 136349911810076) (lf 5704425477) (lf 5704425477)) (node (lf 12953575607) (lf 116561655005256) (lf 12953575607) (lf 12953575607)) (node (lf 15504023753) (lf 999900282278887444) (lf 15504023753) (lf 15504023753)) (lf 3391859)) (node (node (lf 10671579287) (lf 981894675969933352) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278210) (lf 139653278580836) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13651140118577370775602) (lf 936849888569327652) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1116987274916986924)) (node (node (lf 126455515504802) (lf 126455380754476) (lf 126455515504802) (lf 126455515504802)) (node (lf 5839167571) (lf 9150612004428334268512) (lf 5839167571) (lf 5839167571)) (lf 3547567) (lf 1026906483658555416)))) (node (node (node (node (lf 1138821) (lf 100061329932312) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 855775196920397862) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 1433739) (lf 94568469331996) (lf 1433739) (lf 1433739)) (node (lf 20669939748) (lf 9150611981338590085174) (lf 20669939748) (lf 20669939748)) (node (lf 15101321377) (lf 7453277316283856453644) (lf 15101321377) (lf 15101321377)) (lf 3473749)) (node (node (lf 153933305790484) (lf 9371927859933582409756) (lf 153933305790484) (lf 153933305790484)) (node (lf 175926223028256) (lf 8265123239698251857992) (lf 175926223028256) (lf 175926223028256)) (node (lf 129207851638955) (lf 999900282413105174) (lf 129207851638955) (lf 129207851638955)) (lf 3359103)) (node (node (lf 123708011454621) (lf 123151745466408) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175256455500754599946) (lf 8634085149367948017748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130791) (lf 118759605190694) (lf 16712130791) (lf 16712130791)) (lf 981894679258415176))) (node (node (node (lf 4630814725) (lf 15033171992) (lf 4630814725) (lf 4630814725)) (node (lf 96768634470540) (lf 9372062976718496792620) (lf 96768634470540) (lf 96768634470540)) (node (lf 12765696389844703002650) (lf 6124985642184786214924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457325)) (node (node (lf 14026940557) (lf 8633895967397272535068) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 125357211287616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442787) (lf 7305604288900155785236) (lf 15772442787) (lf 15772442787)) (lf 3408225)) (node (node (lf 15944730714125) (lf 11543085096) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 119860995244116) (lf 5570617411) (lf 5570617411)) (node (lf 13503584176538181550126) (lf 999900282681540634) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 119852807421963)) (node (node (lf 12013854883) (lf 1117018059967332392) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 1117012562409111638) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 999917876343980080) (lf 1007725) (lf 1007725)) (lf 1053958868151468043))) (node (node (node (lf 1638532) (lf 128649974693912) (lf 1638532) (lf 1638532)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (node (lf 1843413) (lf 6272586616372495335436) (lf 1843413) (lf 1843413)) (lf 3162431)) (node (node (lf 12013707411) (lf 8265042150715703230492) (lf 12013707411) (lf 12013707411)) (node (lf 12013887643) (lf 9150566950839874437184) (lf 12013887643) (lf 12013887643)) (node (lf 13208400242012121219142) (lf 7453223277486374420500) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 2214846487) (lf 1116992771199516712) (lf 2214846487) (lf 2214846487)) (node (lf 11953940559313576148996) (lf 126458467762266) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1712305) (lf 972888580924456992) (lf 1712305) (lf 1712305)) (lf 94560953106443)) (node (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 9150593986731289870426) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203706269886) (lf 8781650087062056714310) (lf 140203706269886) (lf 140203706269886)) (lf 1117018061242564708))) (node (node (node (lf 9887652997286160605194) (lf 1144042956669141016) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12953460911) (lf 1035927976699150390) (lf 12953460911) (lf 12953460911)) (node (lf 140202699612319) (lf 6272631652368769122316) (lf 140202699612319) (lf 140202699612319)) (lf 3211591)) (node (node (lf 116558702747794) (lf 8412670146501176623132) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372719) (lf 125357748158536) (lf 106115691372719) (lf 106115691372719)) (node (lf 2040037) (lf 972891878654083092) (lf 2040037) (lf 2040037)) (lf 3375481)) (node (node (lf 14966579351) (lf 704552) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 136355146301546) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 8191210142822503530532) (lf 1859795) (lf 1859795)) (lf 954863182198259723)) (node (node (lf 26940786663461) (lf 8043735273822407524396) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 9150639026026098540640) (lf 14295916739) (lf 14295916739)) (lf 3260685) (lf 1144000075715018776)))) (node (node (node (node (lf 1204363) (lf 105558888153112) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 136903762026697) (lf 118758396878886) (lf 136903762026697) (lf 136903762026697)) (lf 3490077)) (node (node (lf 1695919) (lf 8486276978811053899804) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 9371999931821271629878) (lf 1499191) (lf 1499191)) (node (lf 1013431976446263456) (lf 7453340366678639755276) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408215)) (node (node (lf 10404098780955983101962) (lf 9150593952646429409308) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 9150566955237920948296) (lf 106115691389089) (lf 106115691389089)) (node (lf 129207784521898) (lf 6051252716781923729434) (lf 129207784521898) (lf 129207784521898)) (lf 3473791)) (node (node (lf 1008911880453079196) (lf 139646433148968) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 129207314800843) (lf 8634103163766457532500) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 972886382303821862) (lf 16577781943) (lf 16577781943)) (lf 15033171979))) (node (node (node (lf 1613957) (lf 16643981336) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 8412580088802280210486) (lf 3288719403) (lf 3288719403)) (node (lf 14967070923) (lf 7010429357724455305228) (lf 14967070923) (lf 14967070923)) (lf 3260721)) (node (node (lf 11879587985) (lf 864776896133988380) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 139650862661696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 55531981545509) (lf 6051252713483388846100) (lf 55531981545509) (lf 55531981545509)) (lf 3539297)) (node (node (lf 1279039888305635348) (lf 1008900880973791272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 128657088397396) (lf 15235326147) (lf 15235326147)) (node (lf 16040943823) (lf 7453223284083444187168) (lf 16040943823) (lf 16040943823)) (lf 139646432641035)) (node (node (lf 8338730055520019054755) (lf 1144042956669141032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1117015860944044118) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 936856486981271620) (lf 69826438225983) (lf 69826438225983)) (lf 125351037157387))) (node (node (node (lf 106507) (lf 1026940568519524376) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 14161207443) (lf 9371846795140289593372) (lf 14161207443) (lf 14161207443)) (node (lf 11946770586) (lf 9371954901322555981888) (lf 11946770586) (lf 11946770586)) (node (lf 16577847527) (lf 828753600833699860) (lf 16577847527) (lf 16577847527)) (lf 3211631)) (node (node (lf 6375596059) (lf 981890277923356712) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404162) (lf 125359358771296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974931) (lf 8191102056431446442020) (lf 974931) (lf 974931)) (lf 123151745089547)) (node (node (lf 1026915284114751620) (lf 8043681230626878980140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502259728) (lf 9150612001129799385178) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227907) (lf 774704900767711256))) (node (node (node (lf 6346382602072256233604) (lf 900805692213231644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 8265123229802647207990) (lf 12953460881) (lf 12953460881)) (node (lf 9371954918371161129118) (lf 972867688861040652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162443)) (node (node (lf 47830836387863) (lf 9371900838335818137628) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117023) (lf 139651399532616) (lf 140200686117023) (lf 140200686117023)) (node (lf 136354878750920) (lf 6125039690877872898070) (lf 136354878750920) (lf 136354878750920)) (lf 3473785)) (node (node (lf 53330676293663) (lf 15435874344) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512069) (lf 1008922871206690900) (lf 13490512069) (lf 13490512069)) (node (lf 2023543) (lf 972888581192892452) (lf 2023543) (lf 2023543)) (lf 1026920777309929483)) (node (node (lf 162730942472228) (lf 8634031084182186917932) (lf 162730942472228) (lf 162730942472228)) (node (lf 981901281160872082) (lf 9371981942711529554020) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211535) (lf 116553870016536)))) (node (node (node (node (lf 1597587) (lf 1116998268757737496) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 9371954890327439704108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136354476007636) (lf 118760544362566) (lf 136354476007636) (lf 136354476007636)) (lf 3326241)) (node (node (lf 3288473613) (lf 7084369465202851627036) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 900825484362317888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806339) (lf 8191264172823892541452) (lf 6778806339) (lf 6778806339)) (lf 3391835)) (node (node (lf 10537361555) (lf 9150611967044938924060) (lf 10537361555) (lf 10537361555)) (node (lf 106115624272032) (lf 8634085142770878251080) (lf 106115624272032) (lf 106115624272032)) (node (lf 1957999) (lf 7305631313796454940698) (lf 1957999) (lf 1957999)) (lf 2684551179)) (node (node (lf 1335331) (lf 1053962166686400552) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212746) (lf 9150621005030519259220) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 25233924214) (lf 909828291207708714) (lf 25233924214) (lf 25233924214)) (lf 16643981319))) (node (node (node (lf 11074183301) (lf 1026937269984591896) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8265042165009354391606) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 7674512144379207122956) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 1543675923) (lf 8486367050803601473564) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 981890277923536960) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 7674566191972782178324) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 88521223397517) (lf 1144008871808172072) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 15033172054) (lf 14161633475) (lf 14161633475)) (node (lf 17114718383) (lf 828753601639006240) (lf 17114718383) (lf 17114718383)) (lf 10469212171)) (node (node (lf 3020234789) (lf 819749695953223724) (lf 3020234789) (lf 3020234789)) (node (lf 16040730831) (lf 1117018059967332438) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544365527102) (lf 999907981276201030) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1026940568519524363))) (node (node (node (lf 1155211) (lf 1026943867054456856) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 8412670160794827784246) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701911) (lf 6272613637970259607564) (lf 69825498701911) (lf 69825498701911)) (lf 3473729)) (node (node (lf 1946361877) (lf 123155772080156) (lf 1946361877) (lf 1946361877)) (node (lf 11732417495893667069982) (lf 8634112159970596012096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15503777959) (lf 882806691967041556) (lf 15503777959) (lf 15503777959)) (lf 3309935)) (node (node (lf 10805829787) (lf 1116998268757737512) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 139653010145376) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007667) (lf 972874287541518372) (lf 1007667) (lf 1007667)) (lf 94563771711499)) (node (node (lf 56628540153895) (lf 11543429164) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399313) (lf 9371999951612480929882) (lf 14027399313) (lf 14027399313)) (lf 3326211) (lf 954848888546885656))) (node (node (node (lf 139275) (lf 981870486713860124) (lf 139275) (lf 139275)) (node (lf 417827) (lf 9150566945342316298294) (lf 417827) (lf 417827)) (node (lf 53332689952801) (lf 828755799320117260) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 1053928081825906716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325167) (lf 8486457146985404858440) (lf 17114325167) (lf 17114325167)) (node (lf 61030076801067) (lf 8191093041535610290198) (lf 61030076801067) (lf 61030076801067)) (lf 3219847)) (node (node (lf 53330676293661) (lf 116554004594728) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399365) (lf 1144030862041071700) (lf 14027399365) (lf 14027399365)) (node (lf 8121147447) (lf 8781650068370359042084) (lf 8121147447) (lf 8121147447)) (lf 12885426187)) (node (node (lf 11745468587) (lf 1008900880974135340) (lf 11745468587) (lf 11745468587)) (node (lf 1531270608053633044) (lf 9372063010803357253738) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927) (lf 11543085080))))) (node (node (node (node (node (lf 155653) (lf 1144008871808172056) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 1144008871808516140) (lf 15772016811) (lf 15772016811)) (node (lf 972894631594852500) (lf 118757591572506) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162395)) (node (node (lf 1433745) (lf 1144000075715117084) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 9371954895824997842998) (lf 1466531) (lf 1466531)) (node (lf 193520556703776) (lf 8191120057635816423436) (lf 193520556703776) (lf 193520556703776)) (lf 3375445)) (node (node (lf 100066162565266) (lf 8486484144393913319452) (lf 100066162565266) (lf 100066162565266)) (node (lf 1581121) (lf 1035937872303800392) (lf 1581121) (lf 1581121)) (node (lf 131407411962059) (lf 891813891356016662) (lf 131407411962059) (lf 131407411962059)) (lf 3473789)) (node (node (lf 106113677910173) (lf 1117009263874179112) (lf 106113677910173) (lf 106113677910173)) (node (lf 1712329) (lf 9371927890719907987540) (lf 1712329) (lf 1712329)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647)) (lf 1144019866924613643))) (node (node (node (lf 4630618117) (lf 14227767320) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 9371981911925203976236) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 1187981) (lf 8043600157037493141532) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 12885606464) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789603) (lf 6051225691885624573972) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 1286173) (lf 9372062967922403770396) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 9150620998433449492552) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291503) (lf 828753601236353050) (lf 69826438291503) (lf 69826438291503)) (lf 1138712)) (node (node (lf 12013838499) (lf 1117015860944044072) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 1026940568519524438) (lf 5436465223) (lf 5436465223)) (node (lf 1040507) (lf 999900284157935664) (lf 1040507) (lf 1040507)) (lf 116554004594699))) (node (node (node (lf 1179780) (lf 119852807929880) (lf 1179780) (lf 1179780)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (node (lf 1843419) (lf 828744804203675660) (lf 1843419) (lf 1843419)) (lf 3408183)) (node (node (lf 5570224147) (lf 7822320292945868685340) (lf 5570224147) (lf 5570224147)) (node (lf 12819259563) (lf 8412697187890150195264) (lf 12819259563) (lf 12819259563)) (node (lf 125909249589412) (lf 6493992585651732906004) (lf 125909249589412) (lf 125909249589412)) (lf 3457383)) (node (node (lf 10805813389) (lf 1026920777309929512) (lf 10805813389) (lf 10805813389)) (node (lf 55531042054213) (lf 17046683734) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958097) (lf 936849888300892192) (lf 1958097) (lf 1958097)) (lf 1053928081825431563)) (node (node (lf 6778298373) (lf 105564659515436) (lf 6778298373) (lf 6778298373)) (node (lf 16040714439) (lf 1144050653250650198) (lf 16040714439) (lf 16040714439)) (node (lf 140204243271902) (lf 130856380727406) (lf 140204243271902) (lf 140204243271902)) (lf 1117015860944044043))) (node (node (node (lf 80999653353768227677749252) (lf 1035953265466703896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681310224) (lf 981884780365398070) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 140202833862863) (lf 7674566187574735667212) (lf 140202833862863) (lf 140202833862863)) (lf 3227973)) (node (node (lf 117108525670533) (lf 139648446742556) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575599) (lf 13422477384) (lf 12953575599) (lf 12953575599)) (node (lf 2040039) (lf 972881983049285652) (lf 2040039) (lf 2040039)) (lf 3424627)) (node (node (lf 12819095707) (lf 1008916274136809512) (lf 12819095707) (lf 12819095707)) (node (lf 126457260597442) (lf 128658296356966) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023651) (lf 118759605174308) (lf 2023651) (lf 2023651)) (lf 864791188308672523)) (node (node (lf 126456052375714) (lf 128654404042796) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107603027) (lf 9371972933313251541088) (lf 6107603027) (lf 6107603027)) (lf 3383707) (lf 1035913683047514136)))) (node (node (node (node (lf 1204357) (lf 981884780365135896) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8634058105779951190060) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672326) (lf 882796794684669990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375389)) (node (node (lf 1695883) (lf 7822194192156302082076) (lf 1695883) (lf 1695883)) (node (lf 20669939732) (lf 9371972910223507357750) (lf 20669939732) (lf 20669939732)) (node (lf 15101272225) (lf 972874285930905612) (lf 15101272225) (lf 15101272225)) (lf 3490133)) (node (node (lf 153933775577110) (lf 8412724189696705167388) (lf 153933775577110) (lf 153933775577110)) (node (lf 1441187619047604256) (lf 8412697192288196706376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857656139978) (lf 972885281718435862) (lf 130857656139978) (lf 130857656139978)) (lf 3383707)) (node (node (lf 123708011454609) (lf 126450683002920) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175328513094792527882) (lf 9150593983432754987092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743)) (lf 14227767307))) (node (node (node (lf 1155205) (lf 15301640216) (lf 1155205) (lf 1155205)) (node (lf 95119165653132) (lf 105565330604086) (lf 95119165653132) (lf 95119165653132)) (node (lf 12765696389844702937114) (lf 6272559594774731063308) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178801)) (node (node (lf 1319057) (lf 9150404801462079504412) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925158) (lf 126456722931776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8634112179769926238370) (lf 7674539170375017906196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993)) (node (node (lf 18143888187405) (lf 954857684640038952) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 123159530176596) (lf 13356277955) (lf 13356277955)) (node (lf 110621361574202983892762670) (lf 7453340374375221149722) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 123151744958475)) (node (node (lf 15235080355) (lf 1144039658134208552) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 1144034160575987798) (lf 6375989323) (lf 6375989323)) (node (lf 25502367852) (lf 882809992917844030) (lf 25502367852) (lf 25502367852)) (lf 1117009263874179083))) (node (node (node (lf 1638544) (lf 136347495612440) (lf 1638544) (lf 1638544)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 1843357) (lf 828747003226963980) (lf 1843357) (lf 1843357)) (lf 3277119)) (node (node (lf 14161191059) (lf 8412616103305648078876) (lf 14161191059) (lf 14161191059)) (node (lf 12752142506) (lf 8412724209487914467392) (lf 12752142506) (lf 12752142506)) (node (lf 13208400242012121219110) (lf 972867689397911572) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 4228128799) (lf 900825483422728232) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 128657491050586) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973613744) (lf 972891879459389472) (lf 15973613744) (lf 15973613744)) (lf 100059182333963)) (node (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396644407632502259728) (lf 9371954915616207143002) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1148553160883421374) (lf 972891882277961802) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1144039658134208523))) (node (node (node (lf 95117487743109) (lf 1144050653250650136) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 1053942375477067830) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144037465621479630) (lf 828752500785184780) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227975)) (node (node (lf 116558232961156) (lf 8486457122796149047324) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 126457259802696) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876169) (lf 999917874464931860) (lf 1876169) (lf 1876169)) (lf 3408249)) (node (node (lf 14966841503) (lf 14630469672) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 139653681234026) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 972885282657959972) (lf 1859763) (lf 1859763)) (lf 100061329932299)) (node (node (lf 1333091880732508196) (lf 8265096202707324796972) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 9371999954911015813216) (lf 14295916691) (lf 14295916691)) (lf 3293453) (lf 94560953106456)))) (node (node (node (node (lf 1335435) (lf 981890277923356696) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 8486511174787770613804) (lf 59926672416805) (lf 59926672416805)) (node (lf 136904298930377) (lf 1071947979034574886) (lf 136904298930377) (lf 136904298930377)) (lf 3522845)) (node (node (lf 927837191354318986) (lf 8633850931400998748188) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638307581975) (lf 9372062982216054931510) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 972886380558991372) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 85232590831888008332066826) (lf 9371954881531346681884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 9371927884122838220872) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742821) (lf 6125039693076896153626) (lf 7315742821) (lf 7315742821)) (lf 3506559)) (node (node (lf 8265006124671624773776) (lf 1008926169741606952) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314768067) (lf 9150611997831264501844) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144050661371723958) (lf 972891879862042662) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 15301640203))) (node (node (node (lf 10000375941) (lf 17046683672) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 9150449851752004452406) (lf 3288719399) (lf 3288719399)) (node (lf 14967070875) (lf 7231790286609372577804) (lf 14967070875) (lf 14967070875)) (lf 3309873)) (node (node (lf 14027071633) (lf 8043645193033766928412) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 8634031095177303195712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930162274341) (lf 828750302298767380) (lf 59930162274341) (lf 59930162274341)) (lf 3375461)) (node (node (lf 1279039888305635340) (lf 1035922479140667432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 136353669906516) (lf 13624729795) (lf 13624729795)) (node (lf 16040943791) (lf 972867690203217952) (lf 16040943791) (lf 16040943791)) (lf 819740897712504843)) (node (node (lf 1351717) (lf 1144050653250650152) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 1144037459110920278) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529118) (lf 118760410644548) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 136347495612427))) (node (node (node (lf 221195) (lf 1053962166686400536) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034775) (lf 7674539165976971395084) (lf 53332690034775) (lf 53332690034775)) (lf 3375425)) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 104465551409306) (lf 8634103152771341254720) (lf 104465551409306) (lf 104465551409306)) (node (lf 16040911047) (lf 972868788909555732) (lf 16040911047) (lf 16040911047)) (lf 3244399)) (node (node (lf 4228112407) (lf 1008911876090232872) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 126458870415456) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974899) (lf 828755800930730020) (lf 974899) (lf 974899)) (lf 125351036780555)) (node (node (lf 125355869642884) (lf 8265042159511796252716) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448521) (lf 9371972930014716657754) (lf 14027448521) (lf 14027448521)) (lf 3260675) (lf 819740897712504856))) (node (node (node (lf 702640716170477700) (lf 10469310492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 8412697182392592056374) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621381278) (lf 8781388846397831544844) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3195211)) (node (node (lf 47832447000599) (lf 981870486714236956) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 8043735289215570313288) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 828752501456273430) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 35736342732825) (lf 15704342568) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564270279) (lf 1026937269984608340) (lf 14564270279) (lf 14564270279)) (node (lf 8523817079) (lf 972891879727824932) (lf 8523817079) (lf 8523817079)) (lf 1144014369366392843)) (node (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (lf 3244303) (lf 123151745089560)))) (node (node (node (node (lf 1597603) (lf 13422362648) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 8634103141776224976940) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354006204616) (lf 118760812798026) (lf 136354006204616) (lf 136354006204616)) (lf 3227943)) (node (node (lf 5435957261) (lf 7379517370382741323804) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 8043681241621995257920) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 8781559983183671934988) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 14698127515) (lf 9371972895929856196636) (lf 14698127515) (lf 14698127515)) (node (lf 106115624206496) (lf 9150593976835685220424) (lf 106115624206496) (lf 106115624206496)) (node (lf 69826438324327) (lf 7453205266386399789082) (lf 69826438324327) (lf 69826438324327)) (lf 94560952975371)) (node (node (lf 2617548835) (lf 1117012562409111592) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173196812426) (lf 9150639019429028773972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 25233924214) (lf 936849888971980842) (lf 25233924214) (lf 25233924214)) (lf 16643981323))) (node (node (node (lf 13221666949) (lf 1035944469373550616) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 8486403093894271664182) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 972858892767887372) (lf 122610245066907) (lf 122610245066907)) (lf 3473717)) (node (node (lf 1812111379) (lf 8633941003393546321948) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 1008911876090413120) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134568224772871192612) (lf 972865490374623252) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506533)) (node (node (lf 10805813403) (lf 12214255656) (lf 10805813403) (lf 10805813403)) (node (lf 15235375299) (lf 15301640278) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485287) (lf 828755800662294560) (lf 140203773485287) (lf 140203773485287)) (lf 954848888546885643)) (node (node (lf 55528357437477) (lf 8264961094718503436332) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 1144039658134208598) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388959) (lf 118760813297738) (lf 140204310388959) (lf 140204310388959)) (lf 1117012562409111563))) (node (node (node (lf 1269899) (lf 1035951066443415576) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 8486457137089800208438) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825498701903) (lf 828750301761896460) (lf 69825498701903) (lf 69825498701903)) (lf 3506497)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732696719620923834398) (lf 9150639008433912496192) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9076870067985174806694) (lf 891813891221798932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 10805829783) (lf 1144019866924613672) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 126459138850916) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 855785095276511268) (lf 811091) (lf 811091)) (lf 1008900880973791243)) (node (node (lf 88858040197222780681601030) (lf 119858310889516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206673) (lf 9372063002007264231514) (lf 15101206673) (lf 15101206673)) (lf 3416479) (lf 85767678558232))) (node (node (node (lf 253963) (lf 1008892084880736284) (lf 253963) (lf 253963)) (node (lf 417811) (lf 9371927874227233570870) (lf 417811) (lf 417811)) (node (lf 193520556818512) (lf 7010528436916257636364) (lf 193520556818512) (lf 193520556818512)) (lf 3178833)) (node (node (lf 100066162565266) (lf 1116978477548617756) (lf 100066162565266) (lf 100066162565266)) (node (lf 17114325151) (lf 8634031099575349706824) (lf 17114325151) (lf 17114325151)) (node (lf 109412288176133265261609034) (lf 828753600967917590) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375485)) (node (node (lf 53330676293657) (lf 981901273039798312) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270277) (lf 8265123246295321624660) (lf 14564270277) (lf 14564270277)) (node (lf 8523800679) (lf 828755801064947750) (lf 8523800679) (lf 8523800679)) (lf 954868679756480523)) (node (node (lf 11611234467) (lf 1026915279752052780) (lf 11611234467) (lf 11611234467)) (node (lf 1531270608053633044) (lf 720657312494387220) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277079) (lf 954857684640038936))))) (node (node (node (node (node (lf 548871) (lf 900819985864507416) (lf 548871) (lf 548871)) (node (lf 15771984035) (lf 8265123224305089069100) (lf 15771984035) (lf 15771984035)) (node (lf 52232641470487) (lf 747685507328426016) (lf 52232641470487) (lf 52232641470487)) (lf 3195163)) (node (node (lf 1695889) (lf 6715389547731715719196) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 8486529194683838267446) (lf 1466515) (lf 1466515)) (node (lf 15101321433) (lf 8781415867995595816972) (lf 15101321433) (lf 15101321433)) (lf 3391829)) (node (node (lf 18143619768341) (lf 8634058096983858167836) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1053952271081717832) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962027) (lf 936849887629803542) (lf 131407411962027) (lf 131407411962027)) (lf 3506557)) (node (node (lf 123708011454623) (lf 1144030862041055272) (lf 123708011454623) (lf 123708011454623)) (node (lf 1777865) (lf 8412724220483030745172) (lf 1777865) (lf 1777865)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575)) (lf 981894675969933319))) (node (node (node (lf 2483200005) (lf 704536) (lf 2483200005) (lf 2483200005)) (node (lf 96768634470564) (lf 9150638997438796218412) (lf 96768634470564) (lf 96768634470564)) (node (lf 50033349713947) (lf 5903624713299868942348) (lf 50033349713947) (lf 50033349713947)) (lf 3195179)) (node (node (lf 10805715085) (lf 8264961085922410414108) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 119859653066816) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772475619) (lf 828747003763834900) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 18143888236565) (lf 819749693805658152) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 9150639012831959007304) (lf 5033730115) (lf 5033730115)) (node (lf 13503516619794991923246) (lf 7453250302382673575962) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116553869885451)) (node (node (lf 15235063971) (lf 1144037459110920232) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1035947767908483158) (lf 6376005711) (lf 6376005711)) (node (lf 1007723) (lf 972886382974910512) (lf 1007723) (lf 1007723)) (lf 981901273039798283))) (node (node (node (lf 13422952580) (lf 123151745466392) (lf 13422952580) (lf 13422952580)) (node (lf 12819243183) (lf 12214517814) (lf 12819243183) (lf 12819243183)) (node (lf 1794261) (lf 6051225687487578062860) (lf 1794261) (lf 1794261)) (lf 3424567)) (node (node (lf 10134659219) (lf 900805693153017884) (lf 10134659219) (lf 10134659219)) (node (lf 12819259547) (lf 8486484164185122619456) (lf 12819259547) (lf 12819259547)) (node (lf 1892455) (lf 828752501322055700) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 720662262378037388) (lf 1035927976698888232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021381) (lf 123159932829786) (lf 55531042021381) (lf 55531042021381)) (node (lf 1958065) (lf 118759605141536) (lf 1958065) (lf 1958065)) (lf 1116978477548142603)) (node (node (lf 125905692565667) (lf 8043645201829859950636) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 8412724223781565628506) (lf 16040845519) (lf 16040845519)) (node (lf 140204243271870) (lf 999917877283504190) (lf 140204243271870) (lf 140204243271870)) (lf 1144037459110920203))) (node (node (node (lf 9887580933094851559428) (lf 1053967664244621336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106114751783085) (lf 1008906378532274230) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862815) (lf 972865489837752332) (lf 140202833862815) (lf 140202833862815)) (lf 3342661)) (node (node (lf 85771907383428) (lf 954848888681562140) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575583) (lf 119860189937736) (lf 12953575583) (lf 12953575583)) (node (lf 1892553) (lf 972885281584218132) (lf 1892553) (lf 1892553)) (lf 3506547)) (node (node (lf 14966579355) (lf 1117002666804314152) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258823) (lf 136354877866086) (lf 126457663258823) (lf 126457663258823)) (node (lf 2023635) (lf 999900283352629284) (lf 2023635) (lf 2023635)) (lf 900819985864507403)) (node (node (lf 126456052433063) (lf 136350985551916) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107619411) (lf 8634112177562782056544) (lf 6107619411) (lf 6107619411)) (lf 3178765) (lf 1053928081825431576)))) (node (node (node (node (lf 1335429) (lf 1026920777309929496) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672278) (lf 891803993939427366) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391773)) (node (node (lf 1433759) (lf 8043555121041219354652) (lf 1433759) (lf 1433759)) (node (lf 169328146415636) (lf 9371981917422762115126) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101206689) (lf 936849886958714892) (lf 15101206689) (lf 15101206689)) (lf 3539285)) (node (node (lf 153933775577108) (lf 8486511165991677591580) (lf 153933775577108) (lf 153933775577108)) (node (lf 175926222913568) (lf 8486484168583169130568) (lf 175926222913568) (lf 175926222913568)) (node (lf 130857656139946) (lf 972886381230080022) (lf 130857656139946) (lf 130857656139946)) (lf 3408255)) (node (node (lf 864779649745649808) (lf 128649974693928) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 9371954912317672259668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783975) (lf 1071957877524906022) (lf 17114783975) (lf 17114783975)) (lf 704523))) (node (node (node (lf 1220741) (lf 15435874328) (lf 1220741) (lf 1220741)) (node (lf 96768634421388) (lf 864791189785149494) (lf 96768634421388) (lf 96768634421388)) (node (lf 12765696388194831515674) (lf 6493920523659648335884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211569)) (node (node (lf 1450129) (lf 7379562406379015110684) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925142) (lf 128655746220096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 972862191839690772) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 10477894764999764770828) (lf 94563771711528) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713411) (lf 125358553464916) (lf 13624713411) (lf 13624713411)) (node (lf 16040943847) (lf 828752502127362080) (lf 16040943847) (lf 16040943847)) (lf 125351036649479)) (node (node (lf 12013887651) (lf 1144040757645852712) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1026943867054456918) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 891817192172601406) (lf 2089087) (lf 2089087)) (lf 1144030862041055243))) (node (node (node (lf 13422952580) (lf 139646433148952) (lf 13422952580) (lf 13422952580)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (node (lf 1745053) (lf 7231817308207136849932) (lf 1745053) (lf 1745053)) (lf 3309887)) (node (node (lf 10403111059) (lf 8633977032190565351452) (lf 10403111059) (lf 10403111059)) (node (lf 12752142490) (lf 8634085138372831739968) (lf 12752142490) (lf 12752142490)) (node (lf 13208400238163494748198) (lf 8191093040436098662420) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506539)) (node (node (lf 6375612447) (lf 12885426216) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 136354072559706) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007735) (lf 999917875270238240) (lf 1007735) (lf 1007735)) (lf 109955994943499)) (node (node (lf 1026915284114751620) (lf 9371810775139363586092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1513254010252492816) (lf 8486529214475047567450) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3187075) (lf 999917878088810570) (lf 3187075) (lf 3187075)) (lf 1144042956669141003))) (node (node (node (lf 95118293082253) (lf 774704900767809564) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 1116992771199778870) (lf 12953460909) (lf 12953460909)) (node (lf 1008928926708908190) (lf 7305649320498383061004) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293511)) (node (node (lf 954848892909928580) (lf 8634031075386093895708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 128656283091016) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711983305) (lf 6125012669280108625942) (lf 16711983305) (lf 16711983305)) (lf 3424633)) (node (node (lf 1318945) (lf 15033172008) (lf 1318945) (lf 1318945)) (node (lf 180324806475844) (lf 139654620758136) (lf 180324806475844) (lf 180324806475844)) (node (lf 1728691) (lf 972886382169604132) (lf 1728691) (lf 1728691)) (lf 981884780365135883)) (node (node (lf 162730472685604) (lf 8412670155297269645356) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698569923) (lf 9372063005305799114848) (lf 14698569923) (lf 14698569923)) (lf 3326221) (lf 105557411561496)))) (node (node (node (node (lf 1597579) (lf 1026926274868150296) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 8634085127377715462188) (lf 59926672416781) (lf 59926672416781)) (node (lf 1117015867454554312) (lf 118760007491646) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211553)) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 8191246158425383026700) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 10404368998033136959498) (lf 8486529180390187106332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 8412724213885960978504) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742765) (lf 828750302701420570) (lf 7315742765) (lf 7315742765)) (lf 3539327)) (node (node (lf 1008911880453079184) (lf 1026940568519524392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 9371972926716181774420) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929)) (lf 15435874315))) (node (node (node (lf 11074117765) (lf 116554004594712) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 109963377180726) (lf 4228259887) (lf 4228259887)) (node (lf 14698569931) (lf 7305577262904345001996) (lf 14698569931) (lf 14698569931)) (lf 3375413)) (node (node (lf 14027202705) (lf 8265006121918684200988) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603340847750594628) (lf 7231844334202947633172) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3391845)) (node (node (lf 1279038238836817932) (lf 1053936877918584872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 139652204838996) (lf 14161600707) (lf 14161600707)) (node (lf 17114718439) (lf 8191093047033168429088) (lf 17114718439) (lf 17114718439)) (lf 864776894657298443)) (node (node (lf 2751766563) (lf 100067101294636) (lf 2751766563) (lf 2751766563)) (node (lf 14027448519) (lf 1035953265466703958) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529086) (lf 936857586492899398) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 139646433148939))) (node (node (node (lf 352267) (lf 1117012562409111576) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 8043735279319965663286) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 972862191302819852) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 1220629) (lf 10469687324) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9150611986836148224064) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 6494019607249497178132) (lf 16040911015) (lf 16040911015)) (lf 3260783)) (node (node (lf 6375596055) (lf 1026926274868150312) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 128657893703776) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007715) (lf 972870989006585892) (lf 1007715) (lf 1007715)) (lf 139646432772107)) (node (node (lf 30239321546787) (lf 9371846803936382615596) (lf 30239321546787) (lf 30239321546787)) (node (lf 15101206735) (lf 9150621008329054142554) (lf 15101206735) (lf 15101206735)) (lf 3293443) (lf 900805692213133336))) (node (node (node (lf 774698310208405636) (lf 954848888546983964) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 8486484158687564480566) (lf 1466419) (lf 1466419)) (node (lf 1144036915530023070) (lf 828753600296828940) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244363)) (node (node (lf 84022336846697872777953286) (lf 1008892084881113116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292319) (lf 8265096218100487585864) (lf 12819292319) (lf 12819292319)) (node (lf 61030211084363) (lf 7010501420816051503126) (lf 61030211084363) (lf 61030211084363)) (lf 3539321)) (node (node (lf 53328528777241) (lf 16643981352) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564270279) (lf 1053958868151484500) (lf 14564270279) (lf 14564270279)) (node (lf 8121147495) (lf 8781587017975575740452) (lf 8121147495) (lf 8121147495)) (lf 900825483422728203)) (node (node (lf 10994466657705893576714) (lf 9371900847131911159852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681647172) (lf 9371999957110039068772) (lf 186922681647172) (lf 186922681647172)) (lf 3260687) (lf 125351036780568)))) (node (node (node (node (lf 873787397950750852) (lf 1008916274136809496) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532857727317475340) (lf 9150611975841031946284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 136354476007624) (lf 122060287205470) (lf 136354476007624) (lf 136354476007624)) (lf 3309863)) (node (node (lf 3288604689) (lf 100066027552796) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 8265042170506912530496) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 972891878117212172) (lf 15504023779) (lf 15504023779)) (lf 3473755)) (node (node (lf 14698143899) (lf 9371981903129110954012) (lf 14698143899) (lf 14698143899)) (node (lf 869299194036617376) (lf 9371954905720602493000) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69826438324303) (lf 7674566195271317061658) (lf 69826438324303) (lf 69826438324303)) (lf 100059182202891)) (node (node (lf 2885984291) (lf 1026943867054456872) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 9371999948313946046548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3080313) (lf 999900283755282474) (lf 3080313) (lf 3080313)) (lf 16644137080))) (node (node (node (lf 188423) (lf 1053958868151468056) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 8633977046484216512566) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 3422724115) (lf 9150449837458353291292) (lf 3422724115) (lf 3422724115)) (node (lf 16644513974) (lf 1026926274868330560) (lf 16644513974) (lf 16644513974)) (node (lf 1603340847750348836) (lf 8191075026037589147668) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3539301)) (node (node (lf 86322065875085) (lf 954863182198259752) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 15435874390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773485263) (lf 828759099197227040) (lf 140203773485263) (lf 140203773485263)) (lf 85767678558219)) (node (node (lf 2751766533) (lf 8412535047308448284716) (lf 2751766533) (lf 2751766533)) (node (lf 14966972619) (lf 1053968763756265558) (lf 14966972619) (lf 14966972619)) (node (lf 140204310388927) (lf 118761215950928) (lf 140204310388927) (lf 140204310388927)) (lf 1144034160575987723))) (node (node (node (lf 1400971) (lf 1053965465221333016) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681343016) (lf 8634031089679745056822) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825364451415) (lf 7231844329804901122060) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 5704458261) (lf 126454307012636) (lf 5704458261) (lf 5704458261)) (node (lf 96114251527134608588390430) (lf 9371999937318829768768) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892581) (lf 936849887495585812) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 12819112095) (lf 13422362664) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 128658162139236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 882806693040783396) (lf 811059) (lf 811059)) (lf 1026915279751708683)) (node (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322158224) (lf 8486529217773582450784) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3449251) (lf 981870486713761816))) (node (node (node (lf 81605370723245044590002182) (lf 1026906483658653724) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 8412724203990356328502) (lf 1499315) (lf 1499315)) (node (lf 193520556818464) (lf 7453250294686092181516) (lf 193520556818464) (lf 193520556818464)) (lf 3211601)) (node (node (lf 10604437650) (lf 1144000075715493916) (lf 10604437650) (lf 10604437650)) (node (lf 140200551833775) (lf 9150539933640156676168) (lf 140200551833775) (lf 140200551833775)) (node (lf 109412288176133265261609002) (lf 972868789043773462) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391869)) (node (node (lf 53330676293649) (lf 1008922871206674472) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564270277) (lf 8412697198885266473044) (lf 14564270277) (lf 14564270277)) (node (lf 8523800663) (lf 828759099599880230) (lf 8523800663) (lf 8523800663)) (lf 105558888153099)) (node (node (lf 129204227498147) (lf 1035922479141011500) (lf 129204227498147) (lf 129204227498147)) (node (lf 186922681532436) (lf 738671711003901972) (lf 186922681532436) (lf 186922681532436)) (lf 3408153) (lf 981879282806915096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12214255640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 8412697176895033917484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834326425623) (lf 101166076616740) (lf 47834326425623) (lf 47834326425623)) (lf 3244315)) (node (node (lf 1302667) (lf 7379472334386467536924) (lf 1302667) (lf 1302667)) (node (lf 3422855189) (lf 8634103147273783115830) (lf 3422855189) (lf 3422855189)) (node (lf 15101321425) (lf 828759097855049740) (lf 15101321425) (lf 15101321425)) (lf 3424597)) (node (node (lf 1261025489527685140) (lf 9150566931048665137180) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028272) (lf 1144024264971305032) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411765419) (lf 118759605059606) (lf 131407411765419) (lf 131407411765419)) (lf 3539325)) (node (node (lf 106113677893777) (lf 119852807929896) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 8486511196778003169364) (lf 1663051) (lf 1663051)) (node (lf 17114800375) (lf 936849888703545382) (lf 17114800375) (lf 17114800375)) (lf 981894675969933323))) (node (node (node (lf 4630683653) (lf 14630469656) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 9371999926323713490988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765696389844703002698) (lf 6051198665889813790732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391789)) (node (node (lf 11879456909) (lf 8412535038512355262492) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 123158187999296) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442819) (lf 7231817312605183361044) (lf 15772442819) (lf 15772442819)) (lf 3375457)) (node (node (lf 18143888236557) (lf 864785690750451752) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 14227783764) (lf 5033746499) (lf 5033746499)) (node (lf 13503584176538449985582) (lf 7453277323980437848090) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 5771558923)) (node (node (lf 11476983971) (lf 1053967664244621352) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 1053962166686400598) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 972891880533131312) (lf 1007707) (lf 1007707)) (lf 1026937269984591883))) (node (node (node (lf 13422952580) (lf 125351037157400) (lf 13422952580) (lf 13422952580)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (node (lf 1794205) (lf 6125012663782550487052) (lf 1794205) (lf 1794205)) (lf 3522871)) (node (node (lf 10403094675) (lf 8043681221830785957916) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 8634058116775067467840) (lf 12819194011) (lf 12819194011)) (node (lf 61029808136231) (lf 7010501419716539875348) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 2214846491) (lf 1053942375476805672) (lf 2214846491) (lf 2214846491)) (node (lf 11953868501719538221060) (lf 125358956118106) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040730801) (lf 972886381901168672) (lf 16040730801) (lf 16040730801)) (lf 1144000075715018763)) (node (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 8634085152666482901082) (lf 1712209) (lf 1712209)) (node (lf 140204243140798) (lf 8781650085962545086532) (lf 140204243140798) (lf 140204243140798)) (lf 1053967664244621323))) (node (node (node (lf 9887652990688889487364) (lf 1144039658134208536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 1026920777310191670) (lf 11879702701) (lf 11879702701)) (node (lf 140202699612367) (lf 6125057699778824273932) (lf 140202699612367) (lf 140202699612367)) (lf 3162439)) (node (node (lf 954848892909928580) (lf 8043735265026314502172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114341567) (lf 123158724870216) (lf 17114341567) (lf 17114341567)) (node (lf 16711999689) (lf 972886381095862292) (lf 16711999689) (lf 16711999689)) (lf 3252619)) (node (node (lf 12819095703) (lf 14227767336) (lf 12819095703) (lf 12819095703)) (node (lf 126457663250626) (lf 139653412798566) (lf 126457663250626) (lf 126457663250626)) (node (lf 2023603) (lf 7674701308757696561188) (lf 2023603) (lf 2023603)) (lf 12214255627)) (node (node (lf 1035927981531652258) (lf 139649520484396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (lf 3195149) (lf 1116978477548142616)))) (node (node (node (node (lf 1597573) (lf 12885426200) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 9371927868729675431980) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930389) (lf 936839990213214246) (lf 136904298930389) (lf 136904298930389)) (lf 3440925)) (node (node (lf 1695903) (lf 8412490002516081475612) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 9150639002936354357302) (lf 20669825044) (lf 20669825044)) (node (lf 123709622460577) (lf 118759604977676) (lf 123709622460577) (lf 123709622460577)) (lf 3359063)) (node (node (lf 1269787) (lf 8634085118581622439964) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 8634058121173113978952) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857655943338) (lf 999917874599149590) (lf 130857655943338) (lf 130857655943338)) (lf 3441023)) (node (node (lf 1008894837821505680) (lf 136347495612456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206509461699) (lf 8486529211176512684116) (lf 129206509461699) (lf 129206509461699)) (node (lf 17114783927) (lf 972885282792177702) (lf 17114783927) (lf 17114783927)) (lf 14630469643))) (node (node (node (lf 1351813) (lf 15704342552) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 8043645207327418089526) (lf 1433647) (lf 1433647)) (node (lf 104576584825607806998102042) (lf 828743704692031500) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244337)) (node (node (lf 1712273) (lf 105563585773596) (lf 1712273) (lf 1712273)) (node (lf 9076626847213796245654) (lf 136352327729216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930162520101) (lf 8781343814799604269076) (lf 59930162520101) (lf 59930162520101)) (lf 3514795)) (node (node (lf 10477894764999764770828) (lf 981879282806915112) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 126458065109076) (lf 14161584323) (lf 14161584323)) (node (lf 17114718443) (lf 7010501426313609642016) (lf 17114718443) (lf 17114718443)) (lf 136347495104523)) (node (node (lf 15235113123) (lf 1117021358502264872) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1053965465221333078) (lf 7449731143) (lf 7449731143)) (node (lf 69826975227999) (lf 118760007991358) (lf 69826975227999) (lf 69826975227999)) (lf 123151745466379))) (node (node (node (lf 1138699) (lf 1008926169741606936) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 128655075131446) (lf 12819226791) (lf 12819226791)) (node (lf 123159933780124) (lf 7305604284502109274124) (lf 123159933780124) (lf 123159933780124)) (lf 3326271)) (node (node (lf 12013723795) (lf 9150485866255372320796) (lf 12013723795) (lf 12013723795)) (node (lf 12752076954) (lf 9150593972437638709312) (lf 12752076954) (lf 12752076954)) (node (lf 16040911075) (lf 8781388850795878055956) (lf 16040911075) (lf 16040911075)) (lf 3539307)) (node (node (lf 2080595991) (lf 954868679756480552) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 139652607492186) (lf 125908377182341) (lf 125908377182341)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947)) (lf 327691)) (node (node (lf 125355399856260) (lf 109962706092076) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513262256791076880) (lf 8634103167064992415834) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3195139) (lf 8781650092559614853200) (lf 3195139) (lf 3195139)) (lf 85764591550488))) (node (node (node (lf 95118293049477) (lf 864776894657396764) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 1144014369366655030) (lf 11879686289) (lf 11879686289)) (node (lf 1144037465621479582) (lf 7453223273088327909388) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3490121)) (node (node (lf 116558702747780) (lf 9150539909450900865052) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117039) (lf 136352864600136) (lf 140200686117039) (lf 140200686117039)) (node (lf 2040009) (lf 828747003898052630) (lf 2040009) (lf 2040009)) (lf 3449251)) (node (node (lf 35736342749213) (lf 15301640232) (lf 35736342749213) (lf 35736342749213)) (node (lf 119310502125765) (lf 981901273039814740) (lf 119310502125765) (lf 119310502125765)) (node (lf 135255098540210) (lf 8191246171619522560036) (lf 135255098540210) (lf 135255098540210)) (lf 1008906378532012043)) (node (node (lf 162730942472230) (lf 8486457131592242069548) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (lf 3162383) (lf 327704)))) (node (node (node (node (lf 1335443) (lf 1053947873035026456) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9150593961442522431532) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159866671304) (lf 118760410144836) (lf 123159866671304) (lf 123159866671304)) (lf 3277089)) (node (node (lf 2214731789) (lf 9371720694350722990108) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 7822320312737077985344) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 7674755338759085572108) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 10671595675) (lf 8634103132980131954716) (lf 10671595675) (lf 10671595675)) (node (lf 106115624272048) (lf 8486511190180933402696) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693613) (lf 7231844337501482516506) (lf 7315693613) (lf 7315693613)) (lf 85763786211339)) (node (node (lf 1008911880453062800) (lf 1035947767908483112) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053955576127045770) (lf 8634112170965712289876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 25233924214) (lf 972874287944171562) (lf 25233924214) (lf 25233924214)) (lf 15704342539))) (node (node (node (lf 13221601413) (lf 981901273039798296) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 8043681236124437119030) (lf 7449485359) (lf 7449485359)) (node (lf 14698504347) (lf 7453151215494289850380) (lf 14698504347) (lf 14698504347)) (lf 3391797)) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 9371900858127027437632) (lf 12886417590) (lf 12886417590)) (node (lf 1603340847750594596) (lf 7305631310497920057364) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3424613)) (node (node (lf 1279039888305586188) (lf 1116987273641295912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 14630469718) (lf 15235342531) (lf 15235342531)) (node (lf 17114718415) (lf 8781388857392947822624) (lf 17114718415) (lf 17114718415)) (lf 10469212167)) (node (node (lf 6778298403) (lf 7822239236948668891180) (lf 6778298403) (lf 6778298403)) (node (lf 14966989007) (lf 1053967664244621398) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902398014) (lf 118760544862278) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008926169741606923))) (node (node (node (lf 614411) (lf 1144034160575987736) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 8265096208204882935862) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701915) (lf 8781343810401557757964) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 5704425491) (lf 119857237147676) (lf 5704425491) (lf 5704425491)) (node (lf 69823350956087) (lf 9371972915721065496640) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577781959) (lf 972874286467776532) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 6375858207) (lf 1053947873035026472) (lf 6375858207) (lf 6375858207)) (node (lf 47833655337027) (lf 136354475212896) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007699) (lf 828759099465662500) (lf 1007699) (lf 1007699)) (lf 11543085067)) (node (node (lf 30239724216359) (lf 116559775957036) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206729) (lf 9150639022727563657306) (lf 15101206729) (lf 15101206729)) (lf 3318163) (lf 10469212184))) (node (node (node (lf 774704907278172292) (lf 85767678656540) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 450611) (lf 8634058111277509328950) (lf 450611) (lf 450611)) (node (lf 1843297) (lf 8191102043237306908684) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 84023517438318590189256710) (lf 1026906483659030556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325175) (lf 8412670170690432434248) (lf 17114325175) (lf 17114325175)) (node (lf 61030076801099) (lf 972867689532129302) (lf 61030076801099) (lf 61030076801099)) (lf 3187075)) (node (node (lf 35736342732817) (lf 17046683688) (lf 35736342732817) (lf 35736342732817)) (node (lf 1646791) (lf 1117009263874195540) (lf 1646791) (lf 1646791)) (node (lf 8121147479) (lf 999917875538673700) (lf 8121147479) (lf 8121147479)) (lf 12885426183)) (node (node (lf 90068884478223274941366282) (lf 981879282807259180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 186922681647124) (lf 9372063007504822370404) (lf 186922681647124) (lf 186922681647124)) (lf 3293455) (lf 139646432772120)))) (node (node (node (node (lf 1409392645) (lf 1053952271081603096) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 9371972904725949218860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1117015867454554312) (lf 130856380227694) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408169)) (node (node (lf 5436088337) (lf 7822239228152575868956) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 9150485886046581620800) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772459235) (lf 8781650055176219508748) (lf 15772459235) (lf 15772459235)) (lf 3490139)) (node (node (lf 14698111123) (lf 9150638988642703196188) (lf 14698111123) (lf 14698111123)) (node (lf 106115221553312) (lf 9150611991234194735176) (lf 106115221553312) (lf 106115221553312)) (node (lf 69826438324271) (lf 972865490777276442) (lf 69826438324271) (lf 69826438324271)) (lf 105557411430411)) (node (node (lf 11208532131) (lf 1035951066443415592) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (node (lf 16711884985) (lf 936849889374634032) (lf 16711884985) (lf 16711884985)) (lf 17046683659))) (node (node (node (lf 319495) (lf 1117009263874179096) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 9150485880549023481910) (lf 7449600047) (lf 7449600047)) (node (lf 120410684874907) (lf 8781316788803793485836) (lf 120410684874907) (lf 120410684874907)) (lf 3522869)) (node (node (lf 5570207763) (lf 9371810766343270563868) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 1053947873035206720) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789605) (lf 8781370836397368541204) (lf 15369789605) (lf 15369789605)) (lf 3408231)) (node (node (lf 10537361557) (lf 981884780365135912) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 15704342614) (lf 1613893) (lf 1613893)) (node (lf 140203773485231) (lf 972874287273082912) (lf 140203773485231) (lf 140203773485231)) (lf 981870486713761803)) (node (node (lf 6778331173) (lf 9150404810258172526636) (lf 6778331173) (lf 6778331173)) (node (lf 16040714443) (lf 1117021358502264918) (lf 16040714443) (lf 16040714443)) (node (lf 140204310257855) (lf 999913478834339920) (lf 140204310257855) (lf 140204310257855)) (lf 1026943867054456843))) (node (node (node (lf 1663115) (lf 1117015860944044056) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 9150539923744552026166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 105784551419033653416149022) (lf 7305631306099873546252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 5704491029) (lf 128653330300956) (lf 5704491029) (lf 5704491029)) (node (lf 11732696719070564040734) (lf 9372062987713613070400) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16711999717) (lf 118759605043220) (lf 16711999717) (lf 16711999717)) (lf 3359091)) (node (node (lf 14966595743) (lf 954873077803057192) (lf 14966595743) (lf 14966595743)) (node (lf 113263121064130) (lf 136354743648356) (lf 113263121064130) (lf 113263121064130)) (node (lf 679987) (lf 891813892295540772) (lf 679987) (lf 679987)) (lf 1053936877918584843)) (node (node (lf 100067236438178) (lf 125355869110316) (lf 100067236438178) (lf 100067236438178)) (node (lf 1728595) (lf 8634103170363527299168) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 1008892084880637976))) (node (node (node (lf 1187979) (lf 1053928081825529884) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457250336) (lf 7674611223571009454092) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260753)) (node (node (lf 12215050386) (lf 8265123215508996046876) (lf 12215050386) (lf 12215050386)) (node (lf 140200551833759) (lf 981894675970048072) (lf 140200551833759) (lf 140200551833759)) (node (lf 109412288167125515646877738) (lf 972874286601994262) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3416479)) (node (node (lf 87045020344130017658339344) (lf 1035944469373550632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646789) (lf 8634058127770183745620) (lf 1646789) (lf 1646789)) (node (lf 8523800631) (lf 855785095410728998) (lf 8523800631) (lf 8523800631)) (lf 981890277923356683)) (node (node (lf 15772000427) (lf 1053936877918928940) (lf 15772000427) (lf 15772000427)) (node (lf 14564368533) (lf 118757188919316) (lf 14564368533) (lf 14564368533)) (lf 3424537) (lf 1008900880973791256))))))
set_option maxRecDepth 524288 in
private def p26454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0e36e86c28d731b7435c45d98e161762362c70b0d89194632886da8d03194434046658ca21992352c6a50db1185e36b86168b571c1c2d547018e0a16aa37ec6fd0b551b9638185aa8dbf1c042d545618dca15822ecc6df0ac1001e2ec80068ba7174c00345d18ba2001a783c1471e0d3b1e2d38ec68b6f168c2db4e2780ba389a710c05d1c410e5602f839480ef016403b439780be0e5a1cdc05f0735081e02e820681a7016c069412180b604826ffc3331bfd37b60178dec9d2302bc74841978062065a783c053017604940884f05894e0072781c63b0c531b74314415b82b60402780c67b079d123e247819084c308d41304eff8a5e1722326c6a50c9919e622c89f68c3b194433c46038dee180a2eac0070baa187277ec1bf1bb93bee1288eec88eb020404284749df309342a04ef7805e011a212c4251bbd3bd61db854a9d0f00ac7434df5805e37d2707c02f1c1d3a5604b8e949de70ddc02340b5816a3bc61db80929ddf3a4c033404d80620132776c4d503c13bae32f865d06193ba630286688733017c1cc4ee797b22f1c22c8ba69dcb19ec1e846f98cd219ce37c86729dc7017412080929dc309bc04945f58162063a03ec07d0bea03da1cec05f07393b7e12180929dbb0c1445645ef89ee377a1ccc3b30731173603e85cd0bdd3b6e02f83bf07313b662d882de80e7020404380729bd311e46f44ed78bde01f20e9c1d303b93b562cf82ba8dc31bfc37085609da709b418d4ed1860a098a745c47907a10b762d882dc8c971b5c32546078bf2181a2e7c00700fa3a2c2e74ecf818a3b360b480fc8cc71b9c3314ecb834208a2749ce9300f93b260d081c88be317c403e4de980fa0f446f485ee81f7059c07d4ec787ca114c2144ec588a62f8a0fac05503e93b0e12c830c9d8313740e74ebf8b3e0b0275ec6810ca217b275dc6ed0cad3ae63758ea69d6f3adc06c80dd11d93ade41e80df0fc9175635285d49d6b090c0ef4eb38b323ac62d586eb0dfe1bf2757c63b0c431b743104ead818a03fa755c3e30bbd3aa670e847c9d4f15cc2cc4ea58e1a1a6637f86989d47386c0f482889cdb39b423e46ed8dde1bb22fbc5f700f91a1637f86849d43041414545b78afa11642db45db8bb616aa384c70b0e1239c274fc0a300e1188e37b86229d3b00bc7064383815e0e0c025461b8dce186a74dc02d1c193a6602f83988c5b0a242f3ce6f0b3101d602c807484bf179c316825e9d2f1be42f34e7d9cfa097a6efc5610b56377c36f45e38bc616da742c4b70ac23a1435946258df2189274ac147024e01f40328e938bde1bdc2f2407180b200ac03845f38be601f2335c6e70cd53a460178df284b7018c12d85e70c5b1be43164e8f80be18ce1d9809281eb03d403e45f98dce17e22fac5f90dce17ca07ac5f50bf603d22ebc5d70c65182636b86089d1b016403944e189c2073a302c6f90c09199e37b86669d171be42f84e89810209ca743c0a300853a1638586de9d071c34363c6ff0d8d074e30e807d0bae17da0e5c1cb001a074a740c37d009139fe12d8e7d80fa18ac37b85ee9bb337642cb4e7b86560d8a73cc00f003607221bcc03106f1178e38485e30df71bec2d54ddb8ae6376a323c5350b8917862f086469cef06a40d5856e8bbf0fdc345859b0bbe1bca73ac17508f939ce2ba85969ce315cc72a4e6f8dd618de37f86369cdb1aac2eec5dd0dda165a735c6ed0bba195c1834e6984aa0c1a2e6c5cd0cf60f32733c58106b6102a732c58b056a1682731ce01003939860d080350399397e2bf85b69cbb05ec1844e5b8ca6190638586409cb31a1437f86a89caf05e41844e558b4616da31cc6390612177432b4e538e121c2c31a4e518516380e2d58e030c71393e07982969c9b09dc725c1d905291b8e37185609c93183c343c6ef0d0d1a5e34b870b0c15391e2c385c49c8b18f408686018bbe1802721c6831c831c2c34b4e3f8d2e1c2c3744e3d816209ca71dc5dd0c8a0a5a71cc5610d361bbc3714e378d061a3e385868e9c6b0b341678283040d38ce714856e9c63183c717c6ef0c7138b618d8e2b84e209a40494e29802e00642554e27835e09341034e258b0a388e079840c9c4309241034e1f8b2e11ec70ec6ed0dde1aaa70dc57f05ae0a5270cc3e107e9385e005801906a5068e0d181a105a1385616682d11c2701740d0824b040d384617382cc9c1f02b40214e0d870a0122705c0c901c9379e1998de69c13017c1dd833307391926040808508d90b6e11a826105b618ac37b86489c0f0214047818e808b02ac02245fb8dae17ea045c08b003938162d586b71c071bbc3804e01834606942b74dff87760d7a6fec3c5012537ee0af846c9bf30e841e74df782b6063a6fac0ab0085065e055837d008906460cb8081032137ce1c180469be3161c2d04def811a064a6f6c0ad008d37ae1bf80469bd31bdc33d4de780be0eec1ca4de582be12240c7446f80be0cb46f2446b88de023c2354379815e0de40224de587660e526f1c5ab060e1bf437f86548bb71c042ee86390dfa176c3758dd29bc316ac34b8ddf8e161bea6eec599096e1bac35ac6ff0d69086e10d85ab0c521b743814ddb8b3216d46ecc6e91baf1c2c3844dd58aee166a069c0d302410fae2bc859a87d30fa41f5801c9ba7166c2a9828883cf069c12481e69ba3169c22983e5084d) (q (ReplayFast.packedGroup 6 0xc6a2b0c5810ac2399a823c4e9039d38de1f090451c6e3892822c0dd1f55410e21b8394a0830e1402541d38466074a81fc27d059940f60b080fc83bb066c11e81dca0771134072502d805640b2740c0311d0140e6007801500360fa420143c387860d8281bc08f010a065281ac085010617042a05033865a0e52818c58f0b8919de1c585250d4a19da76cc157047e3b62817c33b0add40b60518046a05705ec814cf730b39409e2b78503877e140c19d8396a04b1b9436584faa04703f41595021a0421f8406e88e8a043036406f8838a03f10a434bc6970265407629a901b8b1a170a25dc02d00910d561a1835507f2156c2af84bb1fee0a2a1aac6890d1a1ae431f8354a0330d0c80bc49709693fae2a885531fd540562c782ed0b8d404e0ae8fbca023115c213500f85ae0c22806c03700ed11fe228847ea017036c7d550098b06126c6ef46478b1a191a803c21118f13efe7df847ca00b15dc759500388da1722800c5190b6932966598ca5024e30ba7ffc5e705153ff602c800900ba004c0e7822a9ff7016402e82289ff312dc7fbc6b90c753fd602c805d04da08a27f9c27701b20a2a7f8c27705153fbe221818e9fdb0f8c1fb4e4f8b0a393a7f5c3f71fd30a2c7f3c63f0d193f9600480130391133e267856e9fc71b2c27e4f6f9ede13f27f0c05f00ba3c8a7efc5791fbd38ee71d870e9fbf0a5c2cd85e10de93f7622b842898a704ac0928c529fb71b5c3874fd987c63e067c086de9f3b3e741fa4fd78a5e152a632c12918c93f5612481a703c1085e31b86af042e0a3a0d6c1ad035e15ba7e9cdd108a61a647e8c6a908f937360cf81e09a93373423c8d489f9f15ec2da4fcd816205740494fcb8162057c0494fc987860d927e3c2410a16081a384c7090dd13f167de809300b60b42752ceb107d518767528428800f18740034fc3856e16827e0c4230711097e010825e9f7f1ab43804fbd80ba092c0494fbb8912050c0c946078caa0c2203ec03d00f904460a781110c0e03da7dcc5910add07de118819d041607da12fc21104be019a081c161019a040a7d2c3bb1f493ede16a81f305953ed62a785b29f670b847d8c27d05953ebe6eb85b29f5b125425b4fab87c20fda742c4951d093ea622c85b701df11f4356871281d303bc00580e89f4f0b542db4fa586660d827d1c6b70d910d56146855d09750d461a8800f06a93e8613b8f9f8c7e0a227cec68b0e013a8e13b82d71d460c1a7cdc45708f93d662898f58885f11742174f9983660a227cbc45908f93e5613b82d7052d3e4e37286cb09fd3e462af828a9f1f07fc1684f8d893e142a7c5c2d505993e2630887009f0f09d41454f8588ae10aa7c1c05300ae3d141f1869b1f031a1c1fb4f7f8d521aac34286ed07ee15442cd4f7d82f6120a7bccf7905153dee25184a100393de62a9859a9dc3099c7704f778a72024a7bac59b1ee73aec1844f7181be04d27b7c6cb0dc93db616a83089ed707fc2864f698b5615342cd4f6783fe0b2a7b2c2e71ebd3d8e136854a9ec30b547afc52f0b893d761268f5b8342081a7acc05700aa3d1a7abc6ed0d913d562ee860e9ea705b418d4f5180a601447a7c17902653d367638f4b8bba1a6a7a4c3b707b6024a7a3c49709fd3d161f1842c9e87016405280929e83002c0e4436f86560dbc1af4f3f806e3a3279ec039039d3cee252850a9e73110c090800b1d1910ee21d80d29e6f02b46f5c0311bd53cd604d802300cd0e061c0804a9e67059c07e4f0589523c1219bc42108d90cd619b83350add3cc629b85c286270914058831304e5182630485e900c93cbe0d181ce9e5b0e943384e039c060a32795c01701c93ca672d83069e4f14f42e14f258016010a791c52f0a1d3c8604883dc9e3f0c0478ec27d05a11856302861502fd0b961728092816b09140b580b49bfb05ac6fe4f1b8a62024a6fec2531bf93c661e083649e2f127c2884f1587820d7a789cde11ba137ce0578df29e230a2431b8655060d17ee07b85d38bf6174a787c4e903953c3601a8e8c9e17176431a4f0986460d72777c02b1d193b5e32e85aa8ac31a542b04ed182ce0402745c03501523a3272fc0c1028e179430181109bb702a403a470b8166063a383c5ab06631974184432f86620cbc2b7470582a219c2381c2950dff190431a46fd8e021ab423d425b846607a404c80210422096a37bc0b307b90ac606280fc85530aa42b382b084b7014412d46ef80a23bba0e9c03f03a5178e2d185e28dcf0e9474546e3846a3b4236ec03903911b6e2d18dda8db3168c72f45018b4a140227fc5a509fd13f62d284fc89f7169427d442f8b4e10ba215c5a70855109e2d384268223014c08841db807e076a033c05100cd07de02a81f68227014c089411580a604521aec04106b9018e02880628717015c1c541dd807e077207cc03d01f103de01e80f68713015c1c4406580a20192034c05100d10e3602b838c8b67168c2d9442d8b4e10b2214c5a7085116d62d185b48b73168c2dc46d78dde1b8a360c6ef0d811a4e37786928c8b1bbc32245ff8dde17fa35bc6ef0d6d1abe37f86fc8c4f1bfc313460d8dfe18322e8c6e70ba119c637b8ed68cbf1bdc338465d8cbe197231fc65f0c7d184e32f86128d5b1abc356469f8d5e1a7a34ac6af0d291a2e357868a8cdf1abc33746118d5e1842365c6dd0d95) (ReplayFast.packedGroup 6 0x409c8cc90cd232a2cc28cdc63d0c7e1a2c2d5855707f546668c58b2ca04f161c86a85c3058610d4813518785ee46162c785c69fa33e441fd4ad383e60e1c5698b2d219a2cc2569c447070e110c21b81f315a6433446f8aad219a2cfc5aa8fd116d52b4e0f9918515a62edc5fa8bdf122e3f461f0817908b2461c7e85185955207cc8cb890b230a23dc48d84590e1a15f472a8ef305aa40fc453519781be2d4459d8b6102f2417e22c905f1f55465686688df01be2da48c9cfeb0b361bac31b8f91230d462e8c580df11b5462e8c58b5ea3230f847c0518f97e646365db90f9122d462e7f5859b0dd62cec1f09186a31311647df51878d0a0fdc06f88df230b1b1c7a388da86630cc438a518382423c7a85ad0b50b8d460628986aea2ff09dc1f28ddea2fb09f417a82caa2f70b2c0b18120a2f306fc8bbc5a5092e144c8bace05096d418e13b9062a04b169424b85132049311e02980510f2a3f542638c46a2e705e40b98858a2e344842cd512b8a3644aa8b7c57d08ba178a8a0c91f15b605e48a050e1a1c222da8b6c08f06012afe3758699157d45ae2a88e548fcb05e43f24abf958e374455f516988b22e8a8b3cbbb1fa62f4a8b2c6c90d6e405a8b1c2d71ee503ae00c800f01d545861f086d6a2bf09dc146515990d203748ac515d81ba0a2a8adc1f321993aae06e8eaaa2b33fac75551578aee2eea7a3c5131e8d45562af8288933306fc4cc51538afe0b5c2da51518d3e1c4c2d9514f9dc2152a89cc5a5093615d48354f4b9e96447a879c2771e163fc2366c57b0a3643fc36686cb05aa43ca366c3e30b4a126c2bd90ff0d921b3436b869f04ea44e47a2514d855a05860b080cd0241452e2cd86eb219f18dc34290cea293157c1fb51479fce0fda8a2c1b3067e130a721cdd11c863eaa8a1d0630b393e1e7c382cca2830b5417b8a8f227f18e47f8513d85c240fa89dc6eb0b393de635786df0dd638bc7bc5139821e0b3289bc45d175d44d60bc8136a2673e2409b51319bc2447a895c45d225544be0f484caa25b15bc166858b060144ae1ad8dc8a25338bc1474da38c6a0a2269ecd9f1a7a11e46d1512783b20a62892c45708b22dba3f4c0df01ba1fa2891d0cd15ad448668c86eaa23f0f8c808511d87c640442b98f4aa237117482951198b0e3cc288bc0df1209445628d86daa227115c3845111837e26ba887c5c70ace0b32886cac31fa62af22eec5dd061943e61f090f89c7f144c5654ad995662b6c5638ad91e8a38fc739510b801e073a884c3bf0a9543d61f090f4a20f09ac11651058b4a09dc8044ed79dae0c2a70ece1d0b39440e70e8482a2030d6c26450ff8936146c28050fd8342130a87dc3431c3143e606f90f4a1ef0d6c67350f58aee177a2eec5dd0cad41b683683eaa1e71c442da4f739ee60faa878c1c7098543be2d58f930c7e157414550ed9c5e0a2a875c159012543a636f90e79c5e3fc2872c5a5219a1b7c7c98b85121638bc2ae80df05153e4e2d28f92a1c715cc28d849b213a14027abcf570b3943860ba8814a1bf3374659847919c1437606f90db87fa43667f3828ea1af05e409850d58b0e171a869c0c701d943462a5824d09ba1502866c5a50a264332867cf9107ed433624b8f92a197168c864c5731d65431e758859c8cef0eb433b50c58156012a131c0a104c53fbe0ac8feea0eb008483a50198a264062861c09b00c93eee0af8fba9f9b09147e641118182044279cc44b1e7110be1f2842e8dcf027c37346e3813a1b8a850c1a921410e261d08388a12f059484b5077803e41da81ec0cd20793bce16b86d89c4f02b4779443b82ca10ea282c5051c4d1efe3ad81c10f7d4306006800f217f081c0488396a17b020c042820700360e5a85dc3c5049a024a85cc3c106dd42de718828aa16b159c165421d83820872859c27d055542c60df8748a15f1adc25b50ad9e963742855c2ed206142a60dd85171f59429e12181e4a14b07b47d686b50c3d428e00b800b039d428614d81e2a13f067c0f1509d9eae166a84dc0a900e1347e1e2816b0b8211c2632c03901d9315662a8c651a3d3856168821f1c293bbe1a1895c83b7066c11d81da9bb3028c77741cd83420732269c5731bb10e2619283888787134c1e14e21834e388284cc0ab2081425e1de843d08e1425684a81b9037e223a84ac86d038221f27f7c13b1fde0482849c0b1031a112c0ca509183fe0892847c0ad208142360258049010a422e007835ea11309dc6ef508787c60fd283ec3e320f937666ec85b283a7066c0e950859cd61672841c43d024142060a4809d00f941fe0e484c2a0fb1a141fa507b87e215ba62ac12b024a315283cc5650ada0aca83bc12b012e0192337c5151d650db62cb866f06d941d61088066a0e71bc42ce50718c7e0a3a7bfcf7f02f2120a384c7091d4d074e0f481d28bcf179c7f84f018ce23c02837c11b207d41b637586371fe141ae2cb85d90dd141a624b8513096d19be33786f29d2b014c74a44b5892a12d268cc637051d344e0a48d1298bf41a468c812918bd41a60958125189d419e2b985b2a0cb0c9c1c450638dd6418631b8288a0bf1a147e8505d84da0c7a82dc44508d9416606e83fca0af0c3c2a28e469e2309dc78850559e160a227d7cfaf0d4d414e16b86d920a30c1c827c65d0e29413631b828aa0970b54723504985ce))) (q (q (ReplayFast.packedGroup 6 0xe1c86691969eff0e1c03e81f315ba022c09180df23253dce77590e495bb005c00c90be81174304045801b035f0cec196907e81170e5c04581af034222fe26184eb06a5177684e8f4680fb017c22385dd00fa10dc16782d1050609f445f8add22320e5c0078ee1208e089256ed10321da0c0245fc081011e0e5c0078e8d208e08aa03ec07d088e177445f90b5230e467416a844316662a8456e88d29d4709dc7cc4add9656290c0bc8f7295a705e438348bf888e01f4469844700fa17748768b331542110c45f8b351656290c0bc9162917f09f416582d5166a2cac18587150b6e2c9a03ec4470bba01f485a9187233a0b5422188bf15a6037c48f88bb11520fac13b86eb0dea18dc32e8289060e06cc12a822495a713e48a08be8917f111c03e8443233a461c80e85a5117e2b4c45e88b91132126c2ba82770b361bac37083e111612b4e2ee844700fa42d422188bf05aa2b4c21b82d104ea159c2b58f31072e0cb426181b322862382569c5a5156616ac357865d0c7e1bac470830704aa08940d98dd2917f01f42ee90b505f646748c384472206017c45f82b9086e0b442b382851e62170c1cb800f1dc203b411485431e86037c86f8aa6917f42d417d919d230e017c45f843705a209d42b3856b1e620e5c1968ee1098608a40d9806101be0a3431e863f0c221bd409b817914920fac5ab48bf8b4a037c06b8cbf15a643a4540471181be13e45b440d781be13e203ec07d088e035c22188d881af110c06b44f99fd6452a06bc07d16ae037c7c38b5880fb111c2ee90ed00fa035c48f8921117621fc2b9859b0dd61ba437a86370c82197427c8ea3115113e648f85730b361ba46eb827d05960b542db88f881af111c87680d715b62b7406f8f8681af1c445b4407d8bba111c8768f7f00fa22fc45e85730b361ba46eb80d711320ae413b84f91161440e041809104ce0e5c114800f1d1913e66eb85730b4a0f8422c85d920ce13e46ce50ed84da44241128229072e00d400d8e8d010602a47b18ec10a81035e13e82cb05aa16dc458407d91c2238c39c85730b361bac37486371bae43b444e827705ae458c8a9828b1fbe16dc0b8817d02f6147c28e80d700f943b647185730b361ba46eb827d05960b542db88d49eff17747bf8aaf21c7037c7c38ab0a1af15cc868c5a51d653dfe38880df02f22db48138f7f14a1409e16b913e9eff037c13e82d10616043c34690d707ee183c2af90ec8617184c32e817905a20b2c08782d51e9e0c2c030825504513bae2898b5095a72abc65f85a502f216ac06f865d0c26435c09b810f00c20b3c11482d515a532fe2898b5e8e233bac12a8711195d2b4e12a830a9567144c46d471183660892367c51b2049179e0fc827d207e0bd489645dd888e2b4c22185dd203a409c8ce8437221e0b542f38b2b1542234c5998e570cae1bb47398b2e8bcf443c36785e7123e2fa406f91408d9f461c0f983870bce238480e80df155e2d5c5b28a5102f2126c7f8863b0c6e1b2c32a85010612146416a85c88bcf40748c381e70bce0ae480e8873113a23740ec84eb082a36222f3d187203a037c36782550e222aac2f38a2a8e23037c7758b531492179e2ba85e68d9f461c88483970032003c27580ed082a0ae466f45dd95a6110c22384e90d9e137421b8cbf173a2e6c4768b89172e15cc2ee8ab304da44f43888a5d02da09dc2cc8f7f130117765ce857302f21c4412a85dc8e231c445ce4cbf89ba13a40f98b33070e2cd48718b2e8d9f1b3c5b48ad30d9e110c2238437197e237a7bfc31b0dd2076416a8641052932fe7bf826d197d3dfe06f8cbf04aa3dfc56e8f878ae6452a7bfc0df1dd62fac2b985990dd61bd431b865d1f0e0b541834eeb81be3fac8944cbfa2120e5c19d832d098606cc657c0df1fd645c2388d10921a20f1c8818ea68d9f2b4c2218447086a10dc367826d22120e5c8688019001e0cec19684dd01da130c77c84eb0366088c1ee80b306360b54161856f0ae21c4447088e3222a2372388c0df195e0a3c31f86f50b323dfa367c1f3070e32fc12a84dd233e07cc3888aaf16da2d5c5b2817921fe3bac36747118e222d4c5558b670ae644a2388c0df03e615d48d0851b21fe1b243658e2f0e223fc42da82d5207e28ac8948a48a3432d648948ab0997f07cc1c39109072e434400c800f06760cb41e384dd01da130c77c84eb04460f740598cbf233f467c4704cbf81be32bc65f8f7f96da146c5b24cbf81be468428d8b531efe2aaa657ccaf197e049c61f51a181be2d647bf8ab0a33f238c87188dca25305e42ee5109876644227aac1bf1f592b4e5698f55166207cc1c390cc95a73d540f98447070e2b4c86684ef11be037c4b98aed037e0d0c86d4ad39eaa2b4c8ce826d03e6111c1c390cd16d6237c5b480df0ae644a42f38a4ea2530b8481f831b021e05b409889730c1e06fc8944f5595a6111c7aa8b91122e037c8d08a871fe218f43458fab176d3d565968ad3233a09b422383871eaa10dc89e84e311b62d845258b5b01be15fc8cf4f5595a6467413684471ea946861708437207d3d565af88db16c215cc06f8f550bce292a7aac2e1207e0c6c087816d1eaa04c28cfc1f30a3643fc36486cf0d9638bc30987110b6a0b5418d816d02623fc4087913d1495467617385c7086e46662b38e1095a707cc223838715a6) (ReplayFast.packedGroup 6 0xe1c26e8b4507c62d4c366851b0bba44e27a3c07d070e44741cd833b065a137426181b31d4e1bac3638b492286146c87f85dd8db609d47db4529833a14a45b645af87c63e72294cb590a520e1c26e8b671ce61bac34c8dd1168514a603e8b4e833b169403e8387033a14a486085dd235e144c24b8b4d07c619bc88f84271e8a043c89e90250df62a042d782770bb119be28985a51bc117761c385730cde46a41f18f470e22125c2d285dd137609dc83551a98e22276a337c5a50cde0f8c88e8a110a2a1bec7208427226311745d6466f8ae616943378a069e8f0f8c24b85730b4a447c22b869b0d3a1a7c36b86cb0e2609d47a38fb71ce143065b685a51d320e6c7b980910036081c7d990c10e22279a860cea515153d2e3888a0e8a53067403e83871d320e6c048801b040e14a47a583e31ee6169437d8e41084e3d1408790c1092e40942d791a91bbd430686591ae9e973dcc6e9d0cb169914a674c80910736006c103808f1ee6169402f8387169e1bec7208f45021e3c7c71a419d80fa14a40ce46d185aa09d41654529870e14a45ab8cbf0b4a44c45a645298a52189677590ca8a5315cc7a58b470473144c865419d80fa0e1c74c839f16da06745b041f581ba13e20cec2090a26169486686df204a38bc37682391ce614a4368862503ea06746e945e780fa179c86090ed835e0e6a860c5e7218243b28cac01b040d380e7018e988bcf048c03e8e990736024404783b3077e006419d832d1ec6460c2f3918d8986087c88445e780fa048c1cd80191d32024404783b3077e3d8c8c190c102420cec19c8b6b231a442412a8b690bce446e5278aad1696446c59f518d870e01f486081231d320ecc1df8f6307360064048808f230607cc2ca9195231946ae0f991aaa367043c16751b1a2ee06fc49b84e3126546be2d28be1143a2f4428a9130a183037c2d2812300fa3a641cd8091011e006c00c8121235e06bc1038f730dbe38bc376868705a209d414683f70aa20f8c2cb90c1038206e44ca51af80fa0e6c196833b00323a641df83b3011e024409183871ec6460c0f990cd235e442410f84c31f32138c8d68b470d9a2d6a8d7c38702463a641d983bf1ec60e6c00c808f0122460c0f9832d0676442410f84c30b2a4334091918aa35b43345b051ab821e46a613a82d0a30704848c151a7835e380c1ce5183a3060b3a8d2d0211fe1468e7f483fca343074c614519f84fa3ecc170858b056a38841554eb5801a3ad28cec4590b65465e0dc8980a3270d6c2cd86f10d8613228a5c4950aea37728a3c2770b061762880c49b0a36440288ac2d51cd1443e32e8ec2a0c70f848a38ff09ea7195c2ff810c972f2e5c3804b99a0c60faa2eecfb303e617725cbc68b208913ee7f4904481db38ac7a9408b8b0e170a03ec07d011646745cc80ed230e407427d89f1172e297485f8b91038212547fc90eea19309dc887863b051113ee7b99187070e432427d8b2ca21f125c35c84b689f7125c4eb8a4309f62cca864cf73203a2cb424b89d7165e290c0e085831bb92e660d790c881db01f4045844701da237c8c38447173113ee0e082770b0e13ec1444b999ee6169436f8e2f221e2222076c08b233a461c03e8b9901be2d7485f8123149e278c7f881c11c0618fc1cb85ab0036006400781d101da2ff25ccc07d0116461c1c380d7173113ee27d863a97333dcc2d280df0b5618fc5cc90250a32170c2c38ff114a12e6606f8ff1149513ee36585c30a3213ea045c08b1662022c03e83870b4a445426e84e9166a275c28a86af0dca1bac3658add1d4e2e6288ac08b00fa44528a0c3c70a32152a89fc03500ed445688a8feb070e3dcc2d286e50d962b7489f87111726138c5c7513f93e6138c4f751159efe3fae4fa8b950e2307048bb408b888e1c4446f807d0116111c3888feb09ba13a447085a5086e0b3c16a91150a2a1abc37590cb1ce6247288ac897222a2242896c8e315ba23727f5c4470e223fac2d28ab30dca1b2c1c388e111c62b7427188dc9fd7111c7f5510f91b62274881c1c121df09dc1444feb8b4a2acc86347119fd643bc2748710a1df01f47f590eca05f0ce481750ed81be278c85f8b5d16d60704872c5a320e341c42d54feb80fa3fac27484dd070e035c8724a2194522b7451050e58b4a27945b68b650a2a437e37286cb15b93fae03e80d72182037c7f550c99c060e5a7f5c5a51ee61b9436585ab0c7e0e1c7f58add1f0e2d7c2718b5a9fd716947b985ab0c7e3faa860c5a51ee61b94365838713ce279456e84e313c13fae5b08f8783820a3a7bfc5a521923dce2898fea835f006c00781ae9c0702440428f8695bb126c28d84fa8117380c03e8add01162cc40f98387219a2cb2701c07d15ba022c0f983871ee6380c2238f7f217e248444989170b46070421b913d11523e867d085aa9eff111c7bf4e039ee601f456e808b218242fc06f8b5d086e44f44f18b6b149e07042d182771c0543060f983870b4a037c8668feb21dd42fe5ae851713c53fae28a89de9ee73dcc03e8feb15ba022c0f98387088e42fc8ca8916a17f0e1c85ec1f31eff433446d4f7380fa3fac7bf8aaf00fa3dfc7f58add01163dcc5b44feba17a3fac1cb801b040e0904126854b09de110c1ee4feb81223e1e13991089ee7048c0f983871f0e110c7b94f99a19a2d7a7c3c47703e6)) (q (ReplayFast.packedGroup 6 0x6c0488207067600640478e09024244f416885670a520ecc1df8f631ee616941c388b30e22288c8bb8add037e24ca459c6df0dda3a9c2cc857517e11896868807d0c4a3a647d884491e620efc2e482d50ae211341c38ed7116a22cc85688b09f634344312807d089a22bc1cd80191d32023c04885a5070e460c0f98fb11f26153c7594fb1870e2acc47184dd11ba3ec4739511f8ae6447a891c1c1125d447e2bb8baa8c4b43441c381230c4a144c24b8e990736024404780190242447c798856722b60b4288fd18303e63e4a86fc10f1c2b0b5416746258246434403e8e990736023c1df801906760cb4090911f0892189479885c92212159c2b882d504aa38542618abf15511896091808f012200648c181f3065a0cec1c3918d2212095486f85730c4a44a455450dfa1be448a88fc39b0032048c74c808f0242006c0488207223b4434798856705a144361cd801b1d3202441038019011e460a87ed0a3230543b62b582caa1bf2f8c0bc9166a16f09dc06c90b70269288e2d286df0dda1c447398a22a1a3111403e4fb18a361bac37486c71bae43fc7e7915303e60b547d8889ca18315cc7f5c57516cd26760dc899c9f17115c34d870f1f0a3b6e738819d821e3e2a03ec19d00fa2cc21ccc2d71bc501f61cc819d00fa13a476d8e99077e138c1d98f6309d242f488c83870b4a3fac86f8b8f0e2227ba76dc07d1d320e641cd8339067600640ce90bd1e22138c88c808f01220e1c88482551db6112c8c181f321813b6e85e85a51db62a8436f8de31c5e0b5c8778b95037e2612860d0cd1f26126c5c750bd8a262cb2788c27d0b1615ba1ccc07d0732427478850b59c5e43ba337c66f040d2dde28a8b76a13b3a641cd83b3077e3d8c0d7506b8a2641aa788c399033a01f474c839b01220ecc1df801b1ec6081c5998fb3148615e41d983bf1ec63dcc8684edb94c2296c52a8a5716ef115c36843998732067455043998732461c0ce807d16ee3a641cd83bf1e620cec19685c90ae2130c16a81b3221209547888ed714bd2dde1cc819d00fa461c74c83bf1e6217242b882d516ee3b5e8848e6b84aa2afa5bbc5a5170232fc5c98a5f16ee125c8bf4abf9cd616621ccc07d157e06741c3839b06760cb40d784c3073206cc5998b351d4e1bac31b86990512157c594901116553a0e28c82550a952b762b98513213a2b72169c27d05a5390e16b8f10957f067455f8b2c95b30f945bb4abfa2ee06fc4b346d195ba3a0c366419d80fa0e1c0ce901d1c861b4455f91a71d320e6c04783bf1e624464884801906760cb42e485670ae2095426182d5043e38547db810f1db62b6255fc19d00fa3b5c55f4bbd8aea15dc5de4caf8a2e1aba55fc19d230e390c368807d1d323cc42b883bf0b920b5474c83872212095455f844b231e42d456d8957117606fc65750b5860e195c3768599151e26bc0df8f10957f095476d8adb159a2afc2cc4edb860e195432b86990dda16645f48bbf1ba22f5a368c19d00fa1b4485a8edb1d320e6c225808f1e62442400c833b065a159c0908e15098542d603e8ed69f6f112c7cec12105a13dfe1f18f4787c22ea276dc19d00fa3a641cd8f310ace1b4400c808f070e112c09082d103e643348c546d18da201f474c839b22120cec19684eb1bda130a76bd1191d31390e03e82e71db61722493c1c1037e249a513c2e70b9242d41df8539232a0e72368c07d033a3a641df85c905ce0e6c00d800f070e442451386d09c0b05041154a279e62159c042809104e6113c0e78a271333456c11546d1a30e3cc4173856722320214048901d04e609542d2844f039e289c3688998944f050411082d093330b544cc816d04560b1c0a280d51bc62b2c55e8e431585266676b910d15951b4665f8b4716b6292c1f1827722711b2670290168a53077c26d419d80fa067474c839b010a003c2778046833b01f42948f7f0339179e06e83f6833b01f42f3819d0a521b2436889990896247a4ccc5731d5620ba368c6c9179e2f5c2b9885301ba166c375863713320a3a364cbd922b22fe2337c4a321f9176e5ec8a2717f2169c28b81c10bb514a603e819d070e2d2c5aa8b6b223a2da20cec19d0bce01f41c3866f21da1b242258e9907363dcc048801b09c6081c84a8529092e12dc35986c5225914a648d89010a522452364c3871d320e6c7b980910036138c10386c90e22279c4ed852913c11b267ce8b608a530f8c2d2849b0a3615ec56e85290d921c3436b86d10b6919be0ce85e700fa0e1c74c839b0122023c1d983bf003213a47b1866f089642f48c1466f870e3a64048808f07660efc7b184e31e8e3e747db866f223e1b3c5a94fb78d9e2d227cecb4716a22d6c22b857b0a521c343664f479f6e2d3a0cec07d033a3d1c7bfd0ed07330e642258e990736024404783bf2212006419d832d1ec6460c10f84c29e8f06742f38f9d1e8e3dfc22588e09f3b01f47ce8f46a0d7125c0df84b69f3b0e1c74c8091011e0ecc1df8f6320d62d3465f85a50e023e747cc506b8ae6432c2898b471d5620aa7a3cb6d1e8e40962d290c69f6f3d1c2d291ad0e023e760f9869f1e8a043c78f82ce9e8f144c5b045dd8a2a1c02294c49b07c6169434c86c70dc23d148d590fe833b067429485dd16ae01f41c384dd169a447c22b869f0e262d94366c51b0af616ca2eecf4700fa) (ReplayFast.packedGroup 6 0xb9c8bf51af8b4616945fc5197877a0e5a8c7c0dd1fd926be512827d059a0b5472a8553051206e44d7518d83424632009c4eb0025456622885c6a0ff05ec18640138026456483f9195169a0f8c88e8b6914a209dc80484dd16c941fe83f8b871696291c8a2c5a51d4941fe2d3918f20fe15e48a2518f8b4e1abc75286eb1ce613745265159889a2ccc1008b7f0d5e1bac7528e7309ba296a8a2c3e304ee166c37586370d0a1b8414490870926451283fca4f0a2a26d2100cb310a2a275a009c013089a2ccc8ca911d0402380c08787010d3e461c2288b4d07c610a2100c44d1666447413e8b5722b241fc459800d003608041a9866ea0ff4654380869f20fd456688e91950e021a7c13e82d120ff043c5a682a716d941f6006801b06a5004e0098fdd9c06045c17b918720623ee629b846c8027004c19f8fb903323f748658ea7170e41f43754fb9889a09f40cc8fb91fbb44e48634fb98ae6432c7538b2916561ba437684571f16375c2d984f51661382624e8fb883331694704401384fa004c0cc800d1166043c7ee4f699ed218fc8c782889fbb3f7489c902516d53f768658ea70dd61a6415082a7170f2d2c28a89da854f0f8c7ee42a196aa14544ee4199889a0034459810f166a15cc75390cb0dd61ba43768b290c6e1a646eb8b2b08ae3e2c21485b30abe13d4144919713e103e622b89c481c31564144401384fa004c8d7827d00262e1c26e844d20fe130c00d81b3073647040cc801b052211ac20a836322b215c415382a10b2e1bac34291431a0e36ec6e08db71b66157c13d803d02aa015c192840907ee03e407085d2970f2e1c8d7c4a3094246ba5c3c4dd089a130c8e082d5170e470c59491132271470e8638b7f8b4e16945bf51c19d92072414182caa37f09dc2bc8294970f46fc5c68b870a362e228dfc6db17193de60438f78a37b016c8d95159802e0fc48ac51bba35a0b2a8dcc4591c6d004e02d801311652a362b985790aea2a328c5c58705ce456c72383c508da021c8c551b79d3246d61de83bf011546ce16682cf00ba46b28d8c05b00ba0b3a8d7d1ad003a046445951679c0604647019167022e03f28d6c283050a00728d5cd33060a3562516c59b0af215dc516517f859e0b3402e856722fd46668cc915aa3530b9c18c51a78b4e1bec7208ec7154546562d385a517ad3da637a8f68a31f15642a98eb2a31b0904103518b82ca3de28bfc2e71c6a0b3c12685c4a2d315dc2bc8a64a2cf09f417b858f12660aca282c2cb0a0a15ba8adc2e70b8d456614184a30add44e65b5851513cd44b62d29004a2573e44214511d96d214544f2511b83e646ca88cc1870635443613a8288a1a341442da50cd83720a22811c45d20cd3de6046816b1c69385616a8be489ff169437d8e410dca1b2c22b8f852022043c2ad855109fe178c0f98e149e2711642694ed7836618b25f2c58b04fa2f92704c5a30b4e2f62701c27d05ee0b326e7c27d05ee0b2a6e4c1b921dd16be2d385ae9b8f19541864bf182f21b3c09b4be5859a0b2c08b81191c42408a5dec4591ce92ebe108828e944f18dc3484a15a1de2a3a45ac6930d3515867bc81d18a9a15647ff407d80fa1124868839b06760ce474c83bf076615840e88f63116a2da488c8f112212095488d8b6a916b434474c83bf076607447b1856116aa22d479885c90ae20b5476b8aac916b15848688b4b0ac22dac8688e99077e0ecc2b083871ec62ab422b8ea70e121bb416b8f8b04fa293a0e8d0d10736003c00d8e090ac20e1c0d781d1217e22d47018a27142a2d2c2d38f13167d28565e38be9142a2f7c5f584e309de07045d78be5163211741ad8d6e916b1584868839b035e42fc00d8e990122081c19d8019077e023c704807d00be0e1c5f88a271f662d5422681211c6a22d416a8b4b0b4e1bec7208dd117822ef422b85e297e343441cd801b1d3202441038019011e01f4226812122392c862d38eb2933305d409846cf8c1e184c71785ab0ab20a2a312cd190e19158603e84490c4a01f48688e091d320e6c042801b001e0ce419d832d09d2138c788844d1d1a073c1d983bf09de13a488c83870ac22c841c389990e2216541c386cf23612c86388899913cd15862b08b21215a2d6c28d8dc71b92373c1b58ae8975b0f942134b21962a2eb45ee912b178915862d28bd317762fc45908a8b17c6114c1f2849b04ee1582856c45722d1409e0e089e69f330b5c2db4b77838206fc4984a2181b205cc813462580fa11248688e9914423cc42b3901d0c4a01f42268b769f2728348818a7896ef0e6c74c832d067600641df83b3011e0e1c0908f9305a2152c0f9821f098632fc5bb4f93803622ca510c07d089a28825bbd0cd1f26126c5f74a2389d61072510d0d11d320efc1d98a211ec60e6c00c808f012218941c3918303e63e648688e99077e0ecc5108f63011e0e6c00c809123060cb419d8a22944301f422690d10c4a0e6c00c8e99011e04840d78cbf00360244103833b077e38241c3910d1f6622d45bb85a50dca1b2c3888a2096ef2f445fb8be1143a2ddc5f7509d84e6152a7d8c0a70a9524de0e081bf126d2b7622e84571761288e261821f0a9524ce71082ca916b22cc2b384db0a52388412782ce91670b44166824b040d1896868807d0c4a3a641d983bf1ec6289c226909d1d320ecc1df8f630736)))) (q (q (q (ReplayFast.packedGroup 6 0x14545c182f70b1e380c6e7810f03e64014759854f0aa213f45d14b838a2a2b56752900514cd1776258835500262f8450e8b9317e6169428a85dd22fe043c08d8bd11bc23b1c5dc45dd80260d5450e8bf30a2a16945f087010d3e111c5e885dd1c0647b45dc45dd943a2fcc2238bd107c617742d28515151209dc804864717dd177656a85150b4a0b546f182591351172e75e83ca89fb177437d869f0d8a10a42e584fc96f302841e64b758a2e2b460e08f689577197c2f24a838d7241ca53bd16523ed172e22885190b95285605082371cf926fe28990048b5f380c08d8fdc8963004c8f484b1088e3da40e091f31d4a40147ee89b8896329dc4df8355232a1b7c7178fdd1f262a0c2d7849709622852541d1950dbe38bc7c983e314a243bc5c181c1140126fe1aa8b6906aa29dc08d8e030b4a125c36f8e2f150607045008e15137d2a0e1aa811b1c0643bc5284a7786aa2ccc5418abb1fba29da55dc11b1c06290c13b85790b361bd44eb81c11f3d2a0e28b851313e129de7b481c113e245144db4a278d1e1ba245ac58501e622d24ddc539126738ac88c8092916b22d4214469186862b9a1aac35500261a445a848258516289c206469186aa1a445aa47ff84fa24cc8594691888e125c2d283550d22467c8c587ff168a2ce424b85a50afa0f944ee8a49038209dc82a47ff97961ffc50c4691888e144c1aa8691104a2f9416a89bb16b22a0c4ee8b39038215f41f2845d1caa1c3438787150c6e1a4c32e8a7710512a0e2238355168920961aa89dd06aa111c4124a7786120a3c082840c93772b44560916f15751ffe5418a7717651a463488447022e295c16a91c706aa1ffc412c4970b4a29240e0827721de18d45a2882516711ffe24b85a5140a271c4dd89f904ee0f942c28b830bb21b8432b86350c860c241458297020a1ffa53bc1c104ee0f942c28f0b21dd295e86a8fe908d927ae5c186de8d231134348482587ca16142ec4691a38e161c22384970a2616941aa91e504ea1b7c71786910512070450289bb13f20f8c5c1469193d6440c52b461584ee45721aac825233e0d540098615088e066453b90ad16ea2f3c5db8a8707ca42fc35786911c4a21925bac013104a467c30a844706aa29dc8fe8199089a3dcc8568b7509fe1abc38685b309ee109459d4b759746281c5be8515172e214253bc19917762f4c5fa8a1f15160f9422985150d5e1a4471288668c2b004c4128615088e113453b4a7b837e448a53bca7b217e29ec2d1919f0dbe38bc3438a7716ea467c2d186af0e1a115c6ef82d50df6390476390df021e017471a8241063605b47df4a7794ee440c5054a7b8b46467c28984970dbe2de427f842513b229ec5224b798a26168c36f8e2f23a5185641283550026111c226861494f7070485a46158332467c181812323d21bec36f8e410d0e3c1c36f86870df6390424b8a7b16f247448c7911b0c2a2d0a88dc45316853c1e5ec8bc1173a3b1c22990450c2b1b7c34386af0d523eac7df847b1e0e051c04f861496f32de45308f4b87ca2e0e13b85850dad29ee5d58a7b1706385613b858522c103be0778e549bbf16dc36c8a6a904b111c009882506aa2aa45b090ad23d22cec2be85e305aa0b5c5f28a4a904b004c1aa84471e9647a46ef911b08ae06648f486af0e1a16ac31f91db1049109637d8e410d5e1c342be85b71d8e480c2124825904a38548f3511b8332446a6efc1991bbe2ac2886d10d0599377e22b8aad1546125c2be83e50bc6469c6ef920385aa4806087827505993d2e1aa8447154a3d2c59b89db08b207048fd8a4717ca0b544b585b704b241427a5cf4b17b1446e5a1883308a6476a86fcec721be16da70ace150b6d3ed622b86af22361c347da514981ba394636f8e510d0e452288dc4570d5e1bec3868e410d8a16e415384fd05aa446a8ffc0dd20e13ebe7d7847ca3fb15f42bf8a668cf3115c33c51fb9de6394e72990eea3f3115c22c8842a3ef125c27e50c9837e4322364c5a50d9147d61a19086a3e7169c2d28a0aa3e3169c2d28bce9fc71b9424b8fe2a3df18dc2fe51c983b2132a7f4ce47078a435245ac8b508192d761de846c86ab472400983551fd22d728f5c1b9134d3fa61aa8013238e16948f48fe893c709dc0e08ff905110d561aa801323d2471c8f589e3166211145a549e38b4e1b7c71789e2a3db043c76349e393c6440c52751eb802647a48e391eb0b4a1b7c71791e70d5e19540bd8fbf1edb11447b690d4a3d7471c2d291e90dbe38bc4e1910314550d5627791c706a93fa652589df23d61b7a1aac013088e0d545a3882b1fd2292a1aad1e923da47bc5878853141603740e08354a3df16944138a4701ba43a28f6d1e90b4e1c0436f868b1c5e463c8f351eb92de38bc6e451e99ee642fa8f3c82b0ff2440c40351e591660b4400b801b07e206b27f4c2771fd117762d285dc9e9b15dc7a651e381a203fa825c5192095478645a8dd0a21f05ec88785aaa3bf0ef474c51dd9c8210a28edc17b1f7d47662d385a51695475e1f284531c493fa606e8fe91fd947560dc8986a3a7276c52390ef037225aa5bacb75231e21228e8cec71685473e71091cd853a0b2a8e5c01700360fc28e4d17f0236462a27dc0dd09f5471e17b8be4802713a400951c588ba2ce28e1c08508e5004e2238012a3831abc38685b2a2ff) (ReplayFast.packedGroup 6 0x1bf26efc52d0a1936a628a8aac9b2f016c02e82d09b2b09042a54d559b2a401c6a94c8b88e2425c5f2c16b05992aee55d8d971916083c6ac4b7b82da051255dcabb041608446404abb98e208346aa4331805e0122190c07f011209ca120c0911fd503e607c8321027637d422584470482004c0b6907309ba2db437b854b0a322abc19882d5207e3dca198c33116f503e62258013093e0c8409d844b088e37d47ca82031c7a41cc7c98f8d0a32167437a865d02da03e450d81b306120b5416682752285286e2618a078062012207cc59d0dd618dc5588ddf0db603e416a910c8643112c00984471fbe0c8245fc2d50db50c86120844b0026111c8398f93093e130c226833f1f1a150c7ca846b0a323b242798df5205a048c50382c7028a00ec45f8321082a2aec6b18c8f04223682503c41514362ac44bb89e70372281a50dca1b155e2d5c5f28da894373a9c26986db0dd62dc4342908707ea286c1f091ab23aa27da744c08d1d113b266fa82c0848337d4223844b002642d47ca824104e60214764800f072a15147c650b5893e130c2a28f8d0a1a0cb412083951fd702141394df5889611346fa4fbf8046430a6facfbf1bea3faa839c53122123e3282ac5450a193d0600b8f409fd73fac136905d0636402617082bc9fd7004c2238fbf1fbf3e547eec02f1d913efe7df818700953f1e1cd84a1065a130a7dfd02d1ef23efc18c831f088e004c24f8f950986081416385451f8e05140d7803b117d3f16006801b117d3efe8168f790026127c26182bd05c23cdc18d4fb58a4e19443274f9f817203da7cac49f0a1a14442988f93835e0e527bcc26d04593cce89e82bc97930af482e4ba986720e52157c2af1e660aaa56ecadd175211645e44f73955e0b5c52846398c720a2219ec56d0ad60cf27a3c24f03c13bf612985409b8b15fc7ca49c7814e38d207ccefd037203e44e34da99a9a37141828da89e1736bc6e085b11b853c1e11c8f4717011bfe87786ff1f293bf64a9845712a1189631285b49db706e40f54e5381a215ba71ac54b141f020c04285409407286450784531405388e1db83dc9b7709440f04b71a24a2dc25f3c3e508ba399a55dcc8f1b4236ec6de809907422aea5bdc5b91f9e2f5422b8be696e32dc422e8b7a9c2b47e4427845d1089215e42b884d88a621326f0c45908ae261a6efc4d3155d032e322870e81930324065856e916b15cc45a4bf981ba417a5fbc28105552aee1c58abb00d12fd6729915297df164c2b74be588ae2d325ebc9a303b22f9a5e8c57716852f2e2cc8ea71fd52ee624f81ff0a1a13ac2a2902d04512ece16b86da85cb0b8c1724bab80da09ac1144b9786861b225c8c3e30df52e1e22580129707020c0408300867b0cf48d64ad987aa0f6c7e24a0d88ba283256ac0f31a0d2b461228300951f0bdc32345efa28615742f74a878b4616945ce4a8385ae0c1a50dc3e307c22ae2506c3e51c45281e12c8d5893f7045c7bc46fba3ba1bea45ac57d0afe29b230ec3e5116916ce2be845d07ca18742d949bf86862bba27ec59f1a0112c617c85390b89109623185c886ab0d0c572423987c62b62009c23909fa004c11c8425176e004c1aa8239084a2fcc2bb84b1088a47c485f8eb28963004c1aa8239084a2fcc2588bf50ae62e445db83e108b227ec13e8447137e2f3a4fdc01306aa08e42128bf314362a1c8f58b98884b109411c801313f63dcc50649fb9506109411c8013151e11145688515143e27ec503867909ef15cc27b4ad1884a169411c8013200a2cea547ca83084a169411c8013088e2a3c28a89ed143e27ec50383e10ae619e44df4a8f9d66432c8ab4a0d84fa2832541c5af00263dcc2128013047228362d28ad493f318fc37a83ea92630b547ef423984722d5450689310ae6144c24b8efd047225b2498ca0d0472144c24b8a8313f215dc77e8930950708e45ac81c1141a125c289823922ce45a46ee4a0d84720d545ab49ff88ba27e24d7c45d0e2113de1f289be847308e427b84250026169c5ba89ff217e401211cc425047226ba30cc6810c3126fe388859a935f13dc21285130b4e28344d789bf1c06043c7a6892d144b06fc7b44a0d8a262b424dfd005140526be2d390051d4a26e23ffc3e30e231bac37486991bae3b6c21446d7821e3d322f7ca83096d176e28b90ca89ef109427b85730b46111c2ed8a0b0a263aca2edc5171d6513fe22c870889ef13dc2228b8709fe10948b38199200a2eaa27fc4ff0b4610942238b75141626fc4fb44ff89ee10942228b8709fe2dd48f98eb28a9f0bdc2c787fe884b113421244ff8aee15e453144f7884a12c41aa84470332176c28990c6884b12c41aa8013235e153c5fb8be1143a2e4c5f98515084a09d413e8a890afe111c5e883e309fe17bc7da44258a9e0d5400984b1235e2fdc5f08b9317e6287428a86af0e1a1b5c5e884ff1f6a13dc2128bb88daf046c16682d50b6e2ee22a7c3550a9e2d5a2eec2770afe1b5a2a7c3550aa212c48d784470a9e28a45128a0d092e13fc2128a008a9f0d542a884b1235e153c37d8e410b5618fc357870d088e1c445fc8bd72206115c1538a8f021e26ba2a8c5170a2628922a7c355166513f60098b5089631774258801309fa286c2d289fb23d2401227ec5dd002612c422391f109fa153c2d78a868a9f47a475244fda3e2)) (q (ReplayFast.packedGroup 6 0xa761c18c39241e0e9c50a8c21007a468461681a7213230940a484791e01098e1d1836b1e1108be1c29099184a08bc61b83a3211e012c024835d185a020c042800d001e19b411b81e10d4a13141cb41dd986a0a7461491fd098e309c0ee861b0c5e098c1818ebf185d0a761c2829d0c5e19ac1aec3a300963a040248083186600341b5832303c213141ae429da132309413186e3060630c4617829d1da90dc624f84c286570cac1b84a15942a002c7068c3a9e2b170423a4edf898a0d9a6fec5c30ac6142a6f4c14d1bd1308e61484d51fa9285690680fc921b131c1ae44d180ae13420d6d20f007e426461283851d0230cc0d6836b187a1d346f441ada13230941178c37077a017c90681ad185a02b476f85451852131c61f41ad898a06b474e8c2703d230a402580490106482a0d6d099184a308c90881a704aa131484c8c25045e30dc1d1920f008206cc4868f15185606b461f84c71faa30a20d6c083077a141c5078feb0b7606b41168206921b0ef402f83a3241e01049068093142a30a42638c3f1bfa09346188c2b060a243250ad20d22ce09446158c3f00aa082c50a4f1580aa082c73e4e27815e012a26ccf15001e37cc0078e27185a0ccc61b805718720e8461d9099184a027461184d924233a74613520f813e4264612520d8102012c1c28c3aa41700340f04e53819e394a6f4c3a51bd148260568092a40f052c11a8670845f481c8d0822f185946868478c3a845f0e8404f804100ae069c1178c3d029a37a2117c22f184705240a38c21207a308a117c1a70082015c1d0809f0be219cc3388c3b0742015c1c28e9d184e136461a822f08ee3a040258c330102021419b838889b33c6426284d9234108be1d0867b1d0230cc1b583ca834f08bc1188233046e30ac61481a7187d481e1b58c3300620da40245099a13230ea75aceb5008d48161de8feaa40707a461391fd9d3a30ea1cbc52509e60e5a268cdff186d133e26884ce86e30dc41e14ef581263ddc77a8f309a7711e469d4ca58a2e279a625cc4b19492ad61f58a8a91172ad406f88bc8ff71fa442047d18fa2036406e888a8fa31fec06f87d081eb02e407a49538fe2037c3e743cd9d7a0f3243dc2d102c60b2a437c7e301ba23aa3f6c7ed0fe71fcc0bd817510dd1fce4a9817310f51fb63f987ed02f21f3a8fcc92712a947de056804c995302b40254c5598aa32a28f9c05900ba08aa62ecc5d1de547b6107820d198547ae0b980d919613c761f2842898bf017402d8f1c98b7317c62d42d380ba016c17b82d2a3cf06fc890d1211d4d432628990c8a1e3017402f8f16a0c30d3c8784b7783fe424411580a7814e3a32508c6b520c2157425c499d96ee267450851e58aba0a228eec11b227947567b180129d633ac47394e1583fe3eca333caf501be2322330c6670cc11b2628986c89717244406f8b8a91df037447748579c2a215c43051c98b220aca76dc58323913abe7578edaa19b057c0ac9198a00f0b9c7f490d5200e391a833c2c908761412803d0072351413e036822c9fd70ce421c839c9f2b0b9c18b4e77878a3faa6efc3c5077a3cea5f2c16517c9060623c8180816b022c05a8e469a2f115c8334d158886112c090402b80563e5265ac4a51bbd312e65a8d15189532de2968f3a996b04ac62543b5876a0d9262ed04f201d31366268129024a3172626cc4d0256345a62dcc5b186932b60078046995330ec65681271975329e65381271969316e65b81271951312e62d8125189534560948d148f9306fc0dc89bc8ec31f240e08760854707940f082a31ced39be2bb85971cde4332776c3bd2065069e0d38eeca3a71084090416982d2040273fc05500a63122486c0550462082c73f46658cca17b21c0c0af070122e648687e302f622e2124c8a510f6076448641df834e09240ef51d1815606528e3c10101fe0204005804686cf0eec1998366a37b46f40bd81790fb546f640881751161174e01e803f053103de14c80f7007a174a8d9c25103c9413606e904ca357114c23e40f7852a0a640a980f69fb73f6c72a51a7877a0e52884d1090a62142a8cfc5191ec5405e24b86b90d96405c25b46ff8afe1bfa8c5c20303f2004a319c15900b602cc319413d827a04828b7ce7703c545a60578ef182d63bc28b3c05d0492024a8b2c49f0a194586297850ca2bb3f9c7d5515985aa45628abc4a51ed538ee2be8e3b0b6d4496050830ca247046c166511b870e142a886c507072d441e2a2831aa207037c7f850b584ee42d286fcea91ce5430e8a980cb1c3541d60b98cf0a02f3eec0d981f3044917562978f8c83b73dac0ff90ec8337066c2ea81da84c708dc131426b820a09aa7ddc51323ed3e7e28990169b8f026483a4baf814a3eea07ac03d01e909ae0a48f9e842f09ac10ac5a9042a085c6e3426b8d5e1b7c32a8e2f175e0c32132c26b04ca024a01dc03b1c2e039a85fc5870b86094c86a435380760d4a85ac0d91ffd3dde29b8f76a0e7118c7985007862e3fae1238fca9fbf0bc417780929f8b062c18d4f1f82f211f25f5cfb305c2087c18d4bd980da441a5e0cdc1081236da044cbc117d6114c5ec408780b6017404380891e3e46f27cac0a300e93e4e1f183fa81f303e47c981c700913e4e07c8f73a05a08b4764c26f009538f60ae81448947128c7e24df5803a04648d946fd88b2) (ReplayFast.packedGroup 6 0xbec0498e6b07b5040e25391a681db16942d382e7020603b42308b0f1ebe040c07684610b4e1694587846308ca0b9c8d8856723da080c049818b1c5903b62d380ed0b4a2c3c0818a3d0ace158c2dd8e1116331a942854a3d8b4e03b42d28f65161d03b608182e72362119c23480ed1c5614bc18d86f78dee152a076c10308d2119c22882e7236216942a68b19147a2c940768e6c947b0b9c8d89007056a169440f8b05147a0404079859f180142ce57080df1181040e17390b30886461c8cc810305ce172486a85a50a5e2c1451e841d103e03cc60050b38b4a169c77f8b0e96f70b541638b7b0611406e29d901a9ca7394c07e45df8a9a155c2ef4d65898e370a6b0cd2d1aca11e46b0482581e609dc4124d9f85aa3952060c0c11b3d3af621083949b3f10840894d5984ee13ea65cc5890b4131ae1eb854a81a70f9c0694c63859215ba628cfd521652ea66ab859f1ab1244e17b8f5e8253244c09481271971244e0d3812518c523d647f88f508ba244a02dc05b21d51986221844907e1026604c8c8d0142321a04cc0990136367a105c20b18d51386011836b0646098c3308348833f00bc2708047010637340cf8ec094df014402b8c50887310e41de8ba8874315dc537406787420f2c75e806687df0154028805718f90fb62b783ef07da0072270c02f0086020c6e6819f09c1351e0828d46a41f238480288d487a30e9c1e8520d805e073a689c397077e3daa678c035039d0f6e1ed854a99db33b40a3814f19e133b66898ceca41712a40fe850ca40707fc11451fd81be41c2886c3bf221942ee02e90ba8e0b014c38251ef95d62cbc1a18b5aa26344c45f14b0788ae114c58351ed85ce0b2a8f2cecd056547268f681a6a35707fc8b251a196be145c4f245518aa2287428a8bf288db377c236418d810a023c0c6519d8a5e170a72ac57b08ae395272dce5b0611464e31b8e5c84bf08d412f51678b8e1ab4895c4511e3d3976354865502f644ac72e514d9ac636840f48d88a257456423e4f4f80c23d3a88fcf1722ca3aee1df83948ff70c2475d8ea68fd31fa43fd80d911e13c263a680df106d23be098860f0c1638bc720912a8d9f037c3678f08907f20fc06c88ee907f20fc06f87e6a1cf144c5b54e3f91c6035c59a4acd9542035c457490f9c7e2b3242ed0e70c1d1f963f28acd121e05cc42e4fe78faa0a36456817b119103ee7f3828c819f033c07d440b87ca11742054a278aee0f942298597144e102a537c5790ae629ba84cc8b50b0a2a4a832cadd17b50b760ab82dc9e0715ec78143ff889a0ffa066c281019939862be919c96f30e9c5bc45dd8b4617721d4c3a920c9088e1118e609d6b02b475a408784da089200ac015010d39fe0288e7ea09b02a479f4c8b877a322a7dbc5a7218d398e2bb919284bf026412f4a0d8afa283210ec51704392c4e2218fb6810f00240434a778a2629da57fcaff162611645844c2f814a3cfa352c43d0d4922ee01c8e6285bb08fc16e48178ac615ac617424f849e07923f2c7e502ea05ec45d47e58fca205a73ace1d1ce93fde32282949fd711647e04fe98a6a42aa754cea91ba93cc62338f309fc709b473b8f7883df07640f74fc182f231727d7c0f909e13cb62c78e0304fa0bdc8a64f1b85aa46121fec0df07f93c2606f81309e07126c28d84ca98cb3d046324efd81e6041a0d8c2050361396e72d8294987b30f48ad41ed8c3e07b2777c1bf1d9519963608eda868f008c1a3866500c93b2e37285ab0d7218fc7654ed58a2e070435a86371d97479425b410b807a042a75fc7151ca939de0e58ecb039d38f6782851099e7353c6ad829319e53896223844b1a3d2e5e2898b9699c313548d94c3f8aea18b261ec319062e39dc2e24c39987225ba61dc061041a355219ac33506bd30e6777896690df21bc06f80d9107530de29790aa986b0ecc1ca43ab87563f02619cef91dfa0b2a618c0c702412f460ac812087ff2d0c5e888e307fe1114224846b169e2db45ac83e508a620cc0ba8c3114a6389434986ab235530c65ac883302ea036465e8191056a3382083c0d9020e47bc7f84c2f866a0d8a5e8c8e3185e2f442cd8449088a2d644198175169e1bac379860d0d5a39d421180d9026130be22288e308922d3c5ac8b43106605d47e94c2d88ae3eba5aecadd17d918260df8b5d051d025e0118097024e18240894c2b88d605ae0b58646985307fc115433b86760e6a613c513169530962898fe298470b9c7f440cda27a3ecc17080cd1faa0aca610c52d22ad14ce2998f1a974b15546ee49afa23e26bc2bb857914c615c45c8c2f70b892d767fb84b8935f26bc88f4a159c4247224d7c5770aea14d45d240e58032003c072474d81ba036447346a582ca2d72336c26d062d18be2c5861ba07a0ab22f9c2191e060a2226cc3e5135d134604e8e7c80eb01d40a2447384ee41343758dd4878705ac239439783fe14421aec5a717210aae2b58563055504f6063813c853b058c71e41dd813e3cb20d3c1dd187e069c61a8377045f0f0c0d6c00f0091069e0ee8c3f234230b40d383831872483c84c8c25142a30840a4803d074630ec1c28a071d3a30cc613836b045e17cc335835d04c630a40f481ac845f01543a68c2b03d2308a0eed1a1185a0a7461d8c35070630e41178c292406077214ec37709a20ddc14e84d91879))) (q (q (ReplayFast.packedGroup 6 0x395a580cfd51b9a089257ed1311789285613e82e10026285257cc0812385285689e8fb302c228521f3c3e70add2bde89b8ee695eb0f4c1ec809295e70bcc17a80928c3709f430d82cc953f08946788228875b0eb45744a9b8ae6115c70f4a99a02a0f148554a97856640f481f44f788ba13da51ec27d1c060bdc81e82b294770bdc8374a3985aa13fa062c0c518a90bae175809281f70f8406f80fb07ed27ee0bc89bf88b23aa24d3c5a5134d26ee8a98e831505258e13b8ed6917f146445f416982d2341a486c513202d233e1c9850a919b2bfc22b845d1601232e15d8af0903b03cc71d44db88ae31721aac4db1e750aee1aa82bb103a11142c38c23089223261738f5f22b619ac6fd81651da645fa40ec2bb0b0e0d54258881d05ee461c3238f5f0892231c13e82f70b0e295c1f38f111c5203f415982a30559231e13e8165059920960b082b2903b0d54222881d0102012a40ec2bb0b0e12c41aa84e303ca2094224844d0202295c16a88c1152a06440548ad3162e258c5808a39103a07640799074915b0b9c2c79015115a42aa3c3c52f0f0d0aee15d8aee915b419c7d942bb85760b9c4568647104a02a475280a91d6228ea456c2ed0f0920961aa844915d211fc35283ac88db4074615846c8577206c4568123118e06444648b1f153e05cc58d8a9f015210746a282bb0b1e0bdc4128f5f0a262c92464c8ad118e0d544648a9d02ea232a464c8ad118e23241aa48cb953a2a64294844515352326222817315ce2b8c2948ae4918f11241aa46978d2e10b2456c8c7121a233c46588ad03223f9c46488cd0b1e0aec4b0c41d1a89233605488250a2623347b0902a92bf0b54815490d889a0d52463c44b11811b160ba8efc8d671acc3628fba918b020c6f74187830e060c6fd90bb02360b3a438c4650b8d20963578e5c903f161441247d585ce46c44dd81831da627ea348c2710d2110961388269030a3ddc21280928f13110c2c7913d202a033423281208f0b191c27846f9888e0b9c8d8831b2232060c7bb866b200617242b183b722124752348ce2b1eee1092335c2e70d22456a282c5c50ace47b225ac43b02420a14282435595c219ac1aa8ae9015212d405486a5075a3bbc4ae46678a5e07fc33346a58a5e3dac0ff856b0ac63c8c16886a50b850d565748ae301520f8457790051baa0eb423f86e90a5e07fc1aa8f6b1b9e2bac51a8493228d1aae2c782f7230e41bc348cfb90b8919ae33580df15d2206c5718557037e2572335cae9089623143ea80dd0aae06fc43846678206170a230c461230d155e86c90448a5705cc186452988a63aa225ac4e308fe273c36f86b715d642a461c84b489f7426c7d8807089b737fc26d447f8a2e273a1d6c51315d90e360df849504ee451c6d142f9870e32da139c4b3228508f665b84f083a341cc7a4914e82073c8c0819160822b129465b8ddf1bce0e5400d8528815302a42d18af081db07fc876839680ef01dc806803506e102a635585a501522bec2ac8b0509f6207a054c1150b0e1aac05480ed0ab214bc2238f5f05f2022c27482d505ee11440e8823d152e230c57b895f02f206fc31c423d918208f454a41d183a22bd211ec55701be09ca0e8c5a9162a232451c86910cce466c88141158152169408a86ab15f611fc22380df1199045608a849f0d5616942a685a30f0a14bc26e91611f1a10546ff8c1f18320ebc7ea8c11047a131c2958b2316062be436985970cd61bac48686850646386208ac6ab0f0a105408a80d506a2305c0e8832595fa26fc58f41158f0a1aac05485a50b4e0d4408a8433086210547018c1b182e0c942978cb71e46307c78c81e7075a3064608838d0df2243208ad18720361aac05483510f0a169c29785c31bfa10542b18fa5086e2ffc60b8c1d183e458460c8c030762079c19180bb02a230444868ee902291e1622180a88d57111405446579cae3c7c16a84511dfd14ee24f916088ff16942d4856116490d5629d915685f311842e1427387ee396478f40a98b4e1694587878504e62c240768a9b147a195c355878904aa152c1e380a905aa0c1423f8efe815328f432b85a70f0a09cc58480ed15360c240bc88c7089a02a47238415182902a62d385a5161e11345798785147a195c3c482550a960f1c1398b0901da2a6c2a682f905f60d5458885df1c3e035422885c31bfa158c747850d01522dea1aac5a705ee28dc17c844d15e613a42718b0b12c20794586835106aa07646054a3d8b4e1e142ac854d0dda19142cc8b111c8e138c16a82f712c22c347258a368f13169c2d28b0f0f0a09cc0768a9b060e0b543c3cf5f1dfe159c2b18b1905991e162d385a50a5e2c3a139c5a70b4a2c3c2978c010ace169c2d28b0f04e60be410182ca84e709cc2d38789147a17242328093012a30042c683650b4a2c3c2b18b0d0b1e28dc23b80ed15361e1c3c2844b22c23d241ed88c703ce3f2c4b081d9182630346028c09181e0ebc0b7823f1e0128f613985a7180203b454d858716221e242a68a3c84e7169c2d28b0f1802158c7b580ed010a09cc8844c018b4e1694587853f1802118c793453f85f214fc2e24c018b4e300458880ed1536169458787890ab215342978f5f09c6258416a82f705f62c3451b809303b20f6c14a82551e5130062d380ed1536169458787890a9a14bc7af8a3d85aa) (ReplayFast.packedGroup 6 0x13ec55089bb14850db6221804c865f259c70c83fd10ed0136012849f03620dc4758853120663c5c2ca82b909d600ec1a78a8d0b2e1bac3428e17201a0cfc19782c9009a02ac62588c106da204445c83f4869f403442a852f1d62110c1bd87d2836300941b8834f069643c48d681b093eb432c2d38b4e8363165401289f506e20d3c24f90f103620fa45f749f5804a0dc429784451d610dee1bd8414904b2094166459389d603e20d8c85503610cbe2c9832e91e33f548e644fb956e27d44788c0b171901c60388a0f09f53b161f088769d633e34237854b048240ca237c54308de3e32724c5171369330628b8928995f168c75386eb12de32bc4944b1f87b6024a1f6cf7b07d9230e58f8888876f0ee41db85c886ab14bc2c684e5094a0d52359ce13118516fe359906883a316fc2e081d08ccf07fc6608666800f0c9c00383a891cb020c133824b162922e645c88e507ca239a647c1bb22e922e61f183e111e51fb617782f115ea3d8a0d5c1e303be06ac8b047d38322323c6c48cdf1a8a1fb409587d303b222e2716cb070635329e724900a90430d6c41043259c5a0c92156c58f055a3b342e34c4d989a329c0d34cc18ac64582253c50d0a1e129c1ca403396ee00cc6144ca5a3923302197c32f20f514f61ca8eed0a79233e6528b6080bb017c02e8f05119e0072752c51711112ed62bb857517693a860b98130922305ec0b989109d1f145c4ee4acf959e20640bd8910997f32fc5b44bdb8b46169c5ed487b8a2e270a40cc819159e22f242fc08d040e21ea180c2cb10f60c023f3c85f0fcd3a0e2a0854a9cdb111442b4e59812245b2725c57f0b6a3fdc3874e3b8b4647024ebcb2d0a2e275a23fc47f15d138b67168b9306862d7a716c343166538a628b882a959f05d40b98ace90bf217c0bc88189b272d0c52282d7154536467bf8f808a7b14f42e44bd39d8a2f4a694c1551a512d762d38fd895bb2b745ae906508a62f0a6c7c343165521ae26084f090ab077c67091649097212c42a845d10d52c766c88d8f06d6364a02fc50d0a1e017c782430f84d20c3c10382ca8e17062c7bb44d7891a1c2a19ac4d706692c1e041808d031d2bfe10f918c919b233457f8b071639387e78c8fc90115384649e80f312f12ec64258bb102ea23ea5a4cae522022d226fdc89301be27c26d1cdc910fd2e9607b887e95ab15a420143fb8ab60fea565c515218d258624d851b1db523ae8f98ee1209e024a461cf5d0b91227e4fa8dc91309204647288eb06b6230a3f2c4dd0b251f3e2d28ba4899b16948c042bf8a2a1fe2012c025149e009441782bf004a2b2a15fc5790b2e1bac31b80250c2a113459842998c6e03de0df90ee804b009407b8806836b1674378862104b206e40f840f7853206d42ce86f30c0203dc01281f5113e05cc0de429988920a6401281b501ee165415f8191099a05cc3e944cd9446351214cc449004a03dc2ce86f30c02409428987e5114e06f606c810c836b009451540f7804a11340fa8a42804b37ec6d18e11037a15e42cb86e90c821bc436186eb0c6e169413b90ef1fe2009426e87cf036a1124437849b03b2451c14c84cd017e0ca420380f71fe6185447247cf8c6e112440887cf22061fc2408cff30c2a21d2407c00d009106f626e880f102206442ca82bf12c215e42cb86eb0c6e43bc0da81bd04ee1ba432086f10d86169442d8ad5093607648a384cd0532030c194840701ef1c9c07b4ad584ee216c7509126902306442ca82bf0fda2582407c595057e15e42cb86eb0c6e165420e881115aa203a6fdc44b1bf538462758da29bf737ec6fec1b3173137ee2ca82bf1b46113426e84a303c6111c7e38dfb09d6107c6b18d891bfa07a46548da09bfb07d43f74dfb8af2165c37886c30b4a3acc4b38b2f0936076476d84f51b09368e2bc8595057e165c37586371b4637ec8d284490b2a06443f08d45070a10726fdc44d1b4616948638def2179177e06d85df0d5d37be0fa882a9b47144c8a24ad5a38e2b525d2c5150d5d20464088ff311611f4e3e98898959730ac46f47e18fc245cc8708aca918f0bd446343d181420f42537c5772131102e2be840a8a9b15345d24181813e0602152c05314dd033e15280ce99e30b1c8334c478b4a3dba317c2b50c5d066e01f819a9877168c7ed4c258b4a30925d2c5a9174930ae2bc90b49847095461d4c1f813a481a0eec14d03b906060a68180983b311c73f490fa36246ea452c1591e851f963f285130fc245cc870890e8fc322dc3f0817b12151f4e452817b0fa5306e5db84d9179d306686385df16fd305e1a18822982b219c40682d710290b6e18282da95fb42b457e4c1380720512608c5790aea2a12607c2bd062d30362d18c0c9523168c2d28a90981b16944904c0b82f23b0a58acb150449302606f91a2980b02941144c03939e145457644b582ca12d2600c6350c82386a5d9c2250452112c7864b7b83722e62268c3eb0dea19745d983b122c62a0c0a684d0964b15e413b80dd1ffd2c8e7f88dc5020a458a58fc51511bd2c6e0c6849084873f54121426584ca3f1217ec2fd0a7240c2121c1e104860892062d03d01892c6606b892090b722e40b9817910b52c5e8cb807c962b3c341144b0f88b23c7a585c085011e064a584c58f1b9e388451e48718b1e0bfc4384b058a3240c2581cf1f22b2)) (q (ReplayFast.packedGroup 6 0x48c7844097828e025a178c7d10a2e40820c2c18506da0bc4348ca99215630dc3ea901485e3001c0c2836d0b2a1a441368ff517b2303c17882ef1eee3bd43f6858d09e11a461b6869100261a441bd81848d23112c1b643d5837e2e621b6c18506da0ede04383b71ef10d3e7fa83d5069e2f221eacff504da3d8c1ed83d507ae3f7c3c243b785ce07e476990cd1e8614dc1db8f6286db1a441b68185000e0b9c3c391e9144a2dd4496912d12691f4e40b89f91c910db60c2836d0f134054855858f1f6633c489e436d800e1a440c282e70f0e191c8f48c110f1211141b689a7218d1e2660891f11d650db62cb86eb0c6e0db445646918b2a0614173864723621e2442c8691011e0af43e94859857a3e520fac1f512ed0616434818512ee001c5b081f5a1ce28920c2c85903ea0614225826d1d4e1ba46eb86eb0d6a15cc223844d212223443fc8b4b20d625aa468c6b511a220a47558b4491a32e24835897c90b306140fa844b04da3a9c3748dd7000e111c22688590ff22d1a42cc573170a2f147558858917307fc5bb800b001e1114452856b22f63e3a452c3971a260e520c2c18503ea16540438f7911720af40fc88a4917341743368e07014a404a452c2e1227a3b4c70388a48317144c4b980f7149d06160fa80871ef216540fc8185057a0b8489e8ed302b2062c79c4185a0ba19b40c28f4305aa0f548cf86da90d307d413690908ff3345c8a08a9a8dcf14640ed41f5800e21a40fa88cf16ea289449c41f590d21b9c0fa84490bb6277489e810f088a276c7a689d883eb21a400385db195e289400389d703ea1fe243bc9d723ce037c4444869800e2d84434844d000e277c75386eb0c6e168c35785df11b606e414780d9105521a600390cb1bde275a42ac59509e11b9e00388550dce21dc43446e7800e215445c80070dce21564b7885515162dec50f48b996ea279a456c9ed111e440c4de48778bb624a2434c93916ea26aa373cea70dd618dc37348559d4e1bac31b89df1b92292a373c8171449186630c86e6902f03dc72448119b1e2d423e9d1b106320614715470ba04207043e845df998225ba2ecc017024102f671487f880772d1c28b89da800f1374275803b017a001a249c649217511862c78912800f0acc003433f84fa2a5a033c09b00cd033628c911a817b03342ca82c10179001e003803b019a06c62ca858f05ee0b0430d404d8dea197437986ad16aa2ab458188de800f001c275804d08c22d0c5ac8b6715e20d6c5138445169d01360d890c108c2001c2cb86e90d1e375c37886c309d600ec13e8445067e013426c8b48809b2cdc59e804d16710cfe19f8aec88c31124003433f96c62d2c5f38b3e848736a44e141b18e16001a05ec58f05ee31446e740078076001c25182fd03c2163c13e82f71c06461c2198824800f430406682430b321bcc3568007159a2c9c59a8b2b161e234a003d0c10b2a090c2cc86e90dd61a1423081b10fa616a42ef83e11c320cfc27584c3082a124c40b85d91c7e1bac3428e19067e130c25090f5004e00ec13e8b1709b243d405e80d7050e09e439c87371ada001c6b845df81ae2352121c4610bbe130c2b1856b092613ac066844300762b342518243104a0b5417a82f315b2421412a854b0a321b6c59a881101ae247473188d09023035c47e45df807643042cb86eb08861a1419f85df04fa2ca459a84d9164d177e8438e1901ae23ca230c53d0b2a118420c8855218e03a42d28eb717fd118629e88550076432c86388110b3a169423086eb12422e742ef886890ab08040fa80d70fad204660c90c70b4e169488b8b7e8fa73acc86585a516322a1a197c4eb140d033627580cc8567165407c40cd819a09c402540cd89ba0acc22682b30a7a00ec1978225045a033417690ab202a2a6418d824d02be3d0a066c449045a03342b184c3209a38d479f43fd95aa130a197c03b0a7a0cbc1fe405d980601721fec2e1227a0c6c456815909ae2c1c7038e82865f1124159c59505660ff4116832f0b250ff61fe853d00260ace1fe803b056608b417080cd0ac6130c6178ed2856700ec15987d285532fdc76682a88fa70b8418b42b387fa14f401d827d05c23ecc89e88f1207a0acc2b184c320fa38b410340cd9f6607ec0668c5f05c209f4121882505660fb40358df71da50ff63e9803b0b2a130c2b180cd07f91f4e70b803b0b2a0ff6170831b091a0ff2385c371069b0d34503453d89d6281c1b8446f85da163c61e43fda27a34540b2815908361242026c51b1a2d00ee01d8595009a112c5dc802504da07be37c8592809b00ec2ca8b8706e207bc2c9844700990cbe0a1832e83df127c1b88593088e14bc237850b1ec606bc0f7432f85ce3b4a0f7c2e70a7900ee27581ef007640b47bc41ef8e1626d438583fd065e13742bc85970de2188412a81ef13c11c2e1fe81b9065e09542ce86f109f718840f843fd927621cc61587ee86f70b9c3c3436d83723da2197c03b0b2a0af4197434f830a1c2a197c04b01560c7a0d8c1b106e100ee0128371007606c65bb80371851017605490c68077137401d404d8a5e3ac201dc04d004a0dc40d884a309d6385c01d803100b900ee0128371067e16540d882b909d600ec1a78a8d0b2e1bac342832f06da1bd432e86e91bae1bc436185190a860dec1fa855b01ae237476d889c86f7) (ReplayFast.packedGroup 6 0x127c4d4850b0a62151418d80ab00b526a689e83e9886e2892071c0e307d124de49b89a8943b10cc23549a9935206e450e46d98366001a303ca970c0d15fe0c58394819715fc14a80cb0db12b360bd8bf8956f076454ecdc904b23aba54dc0dd1cba179e31b86850bcd2a5e342863709661aba2f3c28b0abe179a0d1c27d11e20cfa043c1ff04da021c9018a9f2146062c01a81a5034638f46899042914b062c4524a7985aa39ac54f4a4d815637aa513c1ff230528964f68a27010a0e5474c81af09d213ac07c8dd91449289e51384eb1ded289e7e38371206602146f54a25a35607fc2a2822893f3310c1498c7493db27b44f9c52f093e0de627589f309860de479b854a93e73a446f6854a93db01f421891de854713742758fa484a3094426a82a2924f249c8fc81b913912626663810519e91fae27784ba86ff0dfc5034669804e0092189cbd514f207644cd423d93122bf45dd41cd839613ac787844b002619a40e680f9097e14bc173850b088e39e461a839504823f5a0e6c669058e112c0098f0f039a003c01c8035088e05141898c3504790c4e3f583130a951fae29684f08cd3112c0098f0f0cd214bc2968fae8cd3111c787844b0026072c07c8f8d0fd61722270cf8f0ad60e5a066c6eb0dd21a646eb80cc84c713a415d41bb84c619a474b8f35037613824dfd1cb1c01262657e8bd292ab03fc080800b0102010a0afc15d02be43522a3d1bd108902d62a380b4876b192471143659e320d941da8b1a928340bc1ca45d18ba22552459c94101e6262242fc85f024222ca4dec0831e4126ee6498d6d042236924d3c2451c8d0a36146817502e62a72488c36506c6021465648219e323f242e14787883a1e1c072881986c636da3c3c41d0322351440c8bb1122220843c34281850238ca4beccdd19b20dac66d496b876a0d947e48d948253313462d836b025234740948c531955258e7a38dbb1c8d253e7a1822c92973f547a382ca8beb17d418c49358ad241841f4490f81ca40e242dcc0516291fae0d791a681f706e407d46fd821e380a37cc1ff1ece0c2c16a87150b6d04de71881368da7247c06f8b9a8c5f27cc06f88948beb17d418b45d3838247fa2e8c94f0686252a25ec1bf038224d224cc1a72392084466a434f8b464622156c1c1037e1faa13fc01704fe0ab214bc27d05c218bc89e41f5a05e0e6a0ebc5a30df9075613e8f6682a309f417b8f66829f053c6948cee829f053c0a88d088317006c88540b9921e37d2013c2230b2a12b4013892104da0d3c37c40278b2a24b4136885b030a303c0d982d503ea15cc75386db0e121bac37483b10d6a18dc320906912e6293c0c58277237e457c8a58ddd097a174c14b81d703aa009c05c84990a4a1b4c3cb85d090b712b4111892d1ffa09b42ca8185181e216c4b184f112d614c4172496b9ffa3d8c1e982e492c707fc5d5492d895a24860e58184923b145c647412588ae0494214421b8a2e070410d490f840a243a489cba51151214e4298bbd174d233e15e866c915b06fc43f40cd9a2e03348084125824a3e6a3fdca7b0bdd088e25682228a8319b4272905d1fea05745838e0715ea15047b1422384461fec01981b3173200cc0d98b75004a292444e8a2b136a22b461f8e7304ea1bd40ff830a844718b4111485b996a07fc0e5462d8af2258c01942238ff600cc0d98a49113a45dc527862d196a32dc29681cb04463d8c06b8fe31486003c2228c348c5b06cc526857522ee293c06b85ef0c5a39cc5218e4904ea1ba42228dd7148e199c7b38d9f14a51fee42d803303662e640128033036617bc72487fb115b308452647fb806606cc3fd485b90b600cc0d985ef0a262e64527485b8066216c65a8cb70a5a072c1118f631fc6003c43bc4431869216e01981b3173200cc0d98a4d0ff739cc22486eb11a234622efc387202100ce0c2800700662aa446d85df16a205e442d87fb16c22cec754902908a23c6a3fdc85b030a001c0198aa911b6177c5a88573225209f43fd89df04b225ba42dc00700661f4e46d8a4b185620aa2efc0070066236c59d90f908922cb21eac4430fa62ddc2b5800f1149013645790e3154100ce1ea8033009a289422291d9119d01365ba803307aa22e42228876806700cc13e88ad030a001c28985df23d22d5455688df009a1fee0bc85731d4e1fec89486eb05aa095430682cd045a043c7a745df87aa145c0198185115a001c45c85df10b621ec7478179137e2762467ceb30aee25a2026cb6b0b1e2cfc0268dd4915b11241ea487793b215dc45643d590ee00cc1ea84611c7d21de2ca887711be1694289920e90ef21dc512856101be259a43bc513166243e459f47d396ee3e3c7b3800b02c634522efc461119d0f560198185000e15cc8658ea70a2e1bd432e827d07aa1f4c47e88770bbd23f67b39115212112ce06f828f09663f423e9caa101be479c4a643d5830a22bc4448f6721220d5616a8e6a806723f41ea81850b2a0ae401281bf144a1f4c45c803311a233120efccb503be0d5247ec93b0af2061443980250b321bac31b8b75220624a445c896691a3227406f8a42915b2dd459089da90d3168c36f485b96ea222240bcc171035155e06e8556878b12b465f4187878a061a08ac52d0229099603f82648fdb02045d947d5813e37a23c3c30310b51e162c78a3c86db))))) (q (q (q (ReplayFast.packedGroup 6 0xf47df85e50bda180c3408b791b1a02dc06782c51e2a33ec0608d22816f02bc6c380a318ea018c6c08fbf0bd2185c0568d7d00ce000c0558d39012e15ac2b38095010235fc18e8305116205fc72982a919f603cc44c406780c636040558d39007a02bc6c3812300ce348c05680a31afa31d40118fbf0bda1a045bc8d8d1c4a35fc18e8305046a1ddc54a8e95074636241ba8d8280cf048c0318d81015634e401e80af1b0e025405680a31afa31d47df80670bd617b42eb868116f236347128d7f060a0982031c003015634e404b803d015e361c04a80ad014600c46be8c7500a2362485c837d1b0601041d180b70176031c6688145003e019c03185e502aa19c46bf82371c4a3632063c37d097502ee0558d390062028c63a8d89016e0df40568d7d000600f405d80cf058a33ec6918e5f142d02ee6be8d391afe0c7476e40b78246049c0958d2319a210048694097829605246bf80cf19f5019e001856b0ace15b41068c631af5000e0018d88800b30c46914003800a019c6c180a318ea031c6c08385015e361c0568d7d007a000c6c68b790cfa3a5c50b4003808202bc6c383a3012e35fc0018f14812f02ac69c80ad1afa014401e80af1b0e025411a814b0b99000e01180af1b0e0c8c1d18041007a108404b8d23087a36141c486750cc6000c4a58348812f008c0558d39015a35f401e8095024e3a5404b8347046a02dc05d83f31afe3344712802d01cd031e0568d7d014631d40578d8700ce360c1d1803d012a031c6a783cd1b8d031e1be80a318ea019c6c18005007a000c26082ba800702ac69c80af1b0e0e8c01e809501022be423a847708420f2c33e86050ce63a5c0a383a920ee000c6c28cd1087a031c7678d2319da044a0a3c095010241dc03283a9028d055616a8305183e0c743ba4067800a02141b983351e3100160028d8b015e361c23c81f6800b362c0028d83014631d40fb8051008202bc6c3803d0faa019c0578d87074a02b46be8235046235fc6bd835f0cfa19cc74b81551b0a0c9c1d5836e82ab025404185071b8e353c7ad8209058e0e7403440679b1a0e2c0288041015e361c1d2803d012a08dc1e8867b0ce21c140aa884a800b362c00280671b0a0ccc0568d7d046e08c46c6910d1af50e760938d2280cf02bc6c383a506be19f43398067071702b46be4067815e361c11a8237046235fc6c68d7b00ce0e24211836f858e348a1afc03d015e361c04a83ca800b0014196c0a318e90cae1b78d88800b00140fbc0ab1a71019e1958d80800b01440578d871b160e9401e808303ee197c0ee8001000a02b46be832d1b0a019c1c58209042208342798d4f1eb635ea196c3771bfd07de01e80af1b0e0254772403d807a36220a3ccd1018e361201ec14706d208bc6c680af1b0e0e9c0a38369012a02140408dff1b0a0d7c02b8019001e011405680a301fa34e46be8c7519f6285c11b803d02923a4a0a3c0af1b0e02546c180ad014602ac02083a306d635f463a8d391b02014450b8e9703ee363411b81470be107de0568d7d008202bc6c383a3015634e40518c7500a2285c2f28c1f1afe17b4340865f012a0f3c6c581f71b0a0ea42108d1f08ee37e20fbc0ad1afa02ac69c80a318ea014460f8d7f065a0e746bd81f713110f3e0568d7d014631d40578d87015634e450b85ed0d020e8c04a8479079d0e7628382c3240a133c81a41f78042188c02880af1b0e021411881f71d2a07742798d231b1610f41ce4a179b8e262674e8d4e818f048c0938d23018e420a4a5c4ad0575051e0a381491097348c81e8cfa8dab163c8f290d487db37f400341c7838a071c1f64651888a0e522fac2bd0be9193e43a80d90fe118ce1f180df21e5149e17b858f1b9e1e147af8e2083f307e4114413781b23fcc0ba813687f71a2c1fd4525802604ec76943998b460e6224cc0dd21b50ef62c1857b15250eee45580df14bd0ebe4ba81b913c9010e24890c508861244224844b075e0ef427580e9006613bc41f80ab1bb2010c2a2800b001e08b47f78395126e328c66683bb19910ef627580e900661464298818d09de37647bc883f0a8a069c49b8b5f13ca2da4661820d0b7d0eee2118b4c875f1514225849109d6072c42d81a124190b761b4891085571264652421b801a3caa0b0c42108d5054e00980e59c2a26a40e5818505ba3ecc101913d05c20aac28383bb04fa365c715811d186e0ebc10d8e151352072c1028297060624dc07281531af205842248adc82c303a441f8cce81cb356c21b8161062a34bc6b4839501ca262442543bb8a9618cc18d415389e60a441cf8152875f365c5f290971c562c7a1cfc23f07623b642d88fb482a708fc2798291086e058467c815305b2193c328839f075e379c6b7439f847e09f42928edf0a4d0b7610d82ab227a021404783911e4a048210dcfb30556141c2848e151352072c61b8203040a07cc13e8d97227a0b8414b84f306060a448ee811712660e7c88483bb077a0ecc12a818508962f6c49b813b0daa0b746bc8d75043634da36acd2f1ad2359c10dc479142e086c5f042dd847e149c36a864b05b20b740a58d348a4f08fc29385250b6213146b7894b098e3542155cfb3040a09f465b894b05c228942b181a30555289628582e1144a0b842988fb3040644f402d9106944b09c4055831a93533ecc101913d05c2) (q (ReplayFast.packedGroup 6 0xfca2f5ce651275133e0e58ca1199603cc0ee40ab92d2138c05544879ada35ac1b58d728667133c0e540ab89de02aa053c0ff0666002c053446f8372277a0d6c1bf105502ae7328169090e202459e858303b202ac23781ad0976334a0d6c2d50bd502ae24381ad0fb62b8c06a80df015620d22f1c3631cf640e2094c1e72142178a055ca07205a012c4888e270806020405580d30251121e5718b3d035a399424385ed03b2281c02589111c4e020c0f28b1c8bdb036445044879cca32a402584bb0662255404180ab03ca121c66981e9199517ae0f390a105950f360ba810c835b06b42718b3c835b13bc0d683cc8bd313a41a843cd82d2131457183631cca32a4503902d01820f3402584bb066202bc188824f163a05140ec82c7157626e22f2c22d005e39da16ec0f306b60b746868ead19cd05a627781690976337a2e6cdb71e3237022e5d05d0a7b09b402141698a7a05a465c8b2f01ba20b229ec5a101aa15942f4840282d314f42d08567197239942e681690b9617944bc45cb8b4203542b285ca8bd33cdc526831e82d3168406a85650b9605a22f2c1d90bca00020b4c1690246173429e85a10ace32e473285e50002076432745e583ce178e12782ca82d332e473285d70bc605a429e800103b221ca0b4c5cd0a7a32e4732844b089a2cac22c85d7000207643f88e1102d1178e2e6853d1be2178c22685e51309178e29e8cb91be239942f188828b9b03742e6853d1be21fdc2f2ccb91cca178e0ec80010baf093c85383168b9b037406f85cd0a7a175c2f184e911ed178e6f8832b108d175e65c8e650fde07640df8001213e358a2e6c53d01ba32e473284ef10360d6c3f781d9000236dc670824f1e323c2a0b4c1691b8114f606a85a10aca14f42e5c37f080514f67328a4309d213bc1a884e909de399451a8a4b068636ca267ce87005e3f8a250c0690395124e7758b548917163c70182f71b9e461c0b284930b8902260448ea70dd6122c25090cb0a2a2bda250c9ff140902260cc8a031596022224cc4531211122e22c84570cf21f3c5d342459eee024c2e282450a9512264ab887f02f22682123c247134d057e0af91d0890f34fc67f810519ad120e04190bf04ce14e42a5848709de388a065c27723f60b5c82981e901950dce25d837288eb0d0c24c446f84ee1c0c7f842bf892a03dc0df8ff8838b11bc86b85131d7218dc15f803310561c8c3eb81b3038a3a9c06b8b9905121ba4411880704ea375c49a8e09105a146c68b8445104d11be86b85130b2a16b42c9882a88bf1124225881b0fde305c3eb882301be0fee0df828f0c120fec31e443d81ba193a210d02106d20d0c20dc81701b2234a1a3cfe9068d10361bd80128803169c8fe43f389de257212fc17901be3eac346865d0c2618fc1868309226a097c14741d188ca07420c3c189030d0a6e14d88f084cb0204132402381ca285200fc023003d0f46108821317e10f3e06c8998879b32a488c804a8797036465e43bd95d2201452084e90b2628fc44d80d90db244821d5c283153d0ea68518120874f2f5c54043a581ae2caa1cec4eb01810e2e15a846e871314ec0e6800683f3099c0fc437da39e0cfa1bac1b300650dce66e859f19d10dbe16a88ce86bf43641fc4349a3c2475a1a3cff508de163c17681a281a33c4417b827d20f2034436a433581ca009a199c15b1da20c6a196c5850c650cae2748592864f035c44443238982001a12bc5450b9101a62758257205a13a4654804b00920cc425d844b010600340038449045a081c034431d84fa2092158c1d912e90ab600480468557296c4bf8dc913dd09ae2bd90d084c312842614043891a010c2a5425784ae00bc29e425789d60122118c4e909d6106a106c2412211010e2458489008507de5b2898f06b625920eec7c9124a07044a141d7a04e26ac0dc8a1e8303247c48c88ab2192220204bc2ad012d05fe84a899d02f2249a0a5cadf17da05e449140f5836616fa04fc57d08b20f842d191892322075c3808e3b0bc6052c04f8695074e08fc07a840c82fb05f48928482819b0f8c06641558a3216fa0a3c1792052167416a91670de5049e0ec8000822709047448ee281cf2aec4f240cf88ba2b0a063c06f045103061988f7281770adc00040b79f5a1af431f82890ab23b2a04dc2b101fa03442014097900206e43fa4095889600ca034c83f05562792033c575077901964378cde80c71b8c60f862a807b11241a8401f87460dac00f402d88963762010c27718023fc200fc09b079a0192002c36900950006000804b070a3622001c5fd0219000619680631b1602ac69c80af1b0e11e41d2803d012a01441e5867d0cf619fc74b8617000606040328001004207746a78e0f1afa095c0344003803e33440558d390006020409181270009007e0578d8700c6362c0558d3908f20e9401e8095003e04ac2e5806480071084196800300ce048c055802d1a71019e0fb80a318ea02bc6c380631b160e94001803d012a11e40a680671afe033c67d80971b0202dc22f86a30bf209ac66880c71b1102de0318d8b010a10241958d82812f172c7df406780c6362c0578d8700ce0604182838a80cf018c6c580af1b0e00f430c406380ce02ac69c8003014631d4031802d825633440168e0a80c7018c6c080af1b0e028c63a80ad1afa000c0558d39012e) (ReplayFast.packedGroup 6 0x4bc42b80dd16e10d260288055190a320c2d88c7a85b730a45dc81db0a062292110c05300a201548ef909703fe312208bc07900a2111c02b805518fa0a9416381171922295c110903718c21e7c16d8a1d19310b6e02b80510b62326c1dc8c9708f21e42110c07900a2015c152805518fa0b1c6488117088e013c2388c991dc21e7c09d8c8918c20c143bf84570f0103ae03c80eb027f04fc15240eb888e01e411082db0736113407542db98522ee41c7803902d1088674c8c2900362ee479e407b9e8a1e9a03cc1410692161c2d6806d041201e403d804f00a6015c02a84470906199c8db81431a4a346c1108d271dea0bec16d8d2a869305040298057088e1e7c27487930f221de43c78f8508ae1a7434f86cb0e263d6477987970ece09f47c7433388ba1eba097cc77193e131c64a40db81b6112c097805300a21ce4390878d194e3dc2097c0db025e007c207805300a21c9439d8297216e1da2171c05300a23dc2097c12f01b611243d584430e8a014c02b80510f763d1435086131ee104be22580db81b604bc171872f025e036c17187bb05d61eac1998175089a1d12199c0db025e0b8c3dd80571fa61eca175c0dd1f050b8e3c7872105d6007c199834908220b8a1a4c05700a60ccc21584511ba23e1400f8051082e1ed4226901506ae1cf2199c0530d361a843498613079e0ccc3ca837706e6015c1f284530692399c14b876486ef007c02b84110f460a5c1c5433386ee139c199438b86921da2199c33315c50dde1b4833306e71e8c226873c8667007c02b8349082e0a5c226873285d7015c0298f450d361a1c8c7872085c7014c02b8f451ba21e8a097c0db0f861edc3d78053052e0b8c3b7858722b6114409742e38f8a0a5c3b787af00a61174097c61d0e55036e171879b01b604bc2238716825f1114392805300a2037c7b8860f0d0e3eac39340db852e0bac223833301b61d1c39e91b90e65036e029805102ea036c097860f0d0e3eac1abc1370ed50cce02980510ede42dc3a042eb85d6111459542eb852e11140288769026e111c39d42e9826e1cc2171c79b009e111c171838b088a1ccc39d87170b0e456c2288e370e790b8e222805300a20ba409a82e30c1d0ba606c80df0e490b8e3438e2f009e3fc4145855f07ee0e2c3b442dd83721d4216cc17b1f35096e013825b05b22dd451686eb05ba270c34c86690446009c223821b15490b7612d8027154d086e7a6821b1ba10b660138aa304b7096c139c44d0445096e12d859d0dd618dc5ba8273136a03dc49442738d4a19a212dc59d0dd61a14111844704b6294c59a8b43169e09dc70c82731f6d096e2ce8b750dd2375c12d90cb0446111c2ce86f50cba1bac16c9143173209d452284f7148d0b662d183a10cd2009c0d984af212223f412a8275157e2a0c3708d9307c2290a12dc9e713ba26d47cc89d88437043c1c384e0819b111c5528457019a15ac3ff41fd86ae19da053c0a7126506b61718e2c834b0ba417541838036073a094cbdf10ca39d448b401b803612a40944169839e0694094c1fd020f143475d851081ff25644408179134503c641f8cb2818b2b3c3f340178016005c76040ab892a2472053c183063501ce45a8a6f1785007e27184e900e602ac053801f1cca255406a80c501e60dfc27791ef1a1503562778ca9218a4122039c0ab003e39944aa8e8700e613bc12e84e909760cc486282631ef20d6c2678d471a1901ce27481690156007c732895500e6031407981d9025233f2062ce8706663de405580f1003e39944aa80730f9213bc12e8cf70976012c8628d6d15f21024062401f89de399474380a700e60c0c503804909760cc4713908d103600340f18b1d01fe3de427480bd012e03546b68d6b18e2048c00f40ffa18a389c6548e8706e632746b98da71a9604ac12d40a7889a029c7438331005e383c2768e76814f03fc22280f100e6041c05388571aee13a40d640a786fe041c07f84451cca1fac201856923c6130c0788073015605a47328e87043606fc053823d045a0c54062421b9996036410d8d7684bb0ddc846421b91ea116424c415b933a025c0ba9094820f03fc2c3915a81ff03c422286491bca11ac82480f1088a05a482b846a81e313bc71384ef218a012c654844309220c6c78a83da81ab332c468886f2042076485240c599d6343c0828d4c814f425404b87c90d8a2672039c0a70bda035408387ef01563994039893b04ee1b147f889930c6a0f94320868f103e393c506845105aa43544d24073889201ca053c10707e6029c08387ef015603fc08380730fde02ac73280d9194203c40628cbb02ea112445940c582d21fbc08380d9018a08241818311062a338c66b823505b2192c318825c818b041c03983f30fde02ac732821b018a056c06c84cf09be13b44a2895d0bc643da0adce6501560fcc0398107043603143f780ff81e6036465040c5a3c603fc0ad80c5201a100a10dc10700e60fcc3f780ab1cca3ab410d86dd05ba17ac0798cf70d8a11244ce42dd81aa137c276895d12760b744b845ed888a01ca083c3f310e504063628d59165501ce0558e6507e601cc3f790450d1a18fc21e8ff11275029e73280ff02b6029c06240738fde10f407488751c2224f40838ca102da03fc08080c5001601ca1f9c4e312e217ac3f780ab1cca11344b380dd05ba))) (q (q (ReplayFast.packedGroup 6 0x3fa4038407b8b32006203bc4dd00e339cc3ca404f8ef21bac0278071088a1b1c30687931eb20064013805300a2477419a87431ee21ea2038c6eb0d320064029805700e201dc08b802700f61ee208bc0e51f6644f41708aff21460c6c0ac813b024101de375801900ee1e4c01380710d8e3d6476a913d0ebe428c5f5844d17a101de3758071036618dc0728019004e43bc3b84071830a0062027c0190b2a045c038826d00ee21640968bb90032001c0278f0d1d1613744e3404f9772047c02782a4823f10c403e404f84da08a400c80070b2a013c164811f0fca071a096c01904da01a42ca81ee80ef1bac00c800703661a6431b805300ae43bc3b69155085901c6038849f00321654096805300a2015403b812f035e04cc0838437189104ce09780190b2a04b403b850709ba0a8c1f4805300a2313c60e8c56825f00642ca812d00ee127c2858f17054a0b1c2a28c0e80e304bc00c8595025a01a40998071000e384c57f8f5b0636024412684eb0ded01c602b805100aa31f426e8070826706bc58b412f80321654096806906f645fc00c8007227e27b47a083ef05920684359843310bd04b6034840d0b25045e170913d13520064034852501b702e400380c99f662bfc0d68f5a817301a489e89a905c2149413e826d1da6056470384d70a9613741a38c3280f3126c28040758b3a006201bd0691f463d6200cc037003202e403a80790eb63d440bc860f0bfe06f438d4079803201d438d801900ea01a43ae80b900a601440b980d9025a183c71790b1051d006605c8079003205cc38c40198172014c02881330c1e38bc03c80190e9602e47f9871880f306e412c80190172014402a8219019205cc03c871c819318a432c8ec280331e6c2748019038206e43a940198f360324271807503961e6c2c5801900a6015c02880550f2a036c6348c6f188a3f54633811718e6131c63684ef1f49045e2838cf100f9036e03a80191d3d0326274879a80f309dc028805504b206e42f9407580321ce403c80c900ea014406d87b709161db409b872881b7036c064805300a2045c3c0877d08a60f9480f81750e3d045e03c80c90f36014c02b8051022e1ebc1f2869702e61caa08bc05300ae3d440bc860b0c22390432d8f6d08550326224805300ae045c307860b1c5e3904064879b00f2161c03a80190e7e1e9406f8ff10eda3cb470191870f0a10ec1288b90822f01d400c805300a204bc08b873f1ee21e92097c01901b6014c02887351ee21dea08bc01900a6014408b813305c605cc39241178e760bac38b40c99e8a10b41f287a280f301e400c874701b61e0c03a87bd00a6015c02887b507ca1a5c0b9873080f303243c88079017204bc350861300a601447b88116825f014c02b842f0f19045e224878a819302e406d807500a6015c02880c90f7a1e0c0bc869707ca1ed2064c05300ae00dc7a8860b1c823e1403cc78f00eb036c02980510192045c03a84450ef63dc406f885c80eb032403c879b00ea045c06d805300ae3d440bc860f0c2238bc32d90ef061a0c240d9825505aa4354116843308622ebc68d4075822e032403a812f08861f12097c05105d1045e03a811701b61e0c06484430f8a3d44222860f0f5a1a1c06f8fab0f69045e221811702261dba08bc4450192036c08987630ed23d4406f860f0d0e3eac3b540c9888a0322089ce030866461a064c0db00321cd403a874708861d043cd85870e762a6c38b4075806e01e403a879b01723d443058dd7019103ae0ff80ea819307fc61087950af603242b580eb9f1e3d9c21b82d52002143a064cf6b072e146421a91531e221d9a05cc0190e7101d601b879700ea01e6221879080eb00642d1879b00ae01d403c873d08b21b4407540799f123d4203ac79b0a2613a43c9403781b61de200cc79b01b6112c223878f00321d9c03c844d0f16014c02b8f450d3638bc3ab8dc90e9d006622380790026162c13e8037089a006405c902f00e902e601b80b9058e1de403c805700a20324648811302763182089c05700a20c1464480ad022503260a080b981723a1c15240b9803209f42c5902f089a111c03c8013006e01d628483f11e2100660648037231609f42c5844700f2004c027800b003202e417a8119009e01d44a0809301460a9203ac1190016021481b807481c7162c0d140c981923a1c09f40c980f2004c01b820504fa162c223804f205e142478880c901c60fc201bc27d088e01e4028805505a245f401b8117027a167c640411780f2111c00981171cf2447c0e5411784fa0b2c03c8447006e0a7c8be82d10b16004c02880550282310463491d107de01440d3805518b2250408283bf22ca025a01bc27d05a2373c2c5801300ae014402a8d9918f240bc64581391b3a04bc6a98145006e30d41b881170f7d051602a8d5300a231e46ed811705ba1d6a097c05500a231e401a8ddb022e1f1419987b6822f34ec6cd40eb89c61e5203cc44700f2045c0758587236a46dc4a081ff05b60b1473f40eb822e03ac223807900a20154110812f053a051473f8c83058a07d474c89412406162c56841f580f201440d38055076640dc63f8c5908f2113459580dd0e55051616381ff028a40dc74c412f80f2111c08b82211bce014407581a705b60cec1cd8e99089a0ce41df90370f3e3c440a28349059207d42c4879503ce) (ReplayFast.packedGroup 6 0x20c03284eb00d213a420a804f0946001c103802b2412039a038c34b04c101962758065101e00bc0e4406589ba019403884e900d2001c261841d0ad2113420182c10f0d01c603284e900e20234048844d2019024626e896b10d6001c5778b6513ca2d041ad89ba811b13a4034841c80e301c403280690a8a0904744905b0b8501c6222804f00ca16342b184eb12d6163c2c382b9004a01a41bc858d0b0e2d942c785bb23662bbc038800106b601dc6dc4065869a1114034808d009e019429b866f23da159c4644065809e01a4046866f05ce1412027c06906f6013c2ea81af093e0834328404f8a76127c02780650985013e2ea81af009e13ac1a94065839a3194027c23100d20dec230852f09d20ae429d84dd03ce00042ea836700ca013c5b24065871214ec26e846103ce17541b3852f0b2a0ae40008db71b86131c032408d811a0244177853920050a9644980d713e10a8e26e81cb053f111c019429d8662286a14ac59d0dd627d4357425185be193412840cb839600ca031c0cb0dfe10141c640198032018a13fc0190bf5027e00c809e84d30064268419b8032066a132c0190b9d074e00c81d284af00648404251803217da110c0191cf9087e04a821f095a215210fc1b3095a088465a8cb70a5a062c0e5821f10ee152a110d13b0d6a41a468c80dd08922bea10ec06909e1033e0678ad6843301a4089848a841f01c45b241f585aa303a0f7c4c5049e01c20f6ce59078502d682e826d2026216a02bc5171d95001602b80d5000a0c8405a8e890482161c056824480af16b402b836909c6001453d81ed03de387c25681cb01aa2ea410781f51ad9083e00284ad0b5a072c53d8ba900ae0da427181ed03de387c06a859f1abe07d61ad898704b22ae20f7c5ad000a03544e28a7b095a072c02b83690ffa11d44f490c5097647ac22688d683db138c06a8005095a2b1450481c10396265c12c8ba8838f145c4f1416b82d640720dec1bd02ea05cc56041bd902605e442741b190e20ada0d1c1a30b9506b681685e4800b16b402b8369000a09bc0d5d02d066208b20d1c59f003d051620b801f1f8502e6207801e80af2d3c02b80b9057605062778b4c817313ac2748b1080af16540a0814503461374586857500ae257473986e90c8202e451b827703b20dbc14a405793a225740dc8b9900ae28da0d1c14109d605160a28b47004e163c17682fd186e3fa40d1826d16020c720d1cb75125e45e450541458d22009c5398851174611cc2268b7c8283050457284eb028a00942ca84e503960ae40d580330346069e225825a834729cc5e681271329051623091e90ff62d1a0a0c1b10cce009209fc3a92279015e02b81530f1104de17682b509ce04da09ecb37148e209c6ac8b28826f161c2e3827f12c60aa2099c1d9053206fc0f6412f81ba179a096cd551846083c6ab40f18b1e161c15e80748163119c2348e2a80eb46c42b28319062e02c403a807904d227b407885c9088214dc02d40798b1a163c2eb80010b0e01e433681cb030a0ac45b240f188ce3f2a03cc0750ace448c03a858f0b0e01e4544894914da06fc222812c80f3163c01388a701ae111452c4075862e0c648d8842500ea0c5c228825680ef2d9418983a708a601c203ac58700f225d42c6858f0b0e175c000831902da19b403a807703b203c2096ca5f023f045c06e8830822f457414740f18b0e01e403dc58f14a101e618c816d0b1a163c336858700ea3aa418c816d0b1a163c2eb866d0b0e01d403b8079000207645244079863216342c7866d02da161c03a8ea912d901de2c3858f0b1a2d9403c8077133e14a44cb407994fe14a453a40778b1a161c5b2827700ee39bc50940778a522dec50440758bae01d45b2898b13fa2dec5344075800201c44b481d921be2992038ca6d024e263a02bc87121560bb480a8a991f66039485d8265161101560348cbe80a70b040748191018a03c2028cf6703fe0b541858ebe809f35946db403788b6148426940198032013c37585990aea1e5426e80370032013c37585990aee2dd43d840378032013c37585990aee1d64029803702a2006402786eb00a1014e02786eb00320fac029804f0dd601ec3b94053806e006402786eb1ce6077c3ca40519d4e16642bb87b4809f01c434c863700a6015c02781b30512157c222842d0f1d013e03a80190c4e014402a8007009e1e4a03ac071088a00dc03880190d321e343c7821b08921e42038c78b00ae014c34c8f450c1a01443c78f71088e1ce2027c21d0ead00de3cb803700323d5c7ac4037803200dc038804f0f9a3a9c375860d0f8e01a43e08f5106561d0a038c0191eae013c038879509ba1e4a038c05700aa43fc3cf404f803200dc181802505ee01c4027879500ea1bac3638019006e0c0c012858f00d2461481888c70a321aac03b8743028e1f0203bc05700aa01e2038c04f0f2a01d437586c7003200dc181802500ae01543e3849b05ee2c14280404f803200dc1818a8f004900de00c804f00ee00dc0998116806f006408f812d009e1de401380371d4e01c43e6411f8ef2006419a801900ee04cc08f412d80ee00643bc812d025e04ce00c804f1d4e01dc3bc80710f9504be0d981bf038200640278ea70ef21d541db874880ef013c03b801880f700642b9807a825b009c08fc04f022f1dc42bc807a80e3)) (q (ReplayFast.packedGroup 6 0x390c03180211cb6148c29081050186095a05fc2d704ee15ec24a8fcf17ea1c343878715038606dc31b86e10c8a1b0432e84c91fe202fc6e2830906520414203814904fd051e2d5863f0d5e1c34321857b092a42248a98ff105ae37147798707073202fc2918521020a101412b413789d20172093c26300b904662cf8d5c80db01b403781d504fa2bcc7c78d1302323c1202ecaef024e017409b839d15d104de57781270b3a1bac25680a9075a1aba093c13715de049c5778137028e07bc2ce86ed01521b7c0fb847f184208720fbc47f11822b9c577859d0dea09f40ff830b152907be5778137066a2ba20a3caef026e07bc0a3859d0dd2375c4e788cb15ce0754610844705aa2bac72a8ae483df2ba410f881a828f16743758ed515d104de57781370b3a1bd432e814713e601a407c895d11822b9c4d48c0b1529051e4f980f900d22bbc09b839d13a6275444389a9138227ec571413795de12b44f983ed0779049e57481118222096a08bc0e91aba108466241018b3e3312070c0e1024e12b408082bb0686045c43f8eb707f5045e86e81b3076e12f2080c101024e040c3698bbf2222045a080c12701c23adc09b81470202418c47c4101a20618f434583f702020f84424410182022cfa0a3c94714d606fc08b40e181c2049e4768b2b1d6e20f44c081bf051e18f430083cc81c303842d4810300a6049c5f48adb123e05e454b86550d520c2416a912b0b8d049e75b84ad09de0aec1a183fb10fe26844ab825f13190386093814703de06fc0708eee83df21fc24486fd0d9d049e09381478c7618fc35c85ab0aaa12dc0df8972824f049c06f8912824f3fc414781bf128d040e2ce86eb0c6e1a140a38103024e074606f84b30ac1049e08f8147024e07bc2d288ad03a107be08f8147024e167437586af0a26237a081c147024e1674375811f020613344764147824e051c0d4c21903a5051e093859d0dd6047c0fd41038392040c02981471655049e0f7811f0206072402989f303ee049c5958aa111d22e3c0bc85751ec23dd2093c9f3039207dc2ca811f03de118415c80d7114e245445b887d03b22a74093888f049e078c0d48f6683ef047c230822283df137408f81ef0b3a1bac0fb81fb83f6245c2d28ab30d5d07ee0e4810300a60e9406b8147828e2a820fbc1ef0206072402981f716562a840a3811f11da45e443a41f783de167437586850d6a139415d811f21f6035c80c88f883df139415d811f0b3a1bac35a868503de07ec1a181f707e907ee081859d0dea197437986ad023e07245958aa10cae234a0fbc55b06ea12e20f7c59d0dea197437986ad03de0724081811f16562a8432b88e883df13e406f811f11b507462d48f68823f111c08f805309620724081825b03a627cc029852f0b8611447af82d5022a30442cc86f30d5a2d4423d83c71fae09548428aa88313111c333411f8b5e040e225810280f3088c03c41038066128408182d302060bf4029907310e2110c770809307b614d40198dcd05ee0c72081c44300a6074c7af90731fc214bc2e1846503a2040c0418fbc80f3229c87c8a6680a7047c029818900f2163c0f781f71732292a0fbc58f00f207bc5cc8e491ed107be03c804f030f06cc04a4079809e01a403c411f8b0e163c0e98189030e2a2408f81bf1291061e027844b0b0e163c0e984430b1a2d940c480d5232a3c1c0c391470c6a440c0c0411f8b0e163c0e98187023e29b20e9c1c900490626034804e830f013c034804f0886161c2c7858d030e2d947838a5f172601ec4c14187965a013c2c781118896088a027c04f039204442b8859b0dd618dc2c7825b030e296487781b316e61a6459580250ac600cc297850b070e37442238b7c8223013c2c7825b022215c406b859b0dd618dc0c38b47088e00cc75188a68223163c0e4802513e60f8c2c781c9004a15c42cd86eb0d0a1a641fb8b5107c615c475580df0b1e158c297850b070e10b42138dd108a2299c0888eff04ee24c20c3c04f0b1e07244f9802480a7158c2b38052825b01d48d440d5892a126c5f940539ece16f47b5404f80f20e74027801303a6161c029407980f2161c5af407980f203542c3897481ab161c2c68b6500f603541f08b3281ab161c5a0407b871a16a415f40798b0e01ea03ac075031203540e4844300f20154224883f039246546c88b3280eb0354173812d202a01d48ad412d85ce04b42c790ab0c360cfc26a829a825b0354173812d030e171403ac075181d04b617390cd0be903c66aa812d0416321a03cc0f113e60b9c03c8f5e81e30c440788f5e83a70b9c07841cd9c3a11f203ac31500e9072617391b10b2a03c40e485c5057a03947d9827d147a0df40fd8efa839303c461e414d86060ae40a6844700d211344cd89a3131e10540fb84530b9905364a48069134622040a689b30392260c12f898e83930e74032414d829a3f0207fc0ff16ca0e9c0ec8a3302f222aa0a6c459131d02768a98ef307620b5c13b865d0c7e1784183830921de386c04e814d03a506be2d386de80af070402b4167892a160c14c86430d7e39348258eda81cf0cc46b640918572083a046c0690b1e013c009878905a6461c17b88c720623ddc29b864909ba0194027806909d613a44108415011a0f7412284690b8e0bfc0b380250572341c5b28bc103dd023627583310102) (ReplayFast.packedGroup 6 0x4f2073c0ef0036007c079841680c7006c14b800501e600d400d8951102603bc0848aa080bb07fc16583011cb2094c25340238b46018a002c0e7104e008c08680050b46017428b80ef0b46443c4bd402381ce008c0868827000a168c28b81c123fe03bc595411f80da30a2086c10d003613bc060410d804600144138a0513ee2b3407789e88047112c01140f389de006a002c01b169e0014073cb4709d2006e011801b169e2d3401dc44d023d006e073803b004616b45a6801b0b262b0c53982d708962f1427f8ba280772d3400d81a70045006e5a6803b0bb62d3400d803b041213cc0738023002601a456181b5132900ee00d8dd30a2605a200dc02300362d342ce86eb0b5a168c2c9803b0d5d006e00d80ef889a008a00dcb4d0b3a039c011844b00362b1c55080cd1581006e1ce8b4b00362d342b981ff14f20752073c0ef169a0cd407340ef969a039c2ce86eb0d6a06140d990691695039e5a681c901ce164c01140e7969a05244904045868600d2011c82711ae008c2ce86eb0c6e03641ba828e8047008c0a08034804703bc22480e706da011401180f315922e040b98003825e000a079c0e706da03bc4d7818722e1039e02280ef120e26bc2cd86eb0d0a03cc3a688e71ffe157c07383f881e7112407740e7868601a4480404581e605d402280f311e6008c077836909c60d94481835b10f206fc07340f381de1124074804501de0da481680490096431462a800b01023452022c0ef0046103c02280f302e62a844a8810983ee13a456140f381de103c43c88e703ee05d2022c02301de103c074874d0b3e0da4659818d091e065c022908b12f903be46b8827004606f407980ef021213a406c810d178a264c13e81bf051e18f431b86110caa0c2416a82cd021e3a82086c0ef004606f408480d904fa04fc086414789de00d209fc5fd0c02183432d83cf033a0c22077c10901e613a407780050b0e24045e2885114e6464c7f940ef82122d3c07788ff11461f7413b82d7103a23ca077cb4f027e29c44058a6301b203ba09fc023037a2d3c0848a2110ae3172031c14700c503ce079810980462a92079cb45169a03cc09f8023017e2d3c084859d0dd2375c0b6890116ea22340ea8fa711e505b62ce86f50cba1bcc35681791cae0b540ea8f9717462dd44fb413f81e627cc5a78ea70de61ab446b81791f2e2cda079c0f3169612b42ce86eb0f9e05a2079c023017e06642ce86eb0d5e2d3c0798513120a05e477381cc81e7167437986ad120205e47cb8ba28047008c5a2816d09e604fc07981fb169a16743758637006606cc14482751f6606847a0885e82db04fc0fd8b4d01e607245a7806901ca282c2ed8bce827f03cc0b6913d03f62d340198beb02b201a409f416d804623fc0db81fb169a0e745e281c9169e06b40b68856836f008c0fd8b4d03922d3c38484d305aa14641ce8ed31ec6123447f8bc51326213c0b6c0d923cd008e0fd8b4d03922d3c0118459166d008e01181fb169a167437986ad03922d3c38484d305aa14647698f6302da0f1c240402388ee03cc0fd8b4d0b3a1bcc35686e91bae07245a782070112008c0db81c50d9a39d4481420781ca03ca0fdc29701e507be12e837f070625f2084c2230c5a29ca079c10901e62d32084c03303662e6452340f3803e03cc20781ef006a042453188f316de09dc2748c0906862e8a084c0f303de0424274845f10a1042608481ef006a35642748a73127e07de0df84748213007c079840f11ce295441b836d03ed03ce08480f303f62d3c002820709d22142103cb4f000a081c2748a72840f2d3c00286c502eb13a4480410994c62e8447988431fe605d406c8e4481e707ec079882701b2235a079c82701de228c07981091fe103be22c857d02ea2ef407786a905aa183431b899924020a2a0fdc8ff14e2213c06c81f79fe603cc084c63d0c0204220f7c01f082204f20dbc90510a62f1a0d6cde1132505a64ed8149873a2d1a093cea511b5030e05f8295019602fc01981b30b3a1ba46eb86eb0d6a1bb413e80c3024e124c09b84d91f16345c27a8b3e826f2d848348b6a824f032c019827d024d030e019827d0186049e0ea8f8f02030bd41d440c3984e2d1a05fc0bf00660bdc32382fd1b9a1e1205fc033004a040c0e584490d4902ee059901281533e844a4405d8a2e174a01ac05d09c600d4575409d88ae02fa031c6af0b561c3404e403580ba13a4574895d006a02a41d68eee806b04dc465805d09d200d4031807b9fea021a01ac07b006a2a5203dc07b00c62a5402e84e904da06b203dc95d00f62b8c02e84e915d2018c09381bf0176112c40d855711722b8205dc0bb0606206c0c8828d1a6502ee22388cd08d635da03dc05d09d22ba40df807b0176113420b40bb80ba01ec181881b03220a342cf8d2c80f70174225840f01d242cc080403592ba0c0c26280350522076484f80ba806b28d402e84e9031615ec031812700f6112c2238ae715ca05a401a81d524060b5412a90511ca901ee03d88c0817f0f8c61d407b80ba13a4574818b060601ec0b48035007202fc570844910360644466846b051a0f2a05fc05d09d22ba40548a970caa206c2958255240501ee054844515c22a5c386827d01d5014613e805080c701742748ae90152257423f8eee804306fc2bd807b03b209dc16b80bf0dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c2ae835b073e1322092c4eb019904461ce80cc820303342d685950b2621cc2b980cd0186001c0d9859d0dd61bcc31b86990d5a035c8b8828912ce157c22281250009030e06180cd806e25ba061c06912d902862758064806f00dc05080c3019a040411180330b3a06cc37586b520d211240888ab115462ab45538a3903a9044601b8101044600cc0d9859d0dd61ad48348449088a0cd489e8005167e1b5c5aa4101889a00da066c03703920332061c0370606030c066c4ad089a02fa061c0c3006e112425680a116862d6412d827d0aee166437586990d6a1bb437a80cd000a111c01988e303660c2c0ff8136819b028410d90e7035d030e01b8449019a0c0c0128037095a111422680c2819b00dc050827303aa0b543848449088a001488991c4806f044401b844b020200dc2ce86eb0d6a04f40d99069019a2cc2080c037027a112c08040cd814212b413e80cc8203167437586b5036641a42a680a10c6e12b454b828911be09d4066c1d51f1e110c08040378b3a1bac35a813d036641a409386850c6e040c0a0803715622a9c55681d1019a22ba01bc13d0366167437586b50282040c83486850c6e028401b87a116d6074414488e30aa601b40ea8355240500de09e81470ae604f40d9859d0dd61ad40a0906901421bd432e86f30d5a1a1431b81d10512284446f873711b209ec13c834506820754610817d05aa237455f86db061200dc11b817104c9051e0d9827d0b3a1bac31b82890abe111c00284d90e22115c59c4141824e167437586b5027a06cc83480a115422cac2ce86eb0c6e1bd40818b3516620a2413a81d503fe0b5418591130036234a09ec03308960a7c05091f3000a04f428980a10066167408184ad04fa047c2498b6b08ae1ffc5984127830a167437586b5036641a409383351661049e0d9859d0dd61ad483483351a32037441740a1925a0282085c445000902862568b75028e0284085859d0de61ab405f812713ce02f45de89d8821705045ba89dc814305045ba89dd028e12b405e8147029200140a0825b0b3a1bd432e86f30d5a1804148887b1efa40ac83f817b05b2028411a81cd0216055c22a82508293050412d84ad20de3a3c43d895f0179051e0a0825b0b3a1bac5ba90cb0d5e17bc2d381b3000a00cc51d906f100628644af89cc8283112c0a08445000a169c2ce86eb0c6e12b401981b30d5e0a3c05e80d9024d04fe374868f1bae1bac34c902308ba04fc11f8e70828316743758ed5006606cc2a684ad064e275c863413f87ca102c73381fd175904f60818294822f05747e6894e821b35246e540af8826007a045c1b3030a2d7c0df8974807b0f9473085b30e1a043c34c85df09c100ae015821717e100b62d383e51e3a160471c402b842a44d430786111c5e196c14783d10619004613e84471f1e01b4002810f240639a432a86530d32375c8b5842880130024209840f0bd213a40048413006a103c01681cb0b3e12ec0f7844b0e16045a004c4e909de00f412e800909de4312004c587002237cc05780090a86391c04584b11de100462258491027a110c086801108c600b40158df1003e06c42c384ef048a12ec0568c5507b6170425a410d805a04342749094821b04342438146827b13bc6f8801f03623454225802d0056043401a84bb18aa13a484a8486826710f44a9402d805a04362218587005e11244df9046805b00b4137802d0b0e043400f8df1036213bc83982ad1dc104360168587090a171c83991f3048e0bec049402d805a08b2084d06f000903ce69a8d11084634c2073c00d001e12aa032c0e70b2a019408180f902120e74079849d0206167437886c30dd618dc09980d7021a2a1c4c08acb125504ce0818c0d218e04cc4548da3054904ce28a813d10d903ce07384dd01ce1654084839d00ca040c07c813f098606cc0818a8d0b2e1bac31b813321de03cc4a3413382062a342cb86f10d8604cc152813d021b035c086413382062a342cb86eb0c6e37241478a910266431c06f8515115104fe19180e6827b225c448896111090436375863705560434099ca5d0f9e26da086c6f10d861bac31b810303b2227c8368dc91e0637ea084c0e7093e0a72032c0e70212019400381079cf2127c222807f9fba041a032c0e7000e3bdc01280e70212019426e859501f201a403f8083010209c4507854b0166001c73c8f4109823d6c222810d1f3a15b445d831b08060b541ff80890e1104362b38f9c82130e7407340f38f9e2492077c9b5113a302c52440e78222009e0138a4b089a18b2031c0250b6e3c4c16a86e6804f009c08180630dd21904375863701de03cc104810901ce29645918aa08213018c37a865d0dd219046eb86eb0c6e20343968c15102a3bcc87791bf150608cc0f4826881e7040c07785730b46018c37586370dea1974079880d182a200440a90ef060e084c75940f38206018c37a865d0dd21904375863701ce2a8452c8dc5201e04147f840e78206018c375863701cd03be0818a8b10ce2c945ca40e78c2a292a031cea71569009e49080e7004e03bc0798595057a113475386e91bae165401a8351083e36cc031881081e7112c07340ef83922d82073c0270fa5018e13687f90037111c002c01b09d2039c0028ac3000a039c4a8800501ce018c517801b0266138c56240e78036007c03180e7081e) (ReplayFast.packedGroup 6 0x30cc53b84e502a102962218069014a023c0b180a709c2001402a8182814f110c22580691d320e540c583d4814b029c22588e5088600140348183010e029402ac5a700a9029e03482fb014e3ff477040a7a0e61124029404382ba010c043909280ab01540df803a814b110c2258069144e428c1ea405580aa3b2a021c0b3008605740438ffb014e23140c98b0b0149029e05a824b03f20894063839d014d02d67fd80b3008605740438195206e029605281170452480c0d981f3002a0e742a58155030502ce021815d010e02cc0ca40a782723cba043c08704da06aa045c0d90195021e04580151fea0e7404340a381461792045c0a701163d8c1ec83d304da19b482e80b50176050c114408b89ca029c1368c6b1ec60f4c1ec82bd1fea42ac0d28ed30116063c0ac903e81173b4c0b4839d04da050c11481f30116146c03f40a784da029c07a9009063d022e0c1808b0b7d03d6053815d062209b427984e50a320e740c18ff502763ddc29e8541028608a47bc81f301e9029e27984e51da6029c09dc075141d029e3368ed309e61394053808f0a7a063c09d8f32814f3b4c7fa826d033a029c0a1824d0451067658a80751df106668bc803a832f0c0c00a839d0306144c226818d80fe031406b834f01d5061e0df80be830b05e40154007800e2e2a0c1c00716bd02a600380a881ab001c06a40ff800e03fa048c00701210536003814c80ab001c02a4181800e20c203bc00700ed01ce003807282fb001c1d340c5800e03120bac0070c5d05c600381808297001c0a5416d800e0eea0b4c00716c9055e003893682a7001c1d74151800e0c920a4c0071e0d051e0038bda8283001c1e2413f800e2b7209ec0070aa104de00391a08253001c41f4127800e222a092c0070ec1048600382388227001c8d74111800e4652083c0072239040e003879c8203001c59940f9800e2942077c00713c903ae0038b4081b7001c55740d7800e2d5a067c0070f31033600388808197001c47040c3800e225205fc0071365028600389ca812b001c5144089800e2b7a03fc00716d901ee0038bc280f3001c5f64065800e2a4a031c007173d016e00388bc809b001c491403b800e25d201bc007140100ce00388fa804f001c65f40178b1e0bdc8c288c70c8e09f4166839d0876044c1408120802b2da4003c0270076001c2ca8593004d001e02680370066005c0328595002a24840e582b9000e3f5403140078066013400a89210b2a00dc00380270572072c00b806500b615b42b3916f00c70e148a6405b85960c041688e5904a6046c2534015809a24840038015009a3a2402d82030482482202dc037009a3a245688007059615ac82a404d806e009c00381ff009a099c13683010ad615147b5404d83fe42440638447030500de06680268067005c2ca84f10566009e019839d004d00ce01b8007006605440134037809a001c01981c90c5a005c01b8a31114e2a1453e8e730de61bd4356865d0cad01360198449020500ce003802700f600dc019804d1236035c5ca40338066167437a8037000e009c0ff827d009a246c56b830b08922f8a026c0070066009c0ea82d504fa07fc2ce86f50cba1ba46eb8037002e2ed436d87090a32482c54f8255060e2af407580ce806700dc316802714ce01e4545803314b21ba46eb8063089229f2019c017006e39cc54240278196019402d81b900fe16743788621004e001c4f98065009a09640f84027888a00cc73c8027000d01fe00389a90141016e01981b3000e005c4f98bcb0dd618dc14787d1020e001a013c49f00fd00960778a2a802f005c26e803709ca009a00bc27d002e1374003802503960252012c591094a15bc65b8439233a0f7c2ce82a300b5005e0128007094a16442b7844b196e00cc81780170cc1009600384dd0b3a12942c8856f07be0094081805b196e10fc7c7405b8dd61a6401b8005047a0be42134025894a16442b783df0b3a1bac34c803707ce001465b846d070e08f42134007800e02840124007804a001c06180db073a054a003c0f9000e00941ce805b09f2037c461405b804a0e7407c80070b3a02fc0618243040213ac01a844522720a8437986ad0112001478f805b11a903e605f832b0049001e012800703663da2061c0690049016e3748dd70dd61a64080813e804b009406180ca804b02fc07c80c3006e016c0128bdf176e11640944025806e016c753802504fa110c60d410188ba2eb427a902280b7016c75386eb0c6e030c224809503663da41478ab301be42f2012c037004e00941eb853d1ec622fc769405b806e2d44080805b02223a9c37986ad006e049422c8f1f1551049601b8b3a82233a9c375860d227a043c1e781c480b700947fa8037004e030c2ca8033022214647b183d307b23a2c17281f91da619b402d8f328223030c01981b3006e3a9c37586371e2643bc533410181862acc86540c3889602fc01b801301860404012826d088e00145b080250b2a07d48894101817e03362ce827d01f2033400d40f9806e2d82066c03709b22cea061c03716a102fe081844d0352072405f4065819a044403280c30222019408089b112721f3c89d40c3811a074a032c0cd13e6049408080c3006a0334279859501f2019444182910b3a26a400386f10de61bd44ad81b309ba264436186ad0cba450c72b89ad2182)) (q (ReplayFast.packedGroup 6 0x7c38581cb204204a41a88119008a106a04ec18b1d79024e05781288123112c05c818101b202e4065408f9a0a04146a1408d81de01fc044c5a300ad00d61ac803480fb0dac01a4077879200d203ac35b0069001608e800480e70e4c002406f886e0012036c11b00090176221800480b7068c04340598b063932029c05900d9013e004815e805b004c195402b81ae032c06d80c50056009e2d18025802601fa010c0c302f20282009c01309de161c0128017004211340a24021804a111c00b848a80270094226805300260e7422380110312060c08885c5002a009c28c8545121a1b92009c025002e00840b480130a4e27cc0c1849500dd0096012805d009e016c016802100c201cc274816901de2adc07c407396b6277c55b8a4a80c3036c2748aa8804b018402e804f00b600b401084ad09e201cc0128aab02ce28aa039c9e102ce26d2012c05d004200b4027805b037e005c76a82590c3e195435481eb004a07648648b5311ba195c5b14061809e00b402d802109d613bc09b81cb02d2060c0ab82b9092a301c8ba405d80ba016c4a6405d809e008402e806109d60532030c02d009e017402d813700c101be07781c701f101860ab82b90396301c054405d80ba013c01684e9127625bc24a81c712510176010897080b700b400b837b05ce45fc0968075209215142e285c90866159c0b285d9061d013e230802d011a013c277801500b6060a027c461005a0234010804f09e2167c2a7404f80421184016808d009e13c4024800d01ce3bec068404f88c200b404682fd0b1e005c81890ab0b860b54228804f088a0ed4324909c809f00d402a804f01c1015607481910fc2408465d404f8b4a144c5cb8aa116562b4c8ed87d8805b00b400b86a4805b0e74010801700aa159c2c7804f0b0e00440b48015010e060c06a82cd0596111408781e7000a024415c8171000205f403b80ff1d8e00b4477869b050e1adc8344055896201541ce801700ba113c79880610b8a171c2a284690146024a030c01700ba113c79884b100aa0e7417d80931dc2028a02ec05d09de3b2402e84ef03550176222839d0042005c00884f10b8a171c2a2805d0c9207cc58a405d8a3200842778169002a03540138c4680b7055c8bb4055873a3ff2010c4dd0042138c0088646804300847f084e3024a060c8bb80148043139401085350c8e407400b854b137a45a2010c4e502d6407401084dd00aa02c42338ee109c6016c23081de80b704dc32382d5002e00542d28447011d0156002901d09ba00d4271818300aa377c00a802700ba3e7c35d868b23ea00142d3864705aa16340b5801700b6040202ec0050b4e191c16a858d02d6005c0a8805b889a19ac0474055804213742718647000a169c12a82d502d63b847158137014d00862718102802f112400480690306005c07781c10042015422580ca80ab00242218101002a144c2008004802f002403481830042005424b8443000a169c22580cb01d61124080832d002e03e2021c0eb01f20f9488240218042110c33340218892014c8ce84430012052400285a700d2060c09b80eb08c203bc07c81c10a7e161413b81151d0a05a2008c2d5010e01540218011002a16941ce81830a261134047401180aa02943528011196a05a40108c5f05ea09f41688bb9021e060c24a805b240630a41378ee1036614cc28783870722001409f842b215e1a6a02dc043088a015402186a5014a008462f806d11722ee417982f5010e43f2010c05500861a940438b830042113478688b88043015402186a5010e396405281f918520c042b58511088a0e742bf401180aa0b54043802118be09f406d80d700fe03ac22c86f90022032a010c0a5196a16a40b480870572093c000803f073a060c06d807f0076008407c4043814a015416a8087008647cc02d8cb5177205a40c186a500ba16a406d80cf00fe040401d80b30042047c07c405d80b62ee40c1805505aa021c02e85a3030e022202ec087014a010c112825505aa029a02dc05d002a16941ce8027010e0294021822504560184133825500aa01bc02d830103da15b4162807d0881016e223805a80df017400a839d0306125c2d28027010e0294021822504560184133825500aa0b54037830100b6015402e80a505aa0e7401380150b4a060c24b806f05a2010c702406f829209d413e80b500ca01cc844405d814a010c112826f045647cc02a82fb009e3ddc77085c31e62477c1e0844f1c0a01bc1688f370679010e02a82d5010e010c02786a5002a0e7401385a5011e111c4df920c8087029402a82d500860e7404381b3011232d40b481831ffa125406d80d700fe04042bd80b3088e001404e845704ea004402e40b381b6031430380ca8113168c2ac8147011218e4223814a8087021c16a8055073a044c013808f088e010c16280b28087021c16a8055073a044c013808f014a010c16880bb00de304a05dc39d0506073a05ac005027e04840398c3a816700141ce80270226015405282d1021e04fc09086fa80b70b5413e82d10b56378c087861300b6049c09a40a79bc6036a052c1ff073a060c0cc8014811f031438380da80ab01a42218183000a023c0ff8054811f02940478069044a0eac8518b12811f029403481830892023c17d87ed03e607fc16180a707ae05443648014814f00540c1854b0a32) (ReplayFast.packedGroup 6 0x12c740833100920e04085809901060204042800b002a474c19b8013003a0794625814f00e600041248031007e01dc69e8d61047607a400882090441013e00081d9003233cc018829313f201fc0dd8d02808f008c0208417003101060128019009e112c02088d110de01c4023800103b204ca023d02d03ce067c75a80f1044e1f42020c019009e112c0748071005900c66d5807d1b5900660128075003a008c02b806f008e36840458543045e338400a8db70746010403e8db31bd600c4526880f00e6073c6a28daf229a0062023c0230a92005405691f7008e36cc007807d1031022e1c1854a80230044045406180220182002c0e30009022600885d0810f00443f0407f89fa001203dc011124d01e600887f280eb37c4002407380222e0a038c413000901be2c5800480d71044002406980222a82033c0111555019600888b680c700440c8405f8022205202dc011146101662cf800480af1684002405580222722028c01115ad013e2078004809b0014274801b11d1010e00488e88077002443a403980222a8a00ac00509de0052013c01312ed00566de800509d2009c6d880150072024a013c0050bd2005600880050976337401c840f004a00ec6da810b002a40b40278c8d1a8604ac22680110a8e01d43f140158072009c00a403b800a103c01c8f191c3e39b46df40399b7a0e1401c84bb0092012c66e800b010203f40474039a18a0e146de4029851e13ec31d401f80220ada004cb2700660024014801116562a840bc8feb161e3ea435386b105aa375c32e8e610a3224f40088005154205e476189b709d2076c00f8a588053004c0198a6100122cac59386c51081002600280090072261401480048073001401c803b09d200445508a21107100ee01c8967002200145508a2109c6004455082d701ee18d43208059107500e6521803392ce00140198b2b005313a45968011000a13bc01c8aa102e603640144039800a13a422f8838805306fc014845e806f001413e84e903aa3e3c1ea82f521463452019c00500222c9c550847702f2008c0748191082e32ec00984e90fd201542be834f08b2144c17880511d6d00a6722828e803f45e452e4011800a007c2cf800509de0014008802901d2009400f841700b600b650383810096012466c8cdd010a003c03e836119b500ae02283fa805300140118011003e112c20b4011800a007c2088010800703740014027804e2134430402788ba115c4224021800a13bc00284e9097600145038403089a243c060801f08920644085801302c20e0c6ec804b01020214069809b1d7a008462a81cb02c2425466580f3020a33da010c0050396007c0c880970041009627180048043315401087de804713bc0024021821a35dc2118d20803b13a4002c029000a036c00e8069002601fc0778057000a03ac06b80c501962c3c358865d1d8600ea00ec02901de060c0448024800b004c002401582c236fa002c087000a02340c1400589ba021c0028015003a3d0401c903a803b008400284eb00e20d8c034816901d601d40a9841d1ad9005600a8021000a00741fe832f0041007601080691445005601080051cf23f947a084bf02160054017801c802b00140858021005a041c00a806902d2032402140218042021c09b40218042021c0ab81690306125425b86bd0c7e43bc07c402181ca021c09e8157030606040438169092a12dc35e863f01de015c02f400580ae03a4002802b025210645ff8e51020100160028087002600ac034805b02ae439403f400784f6066a002c0db00ae004c01580050202009c0038021004600cc838818503720332019c5a30ab2019405f80fb0099008e009802b00c6168c357870d00450086009809502ea008482f8036804745240118033009a3e6404f4027800a01a40ab81290056009c83840658b4601ea003c01300f2168c01580071ca100160098004805700a409b802d005204dc03480ef0202041c094802b01ca03ac83180f88053004c04380048047037c0c24011803e167c862908f063d0016008805d073a060c00280150a26019c0c640118022008c13e82cb03e601ac087839d0306001400a85130226019c104807f01b616ac36f8c250c261a1c28e851f005211240cb4029819e032c09481011f2604c409a9071005205bc0bb86ee80470e740c18005002a144c089806700de008c24b85130b561b7c032863f1f220282037c39d0306001400a84970a2611240528197154501ae002801500220e740c1903f0145008e0b681270046018a002c011073a019c0ff80ed03b60b3c298806f00d60274002406b83b614c48d885331dc201ac901406f8a6207fc1128c2904de01bc746800f1d7901ae0ff82cb050a0b3c076808100d6474c03991ac80cb43a403240638122018a045c927133a075c0ee817f09b5017e0458f8680af004c2c980a70306006c2d38056803b0074102805f0a220efc75e40a780ce03ba052c5a507ca27ac07c40a3892e144c2d286df01f23d2c07540678026112c03340a18bba03e2033c01b00ce02840ff8011059d0286033807f073a060c0a08087002240fc06d802301f1019e087807f073a060c06b845700ce0504226835d0201019e22b8011184203b40ed81d502d20e1c28c806722a23e12049c8171055024606f804c80b7112c048809300b6112c04880690252))) (q (q (ReplayFast.packedGroup 5 0x2c447805500322002005c0170016001e00b8005000e009c009801d143e219c596805103ae037412c8028800f0014003801d12dd001e00e800d000e008406e801e80430014415401f803e0014003802d05aa0084002846e805b00542bd826b0b6a0964386870f100218dc36080dd05160a3c2ae912e803f001c00a857b000a007c16a801d00f6017c06e8624803f0074002807b000e007c02d805f01ba0086147863d0d163fb4084401f802a001413b81d921860182003c005002e00745964005802e12b400280070b46007c01089d71ddd008600b8005004200244694021802e00140348007002a007c010802d0a26290c59881d500a6480c16a825504d500b600f81bf016d007e00b800512cd001e002801700262cd2002c02d00260374419802d01ba001c2568005017a3d5435b8868800b00bc002802d01ba001c0df844b04fa00548bb8829105e07547c782d5003d00be01680df01ba1f5a002c02d01be001444e8013000a294c00a8007037e00142258a49016e45dc7248a4f003600f4522402d800e008c01540078fde004c4bb80050046037400a857b092a011482c86890d061ae43618dd70972132426581c3006a468c00385b4804300540ec82d722a6392c387855d0cc9007e087806d054e115c34f87130b7100660b98002802f004401040158a32008c1c18ca90a950016148800c80030014000401180b20002006c01f0001002e00a801700220034005820901d2007401181cb003200ec4bb85a3005e05cc016803104260844899403180020164665402f90fa42540228ec506bd00b60b9830d025e195200cc209003a072c0118011001a002c0748259003242540b98f531d8500666548cc2802b0044006800b01d2018c00e8019005a08240ad8014805b08240e581b91961006610481cb00f22fec6589095030a267200ac0630412072c5fe8cb1010e145c83840118046000400f80150fde002c00e8010802b00cc3ec4011805620aa006c00b00d200343f780230056007402f400d801601a4104800d0046007403d808921b5003600581b900460a3c31e868b00d200e41f0900b06be011400e8064801700944378133002600743f490210b4602aa000c02500460004037804b0092020c006800b03c209f4157400192aa0094000400f82f6000a000c0191d360044000802f003a004c00c8381002a3a1c7408e0d001a003c0f180232082020c040808500e623ac1b0804f03ba357c03e8d5c802300040168010805f0074743802f1c1e39da016c0232189004600e8019089a0e143f780191d0200b461c8d01020a3502000c0410032011c0358063004a423481684bb1952) (ReplayFast.packedGroup 3 0xd44074800d0012011400b800901be001a006c001004a2372005c0010016009448a400b8002002c01288628017005c0218019000b00040128066800300140008060800f00446724001802e00040028013003a002c003800d002a2cb40078be2802b005c2bd8015003e2cac0bd8c2d0099007e09786a916a20b6400d400d802e001c005801d00260004002890b0086246c56688f6800f005c00e800d0002001c002844b2042005c021805d006e2d745598916801700740104001802e0004009801d02460024002801910cd000600b81230012037c86780150af61c342da84c5001a0b540004007802e001c002801d0086)) (q (ReplayFast.packedGroup 1 0x4c000882d000e006c06e8003000e0014000802b025e25dc354844b05b2267a001c007000a0004431800302f6112c5ee4009802e2cba003c0170016) (ReplayFast.packedGroup 0 0x46007401280010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26454 : (runProg 6 (evenMask 217) (s26454,get4 s26454 0) p26454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h93 h102 h107 h110 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s26454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4778 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1060 93),(R Z5283 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2177,(R Z6219 u44 44),Z2177,Z2177⟩,Z3437⟩,⟨⟨(R u71 Z320 71),(R Z4919 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6978 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3696⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5030,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1604,(R Z5673 u107 107),Z1604,Z1604⟩,⟨Z2745,(R Z7249 u28 28),Z2745,Z2745⟩,Z3876⟩,⟨⟨Z782,(R Z5153 u84 84),Z782,Z782⟩,⟨(R u68 Z1862 68),Z5766,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z3032 57),(R Z7589 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4847 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u7 Z344 7),(R Z4957 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,(R (R Z5598 u38 38) u102 102),Z1374,Z1374⟩,⟨(R u121 Z2541 121),(R Z7049 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨Z1659,Z5697,Z1659,Z1659⟩,⟨Z2842,(R Z7316 u44 44),Z2842,Z2842⟩,(R (R (R Z4007 u38 38) u76 76) u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5174 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z5789 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7693 u28 28) u44 44),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R (R Z4552 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4867 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5453,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z6905,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R u1 Z398 1),(R (R Z4991 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5625,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z2602 116),Z7083,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3787⟩,⟨⟨(R u110 Z687 110),(R Z5095 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1720,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1720,Z1720⟩,⟨Z2877,(R Z7445 u28 28),Z2877,Z2877⟩,Z4095⟩,⟨⟨(R u26 Z882 26),Z5235,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2021 71),(R Z5813 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3257,(R (R Z7763 u28 28) u44 44),Z3257,Z3257⟩,Z4659⟩⟩,⟨⟨⟨Z247,(R Z4888 u76 76),Z247,Z247⟩,⟨(R Z1206 u56 56),Z5472,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2430,Z6940,Z2430,Z2430⟩,Z3632⟩,⟨⟨(R u26 Z460 26),(R (R Z5010 u38 38) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1580 93),(R (R Z5653 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2695 116),(R Z7134 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3835⟩,⟨⟨(R u71 Z742 71),(R Z5130 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u67 67),(R (R Z5742 u38 38) u102 102),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7526 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4248⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5263 u38 38) u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2086 57),Z5841,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4804 u76 76) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨Z2207,Z6415,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R (R Z4926 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5497,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u110 Z2484 110),Z6986,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3712⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),Z5035,(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5680,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2764,(R Z7254 u28 28),Z2764,Z2764⟩,Z3880⟩,⟨⟨Z800,(R (R Z5158 u84 84) u107 107),Z800,Z800⟩,⟨(R Z1893 u38 38),Z5770,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3046 121),(R (R Z7593 u28 28) u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5312,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2318 u46 46),Z6888,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3531⟩,⟨⟨(R u71 Z364 71),Z4962,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R (R Z5602 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u121 Z2551 121),Z7061,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩,⟨⟨Z657,(R (R (R Z5062 u38 38) u84 84) u102 102),Z657,Z657⟩,⟨(R u1 Z1674 1),(R (R Z5709 u38 38) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2850 u56 56),(R Z7359 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5181 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z5794 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),(R Z7727 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4575⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z4872 u76 76) u107 107),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5457 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6920,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3606⟩,⟨⟨(R u65 Z421 65),Z4995,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1490 93),Z5630,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2634 u52 52),Z7089,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨(R u7 Z710 7),(R Z5100 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u38 38),(R (R Z5727 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7475 u44 44),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2035,Z5821,Z2035,Z2035⟩,⟨(R (R Z3261 u125 125) u128 128),Z7831,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4688⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4900 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u120 Z1217 120),(R Z5476 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2443,Z6947,Z2443,Z2443⟩,Z3644⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5015,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1584,(R (R Z5657 u38 38) u102 102),Z1584,Z1584⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7163 u44 44),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3858⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R (R Z5748 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u121 Z2961 121),Z7536,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4331⟩,⟨⟨Z971,Z5269,Z971,Z971⟩,⟨(R u121 Z2117 121),Z5848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3376,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4829 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z2282,(R Z6435 u44 44),Z2282,Z2282⟩,Z3456⟩,⟨⟨(R u71 Z332 71),Z4932,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z5505,Z1341,Z1341⟩,⟨(R Z2505 u128 128),Z7003,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3718⟩,⟨⟨(R Z620 u29 29),Z5040,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,Z5685,Z1638,Z1638⟩,⟨(R (R Z2770 u118 118) u125 125),Z7293,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3884⟩,⟨⟨(R Z807 u76 76),(R (R Z5164 u84 84) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1911,Z5775,Z1911,Z1911⟩,⟨(R u121 Z3059 121),(R Z7614 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4527 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1132 7),Z5437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z2323 110),Z6892,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3548⟩,⟨⟨(R u71 Z368 71),(R Z4982 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R (R Z5607 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2570,Z7068,Z2570,Z2570⟩,Z3764⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5066 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5713 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2854 120),Z7405,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4047 u76 76)⟩,⟨⟨Z859,(R Z5189 u84 84),Z859,Z859⟩,⟨(R u7 Z1997 7),(R Z5800 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7743 u28 28),Z3231,Z3231⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4877 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5462 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u65 Z428 65),Z5001,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5637,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 Z2644 116),(R Z7097 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3820⟩,⟨⟨(R u7 Z720 7),(R Z5119 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u102 102),(R (R Z5732 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2940 57),Z7498,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4163 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5250,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2055 u56 56),Z5826,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3321,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z294,(R Z4909 u84 84),Z294,Z294⟩,⟨(R u120 Z1228 120),Z5481,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2451,(R Z6955 u44 44),Z2451,Z2451⟩,Z3661⟩,⟨⟨Z500,Z5020,Z500,Z500⟩,⟨Z1589,(R (R Z5662 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7189,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3862⟩,⟨⟨Z768,(R (R (R Z5143 u38 38) u84 84) u102 102),Z768,Z768⟩,⟨(R u116 Z1847 116),(R Z5754 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3018,(R Z7553 u44 44),Z3018,Z3018⟩,Z4347⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5273,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R Z2131 u107 107),Z5856,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3384,(R (R Z4758 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4836 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),Z5297,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6639 u44 44),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3475⟩,⟨⟨(R u7 Z337 7),Z4953,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5589 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2515 57),Z7024,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩,⟨⟨(R u93 Z631 93),Z5045,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5689,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2825,Z7300,Z2825,Z2825⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z811,(R Z5168 u84 84),Z811,Z811⟩,⟨(R Z1921 u102 102),Z5781,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7646 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4545 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4862 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5447,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,Z6896,Z2332,Z2332⟩,Z3566⟩,⟨⟨(R u1 Z389 1),Z4986,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5617 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7077,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3780⟩,⟨⟨Z680,(R Z5072 u84 84),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2860 120),(R Z7413 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R u26 Z875 26),(R Z5213 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2013 71),(R Z5805 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3235 u64 64),(R Z7751 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4627⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4883 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨Z2407,Z6934,Z2407,Z2407⟩,Z3617⟩,⟨⟨(R u26 Z452 26),(R (R Z5005 u38 38) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1574 u29 29),Z5643,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2649 116),(R Z7129 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3824⟩,⟨⟨(R u71 Z733 71),(R Z5125 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,(R (R Z5737 u38 38) u102 102),Z1768,Z1768⟩,⟨(R u57 Z2944 57),(R Z7518 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4219 u107 107)⟩,⟨⟨Z926,(R (R (R Z5259 u38 38) u102 102) u107 107),Z926,Z926⟩,⟨(R u120 Z2075 120),Z5834,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3327,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4913 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5486,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2463,(R Z6972 u28 28),Z2463,Z2463⟩,Z3670⟩,⟨⟨Z519,(R Z5025 u107 107),Z519,Z519⟩,⟨(R u93 Z1594 93),Z5667,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2732,Z7212,Z2732,Z2732⟩,Z3868⟩,⟨⟨Z774,(R (R Z5148 u84 84) u107 107),Z774,Z774⟩,⟨(R u68 Z1857 68),(R Z5760 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z3022 57),Z7565,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨(R u93 Z1051 93),(R Z5278 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5871,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3425,(R (R (R Z4773 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4783 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1064 93),(R Z5284 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2186 u122 122),(R Z6279 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3441⟩,⟨⟨(R u71 Z321 71),(R Z4920 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5493,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6979,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5031,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1606,(R Z5675 u107 107),Z1606,Z1606⟩,⟨Z2757,(R Z7250 u28 28),Z2757,Z2757⟩,Z3877⟩,⟨⟨Z787,(R Z5155 u84 84),Z787,Z787⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5767,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4467⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4958,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1376,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1376,Z1376⟩,⟨(R u121 Z2542 121),Z7054,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨Z652,Z5056,Z652,Z652⟩,⟨(R u1 Z1663 1),Z5700,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2843,(R Z7322 u28 28),Z2843,Z2843⟩,(R (R (R Z4008 u38 38) u76 76) u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z5176 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z5790 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4868 u76 76) u107 107),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5454 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6907 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3574⟩,⟨⟨(R u1 Z402 1),Z4992,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1484 93),Z5626,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7084,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3789⟩,⟨⟨(R u110 Z693 110),(R Z5096 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1726,(R (R (R Z5724 u38 38) u102 102) u107 107),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7448 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4107⟩,⟨⟨(R u26 Z884 26),(R (R Z5236 u38 38) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2022 71),(R Z5816 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7765 u28 28) u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4667⟩⟩,⟨⟨⟨Z268,(R Z4889 u76 76),Z268,Z268⟩,⟨(R Z1207 u56 56),(R Z5473 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2435,Z6941,Z2435,Z2435⟩,Z3635⟩,⟨⟨Z484,(R (R Z5011 u38 38) u102 102),Z484,Z484⟩,⟨(R u93 Z1581 93),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7141 u44 44),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3837⟩,⟨⟨(R u71 Z745 71),(R Z5131 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5743 u38 38) u102 102),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2955 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4319⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5264 u38 38) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z5842,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4805 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z5288,Z1077,Z1077⟩,⟨(R Z2210 u44 44),Z6419,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3451⟩,⟨⟨(R u71 Z326 71),Z4927,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5498,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u110 Z2493 110),(R Z6988 u44 44),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3713⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z5036,(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5681,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7268 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3881⟩,⟨⟨Z804,(R (R Z5160 u84 84) u107 107),Z804,Z804⟩,⟨(R Z1894 u38 38),Z5772,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4515 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5432 u38 38) u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2319 u46 46),Z6889,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3545⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4964,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1389,(R (R Z5603 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2556,Z7063,Z2556,Z2556⟩,Z3760⟩,⟨⟨Z663,(R Z5063 u84 84),Z663,Z663⟩,⟨(R u65 Z1689 65),(R (R Z5710 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2851,Z7364,Z2851,Z2851⟩,(R Z4023 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5182 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z5795 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7733 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,Z4583⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4874 u76 76) u107 107),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5458 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6922 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3610⟩,⟨⟨(R u65 Z422 65),Z4996,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5632,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2635 u52 52),(R Z7091 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨(R u7 Z713 7),(R Z5115 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R (R Z5728 u38 38) u102 102),Z1746,Z1746⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7479 u44 44),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5245,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2052 u38 38),Z5822,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3263 u125 125),(R Z7833 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4691⟩⟩,⟨⟨⟨Z285,(R Z4903 u76 76),Z285,Z285⟩,⟨Z1222,(R Z5477 u107 107),Z1222,Z1222⟩,⟨(R Z2448 u107 107),(R Z6949 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3645⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5016,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,(R (R Z5658 u38 38) u102 102),Z1585,Z1585⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7167 u44 44),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3859⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R (R Z5749 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u121 Z2962 121),(R Z7542 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4335 u107 107)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5270,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5849,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378,(R (R Z4751 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4830 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,Z5293,Z1089,Z1089⟩,⟨Z2285,Z6447,Z2285,Z2285⟩,Z3458⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4933,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1358,Z5508,Z1358,Z1358⟩,⟨Z2507,(R Z7018 u44 44),Z2507,Z2507⟩,Z3719⟩,⟨⟨Z621,Z5041,Z621,Z621⟩,⟨Z1640,Z5686,Z1640,Z1640⟩,⟨(R u62 Z2777 62),Z7294,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩,⟨⟨Z808,(R Z5165 u84 84),Z808,Z808⟩,⟨Z1914,Z5777,Z1914,Z1914⟩,⟨(R Z3069 u107 107),(R Z7623 u44 44),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4531 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5441,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z2325 110),Z6893,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3550⟩,⟨⟨(R u71 Z369 71),Z4983,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,Z5613,Z1393,Z1393⟩,⟨Z2579,(R Z7072 u28 28),Z2579,Z2579⟩,Z3775⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5068 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5715 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2855 120),(R Z7407 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4063⟩,⟨⟨Z864,(R Z5192 u84 84),Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z5801 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3232 u64 64),(R (R Z7744 u28 28) u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4879 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5463 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2402,Z6927,Z2402,Z2402⟩,Z3614⟩,⟨⟨(R u65 Z431 65),(R (R Z5002 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5639,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u116 Z2645 116),(R Z7103 u44 44),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3821⟩,⟨⟨(R u7 Z722 7),(R Z5120 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),(R (R Z5733 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2941 57),(R Z7502 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4167 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5251,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 Z2062 120),Z5827,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3323,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),Z5482,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2452 u107 107),Z6958,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3663⟩,⟨⟨Z503,(R Z5021 u107 107),Z503,Z503⟩,⟨(R u93 Z1590 93),Z5664,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2719,(R Z7205 u28 28),Z2719,Z2719⟩,Z3863⟩,⟨⟨Z770,(R (R (R Z5144 u38 38) u84 84) u102 102),Z770,Z770⟩,⟨(R u116 Z1852 116),(R Z5755 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3019 57),(R Z7557 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4367⟩,⟨⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,Z3385,(R (R Z4761 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),Z5299,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6659 u44 44),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3501⟩,⟨⟨(R u7 Z338 7),Z4954,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z5590,Z1369,Z1369⟩,⟨(R u57 Z2518 57),Z7026,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨(R u93 Z635 93),Z5046,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5691,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2836,Z7301,Z2836,Z2836⟩,(R Z3983 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5170 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u102 102),Z5784,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7647 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4863 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5449,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,(R Z6897 u44 44),Z2334,Z2334⟩,Z3568⟩,⟨⟨(R u1 Z392 1),Z4987,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5618 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2585 u58 58),(R Z7078 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3782⟩,⟨⟨(R u110 Z682 110),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u65 Z1704 65),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2862,(R Z7424 u28 28),Z2862,Z2862⟩,Z4083⟩,⟨⟨Z877,Z5215,Z877,Z877⟩,⟨(R u71 Z2016 71),(R Z5806 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3254,(R (R Z7755 u28 28) u44 44),Z3254,Z3254⟩,Z4643⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5468,Z1203,Z1203⟩,⟨Z2409,(R Z6936 u28 28),Z2409,Z2409⟩,Z3618⟩,⟨⟨Z453,(R (R Z5006 u38 38) u102 102),Z453,Z453⟩,⟨(R Z1577 u29 29),Z5648,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2665,(R Z7130 u28 28),Z2665,Z2665⟩,Z3825⟩,⟨⟨(R u71 Z736 71),(R Z5126 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R (R Z5738 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u57 Z2945 57),(R Z7522 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4227⟩,⟨⟨Z938,(R (R Z5260 u38 38) u102 102),Z938,Z938⟩,⟨(R u120 Z2076 120),Z5837,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3331,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4914 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5487,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6973,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5027 u107 107),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u93 Z1595 93),Z5668,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2740,(R Z7217 u28 28),Z2740,Z2740⟩,Z3873⟩,⟨⟨Z777,(R Z5149 u84 84),Z777,Z777⟩,⟨(R u116 Z1858 116),Z5761,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3029 57),(R Z7568 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4431⟩,⟨⟨(R u93 Z1054 93),(R Z5279 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6111,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3427,(R Z4774 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4801 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1067 93),Z5285,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2202,Z6299,Z2202,Z2202⟩,Z3443⟩,⟨⟨(R u71 Z322 71),Z4922,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5494,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u110 Z2481 110),Z6981,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3708⟩,⟨⟨Z547,Z5032,Z547,Z547⟩,⟨Z1614,(R Z5676 u107 107),Z1614,Z1614⟩,⟨Z2758,(R Z7252 u28 28),Z2758,Z2758⟩,Z3878⟩,⟨⟨Z794,(R Z5156 u84 84),Z794,Z794⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5768,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4481⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5308,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2313,Z6886,Z2313,Z2313⟩,Z3519⟩,⟨⟨(R u71 Z362 71),Z4959,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R (R Z5600 u38 38) u102 102),Z1379,Z1379⟩,⟨(R u121 Z2544 121),(R Z7058 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩,⟨⟨Z653,(R Z5058 u84 84),Z653,Z653⟩,⟨(R u1 Z1666 1),Z5703,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2848 u56 56),Z7337,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5177 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z5791 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7714 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4559⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4869 u76 76) u107 107),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1163 71),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6918,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3575⟩,⟨⟨(R u65 Z415 65),(R Z4993 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1485 93),Z5627,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2613,(R Z7085 u28 28),Z2613,Z2613⟩,Z3801⟩,⟨⟨(R Z699 u94 94),(R Z5097 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1732,(R (R Z5725 u38 38) u102 102),Z1732,Z1732⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7449 u28 28) u44 44),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4115⟩,⟨⟨Z897,Z5239,Z897,Z897⟩,⟨(R u71 Z2023 71),Z5817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7791 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4671⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4890 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1210,(R Z5474 u107 107),Z1210,Z1210⟩,⟨Z2437,(R Z6942 u44 44),Z2437,Z2437⟩,Z3641⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5012 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),(R (R Z5655 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7148 u44 44),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3840⟩,⟨⟨(R u71 Z746 71),(R Z5136 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5745 u38 38) u102 102),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u121 Z2956 121),(R Z7528 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4323⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5266 u38 38) u102 102),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z5843,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372,(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4807 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨(R Z2212 u44 44),Z6423,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3452⟩,⟨⟨(R u71 Z330 71),Z4929,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5502,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u110 Z2495 110),(R Z6996 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3715⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z5037,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5682,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7274 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3882⟩,⟨⟨(R Z805 u76 76),(R (R Z5161 u84 84) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,Z5773,Z1897,Z1897⟩,⟨(R u121 Z3055 121),(R Z7596 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4519 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5434 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2320 u46 46),Z6890,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3546⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4979,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1390,(R (R Z5604 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2560,(R Z7064 u44 44),Z2560,Z2560⟩,Z3762⟩,⟨⟨(R Z673 u30 30),(R (R Z5064 u84 84) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5711 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2852 120),(R Z7401 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4025 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5186 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z5796 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,(R Z7734 u28 28),Z3211,Z3211⟩,Z4587⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4875 u76 76) u107 107),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5459 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6924,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3611⟩,⟨⟨(R u65 Z424 65),Z4998,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5634,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2637 u52 52),Z7092,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3808⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R (R Z5730 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u57 Z2938 57),(R Z7483 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4143 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5246,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5823,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3318,(R Z7837 u44 44),Z3318,Z3318⟩,Z4719⟩⟩,⟨⟨⟨Z287,(R Z4904 u84 84),Z287,Z287⟩,⟨(R u120 Z1223 120),(R Z5479 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2449 u107 107),Z6952,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3649⟩,⟨⟨(R Z491 u90 90),Z5017,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1586,(R (R Z5659 u38 38) u102 102),Z1586,Z1586⟩,⟨(R u116 Z2706 116),Z7175,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3860⟩,⟨⟨Z758,(R (R (R Z5141 u38 38) u84 84) u102 102),Z758,Z758⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R Z5752 u38 38) u102 102),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R u121 Z2963 121),(R Z7548 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4339⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5271,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380,(R (R Z4755 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4832 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1092,Z5294,Z1092,Z1092⟩,⟨(R Z2289 u107 107),(R Z6587 u44 44),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3470⟩,⟨⟨Z334,Z4935,Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R Z5587 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),Z7019,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨(R Z625 u29 29),Z5042,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,Z5687,Z1649,Z1649⟩,⟨(R u62 Z2781 62),(R Z7297 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩,⟨⟨(R Z809 u76 76),(R Z5166 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1919 u102 102),Z5778,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩,(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4859 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R Z5443 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z2326 110),Z6894,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3563⟩,⟨⟨(R u71 Z370 71),Z4984,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨(R (R Z2581 u52 52) u58 58),Z7074,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3776⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5069 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5716 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2856 120),Z7408,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4071⟩,⟨⟨(R u26 Z866 26),(R (R Z5211 u38 38) u102 102),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2010 71),(R Z5802 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3233 u64 64),(R Z7749 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5465,Z1182,Z1182⟩,⟨Z2403,(R Z6928 u44 44),Z2403,Z2403⟩,Z3615⟩,⟨⟨Z440,(R (R (R Z5003 u38 38) u102 102) u107 107),Z440,Z440⟩,⟨Z1553,Z5641,Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z7107,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3822⟩,⟨⟨(R u7 Z723 7),(R Z5121 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u102 102),(R (R Z5734 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2942 57),(R Z7508 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4187 u84 84)⟩,⟨⟨Z919,Z5257,Z919,Z919⟩,⟨(R u120 Z2064 120),Z5830,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3325,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4911 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,Z5483,Z1235,Z1235⟩,⟨(R Z2453 u107 107),(R Z6961 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3665⟩,⟨⟨Z514,(R Z5022 u107 107),Z514,Z514⟩,⟨(R u93 Z1591 93),Z5665,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2722,Z7206,Z2722,Z2722⟩,Z3864⟩,⟨⟨Z771,(R (R (R Z5146 u38 38) u84 84) u102 102),Z771,Z771⟩,⟨(R u68 Z1853 68),(R Z5757 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z3020 57),Z7560,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4423⟩,⟨⟨(R Z1044 u29 29),Z5276,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5859,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3386,(R (R Z4762 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4842 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1101 u30 30),Z5301,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6691 u44 44),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3505⟩,⟨⟨(R u7 Z342 7),(R (R Z4955 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,Z5591,Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z7027 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩,⟨⟨(R u93 Z641 93),Z5050,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1657 u128 128),Z5692,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2839,Z7302,Z2839,Z2839⟩,(R Z3991 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5172 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z5785,Z1923,Z1923⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7649 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4548 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5450,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3569⟩,⟨⟨(R u1 Z395 1),Z4989,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5619 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7079,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3783⟩,⟨⟨Z683,(R Z5092 u84 84),Z683,Z683⟩,⟨Z1706,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1706,Z1706⟩,⟨Z2865,(R Z7434 u28 28),Z2865,Z2865⟩,(R Z4087 u107 107)⟩,⟨⟨(R u26 Z878 26),Z5216,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u71 Z2018 71),(R Z5807 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3255,(R (R Z7759 u28 28) u44 44),Z3255,Z3255⟩,Z4647⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4885 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1204 u56 56),Z5469,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2413,Z6938,Z2413,Z2413⟩,Z3619⟩,⟨⟨(R u26 Z456 26),(R (R Z5007 u38 38) u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1578,Z5649,Z1578,Z1578⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7132 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3830⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R (R Z5739 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7523 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4231⟩,⟨⟨Z940,(R (R Z5261 u38 38) u102 102),Z940,Z940⟩,⟨(R Z2078 u102 102),Z5838,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3333,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4915 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5488,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6976,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5028 u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1597,Z5670,Z1597,Z1597⟩,⟨Z2741,(R Z7223 u44 44),Z2741,Z2741⟩,Z3874⟩,⟨⟨Z778,(R Z5150 u84 84),Z778,Z778⟩,⟨(R u68 Z1859 68),Z5762,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z3030 57),(R Z7578 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4435 u107 107)⟩,⟨⟨Z1056,(R Z5280 u107 107),Z1056,Z1056⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6115,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3433,(R Z4776 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,Z5286,Z1072,Z1072⟩,⟨Z2204,(R Z6363 u28 28),Z2204,Z2204⟩,Z3445⟩,⟨⟨(R u71 Z324 71),Z4925,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u26 Z1296 26),Z5495,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u110 Z2482 110),(R Z6982 u28 28),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3710⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5034,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5679 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R (R Z7253 u28 28) u44 44),Z2761,Z2761⟩,Z3879⟩,⟨⟨Z798,(R (R Z5157 u84 84) u107 107),Z798,Z798⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨(R u121 Z3045 121),(R Z7592 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4483⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1125 u118 118),Z5309,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2316 u46 46),Z6887,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3528⟩,⟨⟨(R u71 Z363 71),Z4960,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R (R Z5601 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u121 Z2550 121),Z7060,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩,⟨⟨Z654,(R Z5060 u84 84),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2849 u56 56),Z7347,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5179 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),(R Z5792 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7723 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4567⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4870 u76 76) u107 107),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5456 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6919,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3579⟩,⟨⟨(R u65 Z418 65),Z4994,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1487 93),Z5628,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2632,Z7086,Z2632,Z2632⟩,Z3803⟩,⟨⟨(R u7 Z707 7),(R Z5098 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u38 38),(R (R Z5726 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2914 120),(R Z7470 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4119⟩,⟨⟨Z909,Z5240,Z909,Z909⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R (R Z3260 u125 125) u128 128),Z7816,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4679⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4893 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1212 120),(R Z5475 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2441,Z6946,Z2441,Z2441⟩,Z3642⟩,⟨⟨(R Z488 u76 76),Z5013,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5656 u38 38) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u116 Z2700 116),(R Z7154 u44 44),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3854⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5746 u38 38) u102 102),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2957 121),Z7534,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨(R Z969 u67 67),(R (R Z5267 u38 38) u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2115 121),Z5845,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5291,Z1082,Z1082⟩,⟨Z2280,Z6431,Z2280,Z2280⟩,Z3454⟩,⟨⟨(R u71 Z331 71),Z4931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5504,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2498,(R (R Z6997 u28 28) u44 44),Z2498,Z2498⟩,Z3716⟩,⟨⟨Z599,Z5038,Z599,Z599⟩,⟨Z1637,Z5683,Z1637,Z1637⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7287 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R Z806 u76 76),(R (R Z5163 u84 84) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1909,Z5774,Z1909,Z1909⟩,⟨(R u121 Z3057 121),(R Z7608 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,Z5435,Z1129,Z1129⟩,⟨Z2321,(R Z6891 u28 28),Z2321,Z2321⟩,Z3547⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4980 u38 38) u102 102),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1391,(R (R Z5606 u38 38) u102 102),Z1391,Z1391⟩,⟨Z2567,Z7067,Z2567,Z2567⟩,Z3763⟩,⟨⟨(R Z674 u46 46),(R Z5065 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5712 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2853 120),Z7402,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5188 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z5798 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3228,(R (R Z7737 u28 28) u44 44),Z3228,Z3228⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4876 u76 76),Z194,Z194⟩,⟨(R u71 Z1172 71),(R (R Z5460 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6925,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3612⟩,⟨⟨(R u65 Z427 65),Z5000,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5636,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u116 Z2640 116),Z7094,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3809⟩,⟨⟨(R u7 Z716 7),(R Z5117 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5731 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5247 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5824,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3319,Z7847,Z3319,Z3319⟩,(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨Z290,(R Z4908 u84 84),Z290,Z290⟩,⟨(R u120 Z1224 120),(R Z5480 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2450 u107 107),Z6953,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3658⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5019,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1588,(R (R Z5661 u38 38) u102 102),Z1588,Z1588⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7178 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3861⟩,⟨⟨Z761,(R (R (R Z5142 u38 38) u84 84) u102 102),Z761,Z761⟩,⟨Z1846,(R Z5753 u107 107),Z1846,Z1846⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7549,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4343⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z5272,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382,(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4834 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5296,Z1095,Z1095⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6615 u44 44),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3472⟩,⟨⟨(R u7 Z336 7),Z4936,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z5588,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),Z7022,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R u93 Z628 93),Z5043,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5688,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u62 Z2790 62),Z7299,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3975 u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z5167 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1920 u102 102),Z5779,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7639 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4539 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4860 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5446,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z2330 110),Z6895,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3564⟩,⟨⟨Z387,Z4985,Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5616,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7075,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3778⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5071 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2859 120),Z7410,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4077 u38 38) u102 102)⟩,⟨⟨(R u26 Z873 26),Z5212,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2012 71),(R Z5803 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3234 u64 64),(R (R Z7750 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,Z5466,Z1184,Z1184⟩,⟨Z2404,Z6931,Z2404,Z2404⟩,Z3616⟩,⟨⟨(R u26 Z450 26),(R (R Z5004 u38 38) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1560,Z5642,Z1560,Z1560⟩,⟨(R u116 Z2647 116),(R Z7124 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z5123 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1767,(R (R Z5736 u38 38) u102 102),Z1767,Z1767⟩,⟨(R u57 Z2943 57),(R Z7512 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4211 u38 38) u102 102)⟩,⟨⟨Z922,(R (R Z5258 u38 38) u102 102),Z922,Z922⟩,⟨(R u120 Z2073 120),Z5833,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3326,(R (R (R Z4740 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4912 u84 84) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5484,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2454,Z6968,Z2454,Z2454⟩,Z3668⟩,⟨⟨Z515,(R Z5023 u107 107),Z515,Z515⟩,⟨(R u93 Z1592 93),Z5666,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2731,(R Z7211 u44 44),Z2731,Z2731⟩,Z3866⟩,⟨⟨Z772,(R (R (R Z5147 u38 38) u84 84) u102 102),Z772,Z772⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5759 u107 107),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u57 Z3021 57),(R Z7561 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4425 u38 38) u102 102)⟩,⟨⟨Z1046,(R Z5277 u107 107),Z1046,Z1046⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5862,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3388,(R (R Z4767 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4845 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5302,Z1103,Z1103⟩,⟨(R Z2294 u76 76),(R Z6699 u44 44),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3509⟩,⟨⟨(R u7 Z343 7),Z4956,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,Z5596,Z1373,Z1373⟩,⟨(R u121 Z2538 121),Z7035,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩,⟨⟨(R u93 Z644 93),Z5052,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5696,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2840,(R Z7303 u44 44),Z2840,Z2840⟩,(R Z3999 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5173 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u116 Z3117 116),(R Z7692 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4551 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5452,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2339,Z6900,Z2339,Z2339⟩,Z3570⟩,⟨⟨(R u1 Z396 1),Z4990,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5621 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u116 Z2590 116),Z7081,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3786⟩,⟨⟨(R u110 Z685 110),(R Z5094 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1712,(R (R (R Z5721 u38 38) u102 102) u107 107),Z1712,Z1712⟩,⟨Z2866,(R Z7440 u44 44),Z2866,Z2866⟩,Z4091⟩,⟨⟨(R u26 Z879 26),Z5220,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2019 71),(R Z5812 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3256,(R Z7760 u28 28),Z3256,Z3256⟩,Z4651⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u56 56),Z5471,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2423,Z6939,Z2423,Z2423⟩,Z3620⟩,⟨⟨(R u26 Z459 26),(R (R Z5008 u38 38) u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1579 u29 29),Z5652,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2694 116),(R (R Z7133 u28 28) u44 44),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3833⟩,⟨⟨(R u71 Z740 71),(R Z5128 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5741 u38 38) u102 102),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u57 Z2947 57),(R Z7524 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4239⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5262 u38 38) u102 102),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,Z3337,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4917 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6977,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3692⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5029,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1598,(R Z5672 u107 107),Z1598,Z1598⟩,⟨Z2744,(R Z7244 u44 44),Z2744,Z2744⟩,Z3875⟩,⟨⟨Z779,(R Z5152 u84 84),Z779,Z779⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5764,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u57 Z3031 57),(R Z7588 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4439⟩,⟨⟨(R u93 Z1058 93),(R Z5281 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u110 Z2175 110),(R Z6155 u44 44),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3434,(R Z4777 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26454 ok26454)
