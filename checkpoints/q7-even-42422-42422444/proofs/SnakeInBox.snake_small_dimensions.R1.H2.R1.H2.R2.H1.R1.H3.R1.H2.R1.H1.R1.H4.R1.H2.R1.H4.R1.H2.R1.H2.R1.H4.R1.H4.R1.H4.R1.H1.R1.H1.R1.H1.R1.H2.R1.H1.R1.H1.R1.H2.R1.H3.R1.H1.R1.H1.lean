import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 864776894657495068) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 109964048269376) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 122056528871456) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 864776899690758172) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 125351036895272) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 8634058127770183745620) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 936845490522816560) (lf 1007699) (lf 1007699))) (node (node (lf 10268893331) (lf 136347495350283) (lf 10268893331) (lf 10268893331)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 8120770585) (lf 134705745002600) (lf 8120770585) (lf 8120770585)) (lf 3293443)) (node (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1116994970222805046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589553824) (lf 82472767504396) (lf 140752589553824) (lf 140752589553824)) (lf 3522861))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 102265050841116) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410416455883) (lf 126456722931776) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609034) (lf 114360350015526) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918828892453707914) (lf 116557292929064) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11215908654132681342992) (lf 954875276826345512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 123159932829786) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958517) (lf 855785095679164458) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 123151745204276) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060489179290) (lf 8781280757807751200776) (lf 122060489179290) (lf 122060489179290)) (lf 3293453)) (node (node (lf 123708011454623) (lf 94568200896536) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 981901273039798326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 738675010679554060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265060642828) (lf 8265096193911231774748) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 42336231399437) (lf 119860189937736) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 6272613645666841002010) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 102263909990452) (lf 1433759) (lf 1433759)) (node (lf 169332575739954) (lf 1035951066443415592) (lf 169332575739954) (lf 169332575739954)) (node (lf 14295916739) (lf 136354475212896) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 1071964475802632260) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539877081226) (lf 1008922873824018516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 1008916274136809524) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 765702105733611528) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244315)) (node (node (lf 15235063971) (lf 8412616101106624823320) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 1035953265466703926) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 11007082518) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 900803497418096664) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 94561490010152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 1044936278955327514) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570256915) (lf 112155286749195) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 1116987273641377836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14161600663) (lf 765688910721662988) (lf 14161600663) (lf 14161600663)) (node (lf 17181819070) (lf 8560226107782356140102) (lf 17181819070) (lf 17181819070))) (node (node (lf 1302559) (lf 14630871130) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 14630469684) (lf 13624713411) (lf 13624713411)) (node (lf 1827023) (lf 7231916385199915925512) (lf 1827023) (lf 1827023)) (lf 3260711)) (node (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 116560715481146) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 12349292570) (lf 131407143526599) (lf 131407143526599)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 8043735284817523802176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108608659657) (lf 1507492) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 136347495350312) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 8486511196778003169364) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 891820489365307460) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 12482723851) (lf 18143619768329) (lf 18143619768329)) (node (lf 12684992669) (lf 8634085127377715462188) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 127555697860712) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 14966841503) (lf 15704612970) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 918844280247222326) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 91268860657676) (lf 7181492323) (lf 7181492323)) (lf 3309873))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 8412580074508629049372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 8043699260418551283784) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245291) (lf 111063828348996) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 1105960) (lf 647185) (lf 647185)) (node (lf 11879694508) (lf 13690830888) (lf 11879694508) (lf 11879694508)) (node (lf 123709085556937) (lf 126458467762266) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 8560172049193664806954) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 13422362631) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 918836583665713204) (lf 12953575583) (lf 12953575583)) (node (lf 6241869909) (lf 11006967816) (lf 6241869909) (lf 6241869909)) (lf 3260687)) (node (node (lf 123708011454617) (lf 10200973336) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167501956) (lf 1053958868151468086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604255219359170628) (lf 936838891842437132) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3244351))) (node (node (node (lf 882795696314450053) (lf 3441021) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915460059301) (lf 8265123215508996046876) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 8486529204579442917448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 792723704705843226) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140957193) (lf 116557561364532) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 1035953265466703912) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 128658296356966) (lf 1728659) (lf 1728659)) (node (lf 2105589) (lf 1044949475108126800) (lf 2105589) (lf 2105589))) (node (node (lf 10478164982626875817996) (lf 1035944471588290644) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 981896874993221684) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 891802895300214792) (lf 123710025195727) (lf 123710025195727)) (lf 3440925)) (node (node (lf 12013887651) (lf 112160387203096) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 15704342582) (lf 1646665) (lf 1646665)) (node (lf 61029808365607) (lf 12349259798) (lf 61029808365607) (lf 61029808365607)) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 1008889888475185176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 981879282806915112) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 8486511192379956658252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943847) (lf 882806692772347936) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 116557561364534) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 8043699245025388494892) (lf 105016045559979) (lf 105016045559979)) (node (lf 14094483606) (lf 10067337238) (lf 14094483606) (lf 14094483606)) (lf 2105593)) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1117015860944044084) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 1044936277747367944) (lf 6510338081) (lf 6510338081)) (lf 3424553)) (node (node (lf 88859811084653856798556166) (lf 918820090991149084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 119859250413626) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166999238) (lf 111061009776666) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 918820090991263772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 9150539929242110165056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136355080093924) (lf 13557334090) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 1053928084040663068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 12482723880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 8634103163766457532500) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 882806693175001126) (lf 2007219) (lf 2007219))) (node (node (lf 1261025489527685128) (lf 981890281211904064) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356244527) (lf 125355869110316) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357895706) (lf 1103509466014089296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211529)) (node (node (lf 87045020344130017658339344) (lf 16644137080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112713432342661) (lf 1035937872303685686) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772459235) (lf 104463000387596) (lf 15772459235) (lf 15772459235)) (lf 3473717))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 7822338307344378200092) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 8265096218100487585864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 130855843250256) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 94561624227851) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1053958868151468072) (lf 3691421747) (lf 3691421747)) (node (lf 123159329751240) (lf 8486529217773582450784) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147497) (lf 7674755358550294872112) (lf 8121147497) (lf 8121147497))) (node (node (lf 102814874558611) (lf 954875276826345483) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 12482723892) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 12349145096) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 1008911880453079192) (lf 1008889885857595416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 1026940568519524406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425509) (lf 7674638245168773726220) (lf 128108474425509) (lf 128108474425509)) (lf 3375425))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 8412724189696705167388) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9150620998433449492552) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 828753601236353050) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 1105972) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184537) (lf 16643981352) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241820741) (lf 16442785800) (lf 6241820741) (lf 6241820741)) (node (lf 2007229) (lf 7674737355146901635140) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638235) (lf 14228217940) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595480224) (lf 1008922871206674484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321375) (lf 828753600028393480) (lf 15101321375) (lf 15101321375)) (lf 3211553)) (node (node (lf 125905692565637) (lf 8486457120597125791768) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 7822320309438543102010) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214755541699262988326) (lf 114359276273686) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244363))) (node (node (node (lf 109960357789828) (lf 85764591550475) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 11543085096) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 8634103159368411021388) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 891803996690890790) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238247673875) (lf 123151745204235) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911211163) (lf 8633995055385167888428) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967253) (lf 2007224) (lf 8120967253) (lf 8120967253)) (lf 17249018049)) (node (node (lf 4228112407) (lf 15033171979) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 15704342580) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 7453367386077380771848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195179)) (node (node (lf 95668720124038) (lf 10469310492) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047028745) (lf 8634103149472806371386) (lf 7047028745) (lf 7047028745)) (node (lf 1071983720075411622) (lf 91270202834976) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 1026906483658768412) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 123158187999296) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 12349390886) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 102263909990440) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055115281) (lf 12885426216) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 128657088397396) (lf 53331750395977) (lf 53331750395977)) (node (lf 134155586912434) (lf 1044936279760633894) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 101715631349897) (lf 12885426187) (lf 101715631349897) (lf 101715631349897)) (node (lf 96111964126363120197550110) (lf 136350985551916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 738667313829609480) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 106113677910173) (lf 85772107743256) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1008918473160097846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 114358605185036) (lf 15504007363) (lf 15504007363)) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 8486421093999130017820) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690218) (lf 828755799991205910) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 11543085067) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 1035947767908483112) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 126458870415456) (lf 5704933443) (lf 5704933443)) (node (lf 140754200461496) (lf 891820490707484740) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 120409073868947) (lf 1053954472319729740) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 1026926274868150324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241755165) (lf 114358336749576) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 10699552943005631823907) (lf 8486340027006813945880) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 13490512067) (lf 1026943867054456886) (lf 13490512067) (lf 13490512067)) (node (lf 9003074085041039229124) (lf 1044936278015803404) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506497))) (node (node (node (lf 1630343) (lf 83572212269080) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7674611231267590848538) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 102263909990454) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 1116987273641361452) (lf 1531963) (lf 1531963)) (node (lf 134154714497220) (lf 16442818572) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248936127) (lf 8560226106682844512324) (lf 17248936127) (lf 17248936127))) (node (node (lf 103364831715482) (lf 1026940571136852058) (lf 103364831715482) (lf 103364831715482)) (node (lf 5033730115) (lf 1117009263874179124) (lf 5033730115) (lf 5033730115)) (node (lf 1827035) (lf 6494019600652427411464) (lf 1827035) (lf 1827035)) (lf 3359011)) (node (node (lf 125355399856260) (lf 8412724187497681911832) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047028807) (lf 8043699252721969889338) (lf 7047028807) (lf 7047028807)) (node (lf 128108608643239) (lf 11007115290) (lf 128108608643239) (lf 128108608643239)) (lf 3178833))) (node (node (node (lf 106507) (lf 85765531074571) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 426024) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 999892586771234858) (lf 1007735) (lf 1007735))) (node (node (lf 10256524826167014998022) (lf 1105974) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844155546) (lf 8265096202707324796972) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120868889) (lf 134701986906160) (lf 8120868889) (lf 8120868889)) (lf 3195139)) (node (node (lf 10805829783) (lf 15301640203) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1008908577555300406) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589668560) (lf 7674737322161552801800) (lf 140752589668560) (lf 140752589668560)) (lf 3326251)) (node (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 136351925076026) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498665) (lf 104464342564896) (lf 57731273498665) (lf 57731273498665)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 1333122667527872550) (lf 918820090991247388) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731139051561) (lf 11141414950) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1269899) (lf 918820090991050763) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 126450682740776) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 119860995244116) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 1044931881579905072) (lf 1007667) (lf 1007667))) (node (node (lf 10671562903) (lf 136348770959414) (lf 10671562903) (lf 10671562903)) (node (lf 12685107357) (lf 8265123224305089069100) (lf 12685107357) (lf 12685107357)) (node (lf 1549304248956157976) (lf 127554355683432) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3318163)) (node (node (lf 14966579355) (lf 15436177510) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 918839882200645686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 84671790792716) (lf 1859683) (lf 1859683)) (lf 3178801))) (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 7822284264148849655836) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 128655746220096) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176133265261609002) (lf 12349423658) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046286980775231620) (lf 116557561364520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681310224) (lf 981896874993221672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858317001) (lf 9150593986731289870426) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 909828291207708714) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 1026930675532202056) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405471) (lf 125351036895284) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410617757850) (lf 82472499068936) (lf 120410617757850) (lf 120410617757850)) (lf 3162383)) (node (node (lf 106113677893785) (lf 9150359763266782461976) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412634141899923931268) (lf 1008922871206674486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8412670146501176623132) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 8412724213885960978504) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742821) (lf 7010483408616565243930) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 105557411659787) (lf 1695903) (lf 1695903)) (node (lf 20670480437) (lf 1053965465221333032) (lf 20670480437) (lf 20670480437)) (node (lf 14295916691) (lf 126459138850916) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 1044943977549987910) (lf 1007725) (lf 1007725))) (node (node (lf 1286173) (lf 1008922871206674443) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 13422362676) (lf 106115691323553) (lf 106115691323553)) (node (lf 1576312652513787934) (lf 792723703497883656) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3277083)) (node (node (lf 11476983971) (lf 109961363914776) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 15301640246) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 91269531746326) (lf 61029942616135) (lf 61029942616135)) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 954846692946640920) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 94561624227880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 8265123241897275113548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1648378493627121710) (lf 8560172040397571784730) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10403111059) (lf 112159514787894) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 105564659515436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966907031) (lf 909804098797781004) (lf 14966907031) (lf 14966907031)) (lf 17181687998)) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1026943867054456884) (lf 14161584323) (lf 14161584323)) (node (lf 1826975) (lf 7674638242969750470664) (lf 1826975) (lf 1826975)) (lf 3309863)) (node (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 9150539925943575281722) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 104463939911706) (lf 131407143526567) (lf 131407143526567)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 58826892337187) (lf 1035913683047710748) (lf 58826892337187) (lf 58826892337187)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 12752027710) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957921293) (lf 981870490002604060) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 918836583665713192) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8634085149367948017748) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 1044949473765949520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 12483387450) (lf 2214797335) (lf 2214797335)) (node (lf 864795044787617948) (lf 123156845821996) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 50033349713947) (lf 1103509465208782916) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 1318945) (lf 1117021359777448042) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 954873077803057206) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 93467883945996) (lf 6913024067) (lf 6913024067)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 105563585773596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509461699) (lf 8265060189303468556360) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900334283) (lf 114362363281476) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 385035) (lf 327691) (lf 385035) (lf 385035)) (node (lf 12886352046) (lf 1008922871206674472) (lf 12886352046) (lf 12886352046)) (node (lf 1008921229322191048) (lf 128657491050586) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 936849889374634032) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 13422878792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 954865381221548084) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 91268592222216) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 864779649745649816) (lf 918817891968008216) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630279) (lf 14227767350) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 828753600296828940) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277119))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 8412697168098940895260) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 125357748158536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 855774099489144858) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 119852807651339) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1053967664244621352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 136354877866086) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 1044957171689521246) (lf 2105581) (lf 2105581))) (node (node (lf 1279072873654468620) (lf 1053958870366240852) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197695665) (lf 1008918473160097844) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321435) (lf 936838891574001672) (lf 15101321435) (lf 15101321435)) (lf 3490077)) (node (node (lf 15235113123) (lf 8043735262827291246616) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 1117021358502264886) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428391780423) (lf 104463671476246) (lf 65428391780423) (lf 65428391780423)) (lf 3293511))) (node (node (node (lf 79791760605869319544422404) (lf 1035911486239457304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719399) (lf 1008900880973791272) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 8634085144969901506636) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407411994831) (lf 1044936279357980704) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 119852807667723) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 8265060173910305767468) (lf 105016045559963) (lf 105016045559963)) (node (lf 14899789974) (lf 2007204) (lf 14899789974) (lf 14899789974)) (lf 2105569)) (node (node (lf 2080595991) (lf 1053965465221333003) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 15301640244) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 1071957875511640072) (lf 53332689952801) (lf 53332689952801)) (lf 3457321)) (node (node (lf 88859811120685952419553286) (lf 954848888546983964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 8412724206189379584058) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166999206) (lf 114359544709146) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 954848888547098652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 13959987280) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 10469212171) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1026926274868150312) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 125358553464916) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 891813892429758502) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1008911878976176192) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244511) (lf 126455380754476) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584816600607743361050) (lf 1103509466953613406) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227913)) (node (node (lf 87046201075363972919820304) (lf 702645108377616408) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 13422362678) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 107761535320076) (lf 15369789635) (lf 15369789635)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 8043699236229295472668) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 8412670170690432434248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 738675011350642710) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 14227767336) (lf 3959857203) (lf 3959857203)) (node (lf 123159329734856) (lf 8634103170363527299168) (lf 123159329734856) (lf 123159329734856)) (node (lf 1693419988264583272) (lf 8781587024572645507120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120407060603027) (lf 954875280517398604) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 900825483422728244) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 104462731952136) (lf 6510321693) (lf 6510321693)) (lf 3227927)) (node (node (lf 1008911880453062808) (lf 1026904284635512856) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736542807803314182) (lf 1035947767908483126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 125909316706469) (lf 882806691430170636) (lf 125909316706469) (lf 125909316706469)) (lf 3408193))) (node (node (node (lf 1122439) (lf 9060024331) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 123155772080156) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 128656283091016) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 7674593216869081333786) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 425995) (lf 3288473609) (lf 3288473609)) (node (lf 12886417560) (lf 918828887084269612) (lf 12886417560) (lf 12886417560)) (node (lf 12544308438262509879364) (lf 134701181370376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1941693) (lf 8560181070686570725444) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186381) (lf 1117009264881107028) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602263833815416992) (lf 1026937269984591924) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321423) (lf 7231871349203642138632) (lf 15101321423) (lf 15101321423)) (lf 3244321)) (node (node (lf 94569074278532) (lf 116558433779736) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 8265042167208377647162) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118569510) (lf 127553416003606) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3293515))) (node (node (node (lf 900803497552822404) (lf 85771235426332) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228243499) (lf 3624304680) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 125358016593996) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 1044926384021766182) (lf 16040911055) (lf 16040911055))) (node (node (lf 30238650343447) (lf 123154631229494) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816351084699) (lf 112161729380396) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510256153) (lf 16443572328) (lf 6510256153) (lf 6510256153)) (lf 17248821441)) (node (node (lf 6375596055) (lf 15033524320) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128323) (lf 16643981364) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025113761) (lf 7674728314962298044424) (lf 123710025113761) (lf 123710025113761)) (lf 3244331)) (node (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 125356808634426) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 93469226123296) (lf 1908841) (lf 1908841)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 1035913683047727132) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173291) (lf 107763280150566) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 774704907278172292) (lf 105562444922920) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605713) (lf 1116998268757737512) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 136353669906516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 1071957877524906022) (lf 991349) (lf 991349))) (node (node (lf 87971199107208) (lf 12886040640) (lf 87971199107208) (lf 87971199107208)) (node (lf 11732417495893935505438) (lf 105557411676212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 6272523563778688778248) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 123705863954589) (lf 10200875032) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 1026932871938015286) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 122055186694156) (lf 15504007331) (lf 15504007331)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 8633995046589074866204) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 8412697192288196706376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 7231889371298733047830) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 11543863340) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1053962166686400552) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 9150621011627589025888) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410180968632) (lf 909834889216999492) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6862900449933387776138) (lf 13690830859) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 12885426228) (lf 175926222913568) (lf 175926222913568)) (node (lf 1826911) (lf 130851011411976) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 1035951066443415606) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041039229092) (lf 1071957875780075532) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522881))) (node (node (node (lf 1122313) (lf 83571943850008) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 126454307012636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 8412670172889455689804) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8191120065332397817882) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5436219409) (lf 105562444922934) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115739) (lf 954857684640120876) (lf 34638576115739) (lf 34638576115739)) (node (lf 16376307908) (lf 9396248588) (lf 16376307908) (lf 16376307908)) (node (lf 17248805055) (lf 8781587035567761784900) (lf 17248805055) (lf 17248805055))) (node (node (lf 846764701413228684) (lf 1053962168901124186) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5570601027) (lf 1008926169741606964) (lf 5570601027) (lf 5570601027)) (node (lf 14967070879) (lf 7231889363602151653384) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 112162668904506) (lf 4899528713) (lf 4899528713)) (node (lf 131407277777095) (lf 91269800181786) (lf 131407277777095) (lf 131407277777095)) (lf 3211601))) (node (node (node (lf 221195) (lf 85771235541020) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 112155286749224) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 101166882258992) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 442379) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 846779546229620890) (lf 8412670155297269645356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120967241) (lf 96768030105648) (lf 8120967241) (lf 8120967241)) (lf 3227907)) (node (node (lf 12819112095) (lf 15301959780) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1026922976333217846) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709957996704) (lf 8560181037701221892104) (lf 123709957996704) (lf 123709957996704)) (lf 3375405)) (node (node (lf 26940786663433) (lf 8043555121041219354652) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 7822320312737077985344) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755017) (lf 107762877497376) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 1333122667058085896) (lf 954848888547082268) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128107132035209) (lf 8412634137495366893632) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 11409850410) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1400971) (lf 954848888546885643) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 128649974431784) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 9150566961834990714964) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 104465954013246) (lf 811091) (lf 811091))) (node (node (lf 711652314142883974) (lf 864793387331960843) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559213) (lf 119858310889516) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1103509463463952426) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 12885426230) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 87970325725196) (lf 6913040483) (lf 6913040483)) (lf 3211569))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 8043645193033766928412) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 136352327729216) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288167125515646877738) (lf 111062486171696) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253969) (lf 123154362794024) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1008918473160097832) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 8634103167064992415834) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 1044936280029069354) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 1035937874518523976) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575611) (lf 126450682740788) (lf 12953575611) (lf 12953575611)) (node (lf 999919527894007962) (lf 84671522357256) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211535)) (node (node (lf 123705863938201) (lf 954846689523826712) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670170696942895236) (lf 1026937269984591926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 828747003226963980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 8486457122796149047324) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 747687708432056346) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695919) (lf 112155286732811) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 15033172008) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794259) (lf 128658162139236) (lf 1794259) (lf 1794259)) (node (lf 893021) (lf 1071965575314260038) (lf 893021) (lf 893021))) (node (node (lf 18143888236557) (lf 1008922874092453972) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 1117002666804314164) (lf 106115557171377) (lf 106115557171377)) (node (lf 1576312102422429726) (lf 101166076723208) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3293467)) (node (node (lf 12013854883) (lf 9150485864056349065240) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 15435874358) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 93468555034646) (lf 61029942616103) (lf 61029942616103)) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 954846693215076376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488437388) (lf 837764092583575592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 8412697194487219961932) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1648378493358686254) (lf 8781587012478017601562) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013723795) (lf 116557292929078) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 109962706092076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14899888326) (lf 10067288086) (lf 14899888326) (lf 14899888326)) (lf 140753462083774)) (node (node (lf 2214846487) (lf 1026943867054456843) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1035951066443415604) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 8781442887394336833544) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 8412697184591615311930) (lf 7047028805) (lf 7047028805)) (node (lf 127008828350631) (lf 107762474844186) (lf 127008828350631) (lf 127008828350631)) (lf 3539285)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 10469408796) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044945627757707400) (lf 8634031095177303195712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 13154680900) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1026922976333217832) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267))) (node (node (lf 1677910025) (lf 954868679756480523) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1103509465343000646) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3383707)) (node (node (lf 35736342749213) (lf 16644104312) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747322053) (lf 981894675969933366) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 96766418878476) (lf 6913024035) (lf 6913024035)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 8265042150715703230492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 112163608428616) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 114362765934666) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385055) (lf 1138728) (lf 385055) (lf 385055)) (node (lf 12886352044) (lf 1026937269984591912) (lf 12886352044) (lf 12886352044)) (node (lf 114912791199944) (lf 9150639022727563657306) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798647) (lf 1044936280431722544) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 13422362635) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 1008908577555300404) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 93467615510536) (lf 6241869853) (lf 6241869853)) (lf 3326223)) (node (node (lf 1008894837821505688) (lf 954846689523843096) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 56630151028807) (lf 1117009263874179126) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418583777348) (lf 828755799320117260) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3309887))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 119857237147676) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 9150611991234194735176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 909817295017689114) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 123154631229492) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 15301640232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 136355146301546) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 1071984267011932264) (lf 2105533) (lf 2105533))) (node (node (lf 1279072873855819788) (lf 14228185172) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 9445602264933595545776) (lf 13690830900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321423) (lf 1044925282631090184) (lf 15101321423) (lf 15101321423)) (lf 3522845)) (node (node (lf 8338730055520019054755) (lf 8265096191712208519192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 16643981366) (lf 4899528773) (lf 4899528773)) (node (lf 61029808136231) (lf 107762206408726) (lf 61029808136231) (lf 61029808136231)) (lf 3342663))) (node (node (node (lf 79791760605869320014209030) (lf 1053925885017407512) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 1026915279751708712) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 792724804888559654) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 945853788618670227) (lf 119856096297014) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911276715) (lf 8412634126500250615852) (lf 105015911276715) (lf 105015911276715)) (node (lf 122059885166742) (lf 16443031590) (lf 122059885166742) (lf 122059885166742)) (lf 2105537)) (node (node (lf 4228112411) (lf 1053965467436007520) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1117018059967332404) (lf 14161633475) (lf 14161633475)) (node (lf 6510321745) (lf 7231979435594699227144) (lf 6510321745) (lf 6510321745)) (lf 3522857)) (node (node (lf 88859811120685952352403462) (lf 1008892084880736284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 123157785346106) (lf 5436416009) (lf 5436416009)) (node (lf 1044962122311188646) (lf 130852219371546) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 981870486713974812) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 8412697187890150195264) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093896) (lf 15973253230) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049477) (lf 10470121500) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365801) (lf 1035933474257109032) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 909828290939273254) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349911) (lf 1035933476740448320) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576148527) (lf 128654404042796) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 1103512766159634536) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 87046201075363972919787536) (lf 8412417942723020161048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571875973) (lf 1117002666804314166) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 108861046964236) (lf 15369789603) (lf 15369789603)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 8265060165114212745244) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634058124478226456714) (lf 8486457146985404858440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207851638955) (lf 828747003898052630) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 1008900880973791243) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 1117009263874179112) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 936853188446388286) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073885339) (lf 1008918473160097803) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 918839882200645684) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 107761266884616) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 1335331) (lf 10200989720) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 14630469686) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307766132901) (lf 891813890684928012) (lf 130307766132901) (lf 130307766132901)) (lf 3440961))) (node (node (node (lf 1237127) (lf 702645114081869848) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 9150593952646429409308) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 136352864600136) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 828755800259641370) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 1138740) (lf 5435957257) (lf 5435957257)) (node (lf 16644571321) (lf 1008900880973856812) (lf 16644571321) (lf 16644571321)) (node (lf 134154714497220) (lf 1103509461182251016) (lf 134154714497220) (lf 134154714497220)) (node (lf 140753864851644) (lf 7674755369545411149892) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 103914654638221) (lf 1008926169741606923) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1035944469373550644) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 7305658325498614562824) (lf 15101321375) (lf 15101321375)) (lf 3277089)) (node (node (lf 125355869642914) (lf 9150539907251877609496) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 109963645616186) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777123) (lf 130851950936086) (lf 131407277777123) (lf 131407277777123)) (lf 3342667))) (node (node (node (lf 109961364447366) (lf 85765396856843) (lf 109961364447366) (lf 109961364447366)) (node (lf 7449468971) (lf 116553870114856) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 126457528238156) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 909820594223661098) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327059) (lf 125353654517814) (lf 30238650327059) (lf 30238650327059)) (node (lf 855787295844221098) (lf 9150503889449974857772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120868937) (lf 765696606900404250) (lf 8120868937) (lf 8120868937)) (lf 3162371)) (node (node (lf 6375858207) (lf 1053967666459263076) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 918836583665713206) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490593) (lf 8560172030501967134728) (lf 141302345490593) (lf 141302345490593)) (lf 3260715)) (node (node (lf 126455045701766) (lf 774704901438930972) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147973) (lf 126456320278586) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 96767761055776) (lf 66527500755045) (lf 66527500755045)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 10469425180) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 8486529200181396406336) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 108862791794726) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 918820095354028164) (lf 109960223064104) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91880723694654925561987088) (lf 1053952271081603112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 8412724223781565628506) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 7674728331454972461094) (lf 958565) (lf 958565))) (node (node (lf 101165808427158) (lf 1116998270033264704) (lf 101165808427158) (lf 101165808427158)) (node (lf 11732417495893667069982) (lf 112155286749236) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244874) (lf 7453115184498247565320) (lf 122060489244874) (lf 122060489244874)) (lf 3195149)) (node (node (lf 106113677910169) (lf 7822194189957278826520) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 13690830902) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 127552744914956) (lf 15772442819) (lf 15772442819)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 1351139265060642858) (lf 112160655638556) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 59928820162635) (lf 8486484168583169130568) (lf 59928820162635) (lf 59928820162635)) (node (lf 1062978719843958954) (lf 7674611229068567592982) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 102266595197074) (lf 14630469672) (lf 102266595197074) (lf 102266595197074)) (node (lf 1745107) (lf 128657893703776) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 936856486981271620) (lf 1007723) (lf 1007723))) (node (node (lf 8043492070650799079562) (lf 13691347020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421857) (lf 918844280247222324) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690034719) (lf 7231799291609604079624) (lf 53332690034719) (lf 53332690034719)) (lf 3162395)) (node (node (lf 11476967587) (lf 7822320290746845429784) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 15033172022) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 84672461881366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 22541129293829) (lf 83572212285464) (lf 22541129293829) (lf 22541129293829)) (node (lf 8707709976289488486564) (lf 128653330300956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 8634031101774372962380) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674638252865355120666) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 109960223064118) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1008900880973873196) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005383) (lf 90169349726220) (lf 14967005383) (lf 14967005383)) (node (lf 16040845503) (lf 8560289157077627813956) (lf 16040845503) (lf 16040845503))) (node (node (lf 103364630364300) (lf 14630838362) (lf 103364630364300) (lf 103364630364300)) (node (lf 5033746499) (lf 1026940568519524404) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 7674611221371986198536) (lf 14967070927) (lf 14967070927)) (lf 3211559)) (node (node (lf 125355869642884) (lf 9150593950447406153752) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 8043735281518988918842) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 93468823470106) (lf 131407277777063) (lf 131407277777063)) (lf 3244369))) (node (node (node (lf 352267) (lf 837755301926486044) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 116553870131240) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 882802294994272304) (lf 974899) (lf 974899))) (node (node (lf 10256632915856673923078) (lf 1138742) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855786745484361882) (lf 8634031084182186917932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510157849) (lf 12349374587) (lf 6510157849) (lf 6510157849)) (lf 3252619)) (node (node (lf 14966595743) (lf 1053968765970890854) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128261) (lf 1053944574500094006) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668512) (lf 8560226073697495678984) (lf 140752589668512) (lf 140752589668512)) (lf 3457325)) (node (node (lf 57727649128487) (lf 8264916049926136627228) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 108862389141536) (lf 66527500754985) (lf 66527500754985)) (lf 3342687))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 1333122667527872520) (lf 981870486713958428) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1044949476249747652) (lf 112163071557696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835916005) (lf 11812503600) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1663115) (lf 954848892238331932) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 442408) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 8412724220483030745172) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 127555698196584) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1053944576715079738) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 8412724198492798189612) (lf 12953559197) (lf 12953559197)) (node (lf 51133398212635) (lf 134705745166440) (lf 51133398212635) (lf 51133398212635)) (lf 3449251)) (node (node (lf 14966579351) (lf 15704342539) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1116998268757737526) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 11007000588) (lf 7181475939) (lf 7181475939)) (lf 3244337))) (node (node (node (lf 1204363) (lf 3260783) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 8265006121918684200988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 7822338331533634011208) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245323) (lf 114361021104176) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385041) (lf 327687) (lf 385041) (lf 385041)) (node (lf 105564995961004) (lf 1026932871938015272) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573321) (lf 125358956118106) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007253) (lf 7674728333653995716650) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 1053952273296474184) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 442420) (lf 12953575599) (lf 12953575599)) (node (lf 6510321755) (lf 87970057289736) (lf 6510321755) (lf 6510321755)) (lf 3244303)) (node (node (lf 123708011454621) (lf 1008889885857579032) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 1035944469373550646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418583777378) (lf 7453178237092054122508) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 116558702215196) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 9150593976835685220424) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742765) (lf 765702106941571098) (lf 7315742765) (lf 7315742765))) (node (node (lf 927837191354269830) (lf 116553870114827) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 34638307581975) (lf 1117015860944044072) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 136354743648356) (lf 1728707) (lf 1728707)) (node (lf 1711434936395595868) (lf 1044946176573243466) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1279072873855819802) (lf 1026937272601968724) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 106115557171361) (lf 954875276826345524) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321435) (lf 882795696045457416) (lf 15101321435) (lf 15101321435)) (lf 3375389)) (node (node (lf 15235080355) (lf 8486421091800106762264) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1117019159478976566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 96767089967126) (lf 57731273252903) (lf 57731273252903)) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 981868290979348504) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 954857684640038952) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 119860458373196) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503516619794991923246) (lf 747687708834709536) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 116553870131211) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559987) (lf 7822338316140471222316) (lf 105016045559987) (lf 105016045559987)) (node (lf 14899888278) (lf 16442900502) (lf 14899888278) (lf 14899888278)) (lf 15973728446)) (node (node (lf 4228128799) (lf 1026943869671735392) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 15033172020) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 891813890416492552) (lf 6510338129) (lf 6510338129)) (lf 3408169)) (node (node (lf 88858040197222780681601030) (lf 85765396955164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 8634058113476532584506) (lf 4899512329) (lf 4899512329)) (node (lf 131407143297191) (lf 108861986488346) (lf 131407143297191) (lf 131407143297191)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 900805692213346332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 116561118134336) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 13288898630) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 1035913685531148316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1053944574500093992) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 2214797321) (lf 954868683447631936) (lf 2214797321) (lf 2214797321)) (node (lf 35738356244535) (lf 8634103141776224976940) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961242) (lf 1103509465611436106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761)) (node (node (lf 53330676293661) (lf 16643981323) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 1008916274136809526) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 12349177868) (lf 15504023779) (lf 15504023779)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 109961632350236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 8043735289215570313288) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 122059750096976) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 94561490010123) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1035944469373550632) (lf 1466419) (lf 1466419)) (node (lf 123159329751244) (lf 136354072559706) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 7674728336952530599984) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 13422911560) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 1053944574500094004) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321749) (lf 96766150443016) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 1008911880453079196) (lf 981868287690719256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027628456416746422278) (lf 1008926169741606966) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132963) (lf 7453250294686092181516) (lf 130307766132963) (lf 130307766132963)) (lf 3350935))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 126457259802696) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726117) (lf 6494001596149522546714) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 425991) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 15435874344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 134705744666728) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 8560172060188781084734) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397517) (lf 14227767307) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545760) (lf 981901273039798324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843423) (lf 1071946880395362312) (lf 1843423) (lf 1843423)) (lf 3178785)) (node (node (lf 125905692565667) (lf 8412670144302153367576) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 105565599039546) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 111060741341206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211))) (node (node (node (lf 83572078723204) (lf 10201653272) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449485359) (lf 1053936877918584872) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 101166211170342) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 123154362794038) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 8486421102795223040044) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510256201) (lf 16443113520) (lf 6510256201) (lf 6510256201)) (lf 17249018081)) (node (node (lf 6375596059) (lf 15033491552) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 15435874356) (lf 15235375299) (lf 15235375299)) (node (lf 6510223393) (lf 7305793433487435923464) (lf 6510223393) (lf 6510223393)) (lf 3162411)) (node (node (lf 127005338427555) (lf 1026906483658653724) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874249) (lf 9150593969139103825978) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071984270166769830) (lf 11007164448) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 1008892084880850972) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 119859653066816) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080077512) (lf 93469628776486) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112710479093893) (lf 1116978478823964700) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 1053947873035026472) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 936849888703545382) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 12886007872) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148511) (lf 9150638997438796218412) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 76974940848136) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 88521357631641) (lf 8486204919017992585240) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 954875276826345526) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 111060070252556) (lf 15772475619) (lf 15772475619)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 8412634117704157593628) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478159274122) (lf 116561655005256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 7674593214670058078230) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 11543830572) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 1008926169741606952) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 140754200461544) (lf 1044939579503476798) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 120409073901723) (lf 1026932874555457612) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028256) (lf 954868679756480564) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241820701) (lf 111059801817096) (lf 6241820701) (lf 6241820701)) (lf 3293463)) (node (node (lf 2886000675) (lf 7527109335172172431384) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1117012562409111606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474179749) (lf 909828289194442764) (lf 128108474179749) (lf 128108474179749)) (lf 3473729))) (node (node (node (lf 1368199) (lf 83571943735320) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 8486529180390187106332) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 8043735291414593568844) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 7453250302382673575962) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 136348770959412) (lf 3288604689) (lf 3288604689)) (node (lf 16644513944) (lf 11543150636) (lf 16644513944) (lf 16644513944)) (node (lf 16376307922) (lf 9396199436) (lf 16376307922) (lf 16376307922)) (node (lf 17248936159) (lf 8560199085085080240196) (lf 17248936159) (lf 17248936159))) (node (node (lf 87971467575436) (lf 1008926172627337306) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 14227767348) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 7674593206973476683784) (lf 14967070927) (lf 14967070927)) (lf 3326241)) (node (node (lf 1026915284114751620) (lf 8486484142194890063896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 9150485882748046737466) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 87971265249306) (lf 128108608643271) (lf 128108608643271)) (lf 3490125))) (node (node (node (lf 1138699) (lf 85771235524636) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 119852807651368) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 128656551526476) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 936842191987933226) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 128652189450294) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221082) (lf 8043735273822407524396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5704851481) (lf 1103509462390210586) (lf 5704851481) (lf 5704851481)) (lf 3187075)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 954865381221548086) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345375905) (lf 8781532959386884407304) (lf 141302345375905) (lf 141302345375905)) (lf 3309867)) (node (node (lf 126455515504774) (lf 7527046286976412385308) (lf 126455515504774) (lf 126455515504774)) (node (lf 110514274869385) (lf 128655343566906) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498697) (lf 12349341728) (lf 57731273498697) (lf 57731273498697)) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 1116978477548355612) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 125357211287616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 111061815083046) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828891447050372) (lf 109960491499560) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 13422362664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 8634085152666482901082) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 7674737338654227218470) (lf 958549) (lf 958549))) (node (node (lf 101165338640520) (lf 954873081225707592) (lf 101165338640520) (lf 101165338640520)) (node (lf 11732412989545260630046) (lf 116553870131252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489244826) (lf 7674476113383164837896) (lf 122060489244826) (lf 122060489244826)) (lf 3244301)) (node (node (lf 123705863954585) (lf 8264916047727113371672) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 1117004865827602486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 130851279847436) (lf 15772442787) (lf 15772442787)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264859291660) (lf 8043735265026314502172) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 44535388921869) (lf 8634058121173113978952) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 936849887629803542) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 9328574516) (lf 1695879) (lf 1695879)) (node (lf 169332575739954) (lf 1026943867054456872) (lf 169332575739954) (lf 169332575739954)) (node (lf 14698586323) (lf 9150639026026098540640) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 999906881764573252) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539944263818) (lf 981901276328181844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 954873077803057204) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 747687707224096776) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195163)) (node (node (lf 12013838499) (lf 8265042148516679974936) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1117015860944044086) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 87970996813846) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205))) (node (node (node (lf 22541666164741) (lf 837753102903230488) (lf 22541666164741) (lf 22541666164741)) (node (lf 8707655931444491223180) (lf 136349911810076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 116561923440716) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648378493627318318) (lf 855785094605422618) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1812127763) (lf 109960491499574) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 11543167020) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967005335) (lf 747674512212148236) (lf 14967005335) (lf 14967005335)) (node (lf 17181819102) (lf 8781695121958818873412) (lf 17181819102) (lf 17181819102))) (node (node (lf 103364831715468) (lf 14630469643) (lf 103364831715468) (lf 103364831715468)) (node (lf 13356277955) (lf 1053962166686400564) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 828759097586614280) (lf 14967070879) (lf 14967070879)) (lf 3227943)) (node (node (lf 1368103) (lf 8486529178191163850776) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8265096210403906191418) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 96767358402586) (lf 128108608413863) (lf 128108608413863)) (lf 3293521))) (node (node (node (lf 614411) (lf 864776894657298443) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 123151745204264) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 8412697198885266473044) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 891809494249029680) (lf 1007715) (lf 1007715))) (node (node (lf 10256632915856606773254) (lf 136347495350279) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559227) (lf 116559775957036) (lf 12953559227) (lf 12953559227)) (node (lf 8120967193) (lf 111061681266762) (lf 8120967193) (lf 8120967193)) (lf 3260675)) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 12482723894) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564843680) (lf 8781587002582412951560) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506477)) (node (node (lf 57727112241161) (lf 94568469331996) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 8486403099391829803072) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 114359947362336) (lf 66527500738633) (lf 66527500738633)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410639480b280df045c0374f25807e3c9281fc3fd00e140f624280c6a077121c063475b8eb6024a7edc10500363f6a81cc283055540de3e1870e8e07012c03f8703203140d621c84ac9fdf3fbc0ca4fb39f6602ca819c2711f0d40c63e287cf90821f3a817c08504fa031a21ac08708691c8e02580b30e4620fc3878069000a3e2221bc087086d40b602b827f018d40ae1f1849aa0533f4c0ca502582da01ec8125027818a0aa23b1c2c70ec5409606f82c71f5d408e01b8092a04315942a1472b81661cac80fc7fb1056199280ec7130ee5403e0698477201d4066237804b06ba406280dc04b20330f5c1d847278e4e02ca80bc7d909391c9e393871300d11cb639680b281f3012c08480f8a02b030415450138c3e107a808c7130fb9403e10083dd0dfb012c37e500d8e4602ca805c231053d3e267c481e89067211c419868a9f43012c0338fa10e1d4026025803907d2019a7dec33305453e4e2b5849e8ec7012c7de87fb0ec6079c00780051f253ef602587170e6e3ef27d9cfb303d51eae41487aaa00f0304155500584620a9a7ccc01501663e6437c47778ff61dda801c0c509611f0641a87c0a00306f413047cd8f5e1f327ffc33f05551d6e3ad80b28497010c1258ffd837a074a392c72501653fee02580c9011e019c7fcc7130e3d3fde06f80f6841f0b741074f7f80ae3dfa7fac07d041d3fce14b833a9fe30d247f547a1908e1e827f7c7330ea53fb641487748e431ddc3fd87209fd709fc15541f184fe07c27f4c6b30d8e20dc42388449fcf1e443b5c82f0ed5208e41186669eff09fc7bf47ed908e1fb27f2c6ab0d660b2c0fe83349ee71ccc3b9479f9ee61e7a41cc83b10713f8e39580b29fbf1a847ef470d866a1c343cf4fe1834e0d427efc2b3057d3f762fa8ef49fb7044c0374fd98912031a7e7c6a11f9d3f5e02a818502093f3e1598fce8ee302cc7cc87708edf20fc3b74fd5906a1d7a7e9c7530e2720d43894fd1809a03e27d7c04d1f5d3f3e15f8f6d05c53f36428879e8f631a8415f87b10d651e163b88785053d1c76420871c9f973e1414f4efd8d161b1c77e88309f1b1a2c7c688049f931d747e3c8410ee13ece7d9875e9f7f069c1a94fad809e3efa3adc723107e1c6a382c03d02b91c0e3e680b30e0a1cb237bc75b0ec61bdc381870f0f963eb23e3c72701651bf605987230e4e1bdc37e870f0f8e3eb67d680689f8b20d43e34fc38ec61fec3e54fc18f120a7a7dfc1b703d13ef6032800301ed3eee01f8f228f0b21043c24fb9810e3ede24180c69f6b3ed40594fb19f6202ca399c8350e653ed63998fb3906a1c9a7d8c7291e7e03da7d7c0b30e4e1bf439980fe854302cc39582a10f131c0c3c44fad800e0ec2397c83f0e5d3e5e0268f969f0701940598f830e1d3eae1458fa980ae07c27d3c8290e853e3e7c7875a9f4b05ac07b4fa38c1207627d0c6f70e5e03e27cfc83f0eb51cfe420873e8f8720fc3e14f9d81661c9c37e87c7075d3e6e059873f1f332104392413f810604fa7cbc0df1f2b02cc39386fd0e6603e239ac73510521d827c9c0f700ca3e463978f8f907e1c3a7c6c8511061077604281dc9e63021c7984f8b8e061d8a7c4c76301661c0c39541dd850e08aa0eac1d5003a07720a0c08302813e1e0db81e68283038c0a04f8581661e0c7c1c83f0e453e0602b828b1eff06ec0f8407380a601ca7bec01f0062074a787c0411e1d210e42186c68f3b020c0a044d5875613a21c6c6a7071a1352385c70b0f393db67b6879e9ef707140e386989ef31a8c30586b69eef048c0a347b1906e1e36423878c8e1b1c343d84f758086075a7b9c70d0f620cda7b8c337059a3dbe3d8879790a21e5a3c7c6a7097a135a383c78f066e1c1c3da4f6d90a21e2a160c2c11e6b1b1c79a878e9ed70ac40f182ca8fd71fac42887468e7703a434c47098e121cea7b4c8510fd53d9e17b82f9057208a27b2c7491ec720ec3c74f61805a00bc2d04f5f83960a241144f5d850e089a7adc28504513d660df81bd05f53d5e17b82fb010a06f41438228849306f412482269eab0c9417b4f5389c613740764f5180a601ba78ac3671e293d3e043848b06ce10da7a6cc7318f617d463a4f4b853e1d6c41f87829e930c0417d4f478dda3d1618286d49e870fac1e98d7a9e831f2479fc8290e693cf61e38f3b8bae1a6279cc0b9017e00ca79bc6c710123cd641d88489e6706fc0e086989e63123421b4f2f9e5e196432885ab0b0e2c52797c65916213cb658c8f2b86022fe2794c495018d3c9e34984e68d771bc435d4f2580a6046403747f7907e1fda05dc0bb035d3c8e029840500e11ae635186b89e4315cc78fc48709613c7615580c1035d3c6e02980709e33014c20180709e2f0d241554f15810e122c21845778aee1b52789c17d035606b437986d49e17021c1b08f0a9e23121402c83f306be0f1a787c053080201c2786c053090a0fec1e34f0b889e120c2184f098cb21a3c783c3090da93c1618386d49e0714ac35f84170c8a3c062868eff8d8e1fac77ec85110853bee3148ef9851208aa77bc1c3044d3bd634d86b30b4e3bce41b8807908e201a778c6590da93bbe35f852b082e144a776c5270a1d3bae25380c69dd303ac09e4ee78d2617b42f4828d03e1130626084c300653b9636082b7061e0b820fcc1c3050a07e2771c1e30405) (ReplayFast.packedGroup 6 0x438e09d813f01d61472832c71d1f8e41927e7c271036e0b741638fcea1c305e41a181b0a0af167c82b50df8bc21a6286ec5a10d31094e12986d4a1b7030408250d98a9e15e286bc36b06d21a623b8c07d04e60b743b84f8f9f1e07a27f6c2c71fda1cd40f350d586c60e82869c485078d3dce7b982129f9f3f3c10950d187ea0f1a867c055030a031a866c5730361432e1a286d4a1931bac2a786e2a18f019c7fc8090a18705e486150c5830e0412861c349022a06aa860c6510c7942fe33786dea17b18f444850bb822e3f5c00d8f50a17316442dc50b7830a0a0419f832ea16b045c82750b385060aa2823c055208d42c621c8090a15f09d43e350ad8ae606ba855c6ed0dc142a60c4832e8e7b0b74139873d0ede42a40078212a1530b740b68126a14f0cfc852c2810555428e19180c6a1430a040c4903a9e530624794509f8b2e18f284ec4bd071941760c2805520b9426e1b183a4a13309ac2e286609e530a3c79450978b2218f284ac1d70b621a627d0c3ed1f41424e01b80c90e41424615982e0a11f1c3c39790748dff0afc3c687b30669096679f86fe84af096412b86d4a11b3f34421508990021cb438787cd2111422e1f6806ca11301a400383ae9e9709ac2e28f4b03d1421e3b287cd0765405e40090168f0b036c3c250859eb2074a841c6db0da942060db876f04260b64197501d846600dc80e507f85be3bf283ec71300d141ee345878a9f9f3f3c3b95079865e0a3c36f507788be027a83ac16b01be3f42839c28f04bf124c063425b84be1b4c12d507183a6070431e506f87f601c2836c04304ae055404d506b9e7e3f42834c6510da91e161348784a0cf3da42865065811e0014108501d84224074032504d8ca60982390c08f0e42084281fc7331fa140f61a082d28f0b1e14108502b8d8e1eec19b436386ca0d8c34c502580860964230809ea0471ba435c501b865e0a3c809c6eb0a9e1b7a807c2bf059640363cb878a9ff71d8479f80fe9f9f3f548194fbd82123e927d9c73301fd3e4e7e183b09f13037c07f475b80f21d6a7a1c04f1f113cf60278fb29e5f19047974eed80b23cf2428c07f201d1c0e23b87028def014437b474384e61d0a3afc04f0ebd083e03e820e909f0354815484d88e63e4a425c26d1f79212603f90128a8b12042a2484784ee4092420c0791ff520fe02c903e9077016481e40f982ca03e241ac471203520c603c9022905f1b047e7482d87da3d0a034c04b00d10196025806480d7012c03540678096019a036c04b00d9189635e86248c471af431146218d7a1882288c6bf0a21143635f850c8b531a742d445ab8d3a16aa093c07b024d079e02781e6812701e4049421180fa0842094c07b025104ae03d812a876701441d943b180a20ec2047c079011d106e03f841a875f01441d743b780a20eda1dac051076907b602781ec83d3013c0f441eb809e07aa07fc04d01fd03ee02680fa81fb013407e40f7809a03da20ec07f0839024603c809085871a8416144d38d3e134a15fc6a1057d084e03e8212883f01fc20f46b38d361aca170c6c105c1144e35f85128a1f1afc287482b8d7e3bb2172c6c105c90b8e36082e28b5b1a742d645a58d3a16922d3c69d0b4d20a608a904c8f3720ec3cd476990761da2404c83b1011208642388308df720d437d4801907e403237ac83f0de91ef641f88208f771ef43dd47a78f7a1e9a3cac7bd0f291e063de87808edb1ef43b6474d8f7a1d323ffc8010ffd1fce40087f28fc720043f147d790021f5a3a5c8010e952076417881c902b20bc40a480b905e202a345c8510d1506e642881b89033214440c481190a220423d7c7af10591ff63d787fc8fd31ebc3f447e18f5e1f823fdc7fb10551fe641487f88fcf20a43f3475590521d5237cc8410df11efe42087be8d8f213c3634845909a1b1a418c8450d8d1d6642586c68e032124363468b90621a2a0dcc7590371005638080148dff1bfc00a46fb8df6005237cc6f900291bd637a8014a0c70b740b68273063140ce02790329f4b037c0268fa4a0c300f47a841f180ae07c27afc0851ebd3d6e0428f5a9ebb02147ae4249810a092235dc6a30d7510c6043843081470204051409f8102027a2ddc6a50b7510ce043843283eb015c0fa41f380ae07ca0fbc05703ed08be042822e844f02141134229810a08a2115c08504553bde0428ef6845b021411646b78d461ada26bc6a709ad3bee0428efa878f01641e3410580aa041203ac05300e90276040809c8137020404d40a1810202822dcc6a50b7116fe35285be8b7b1a942de44db8d4e136a26cc6a709b13ba60418ee8827b020c09e413b810604ea0fcc05703f1417e37586d4a0bb0a3c7ec505b8caa1b5282cc05502f2045408250578b3a00ca82ac5690329414e3388290a0a31e443bec82f0ef93f6e32c825c822701540bc81131fb51d0e03e816d05ba1d0c0934ff7807a01be02a806e9de31bcc1828ef09fdb05b402782c71fed3e1e03d812b0e87084c7f687428f5b1fec3d6475f84ee05b416e8f87063e1d7c41a87a88fab1ebc3ea504f807e3d4239ec83f0e79413602b81790209412e0dd9049851a3ea2823c179018d41160dd81d89df3040c2744729877e13a2059c0b30e5220a43fc853e8ee31dc4109450b810a3be2038c053007e01c2283c50b0a0e3bf2821c4910be1)) (q (ReplayFast.packedGroup 6 0x38ec71e83f3053102b607080c9006e05ec34b811509d2139c1a08107015a03d421f846f22f61c4438c871d0fc202440a181af0aca0fb424d4129865e153c173918081eb04a434a817b0dba124402c8d1d19d215648368de8815b041c34b811509ce13a407081290d2a05ec1a086dd0922016468e8ce90ab241b414d80ad015e36c40a18575065e0a2c1408ddd1bd217246f680c9006e1a4434b861f01ea393c72487211e6608c488540f5819203d41198f1120ca170441145c99cca394c72e861f203915d6173808902b90a6e064804b1bd60a6c38d8ded1bba37a413a910e853742b40a180c9006e124414c83f3012237942208de88253032401b804b00f205ec24880591a3a0d0436e869502d6037c7e887311e7e1cfc38e87150252019c28283c920da0a6414d85750b920cbc2a782d9035e050c81f45c984ce0a048208eb108f63aca2bac0370192037c0b58fa08537032401b80df02d63f4479f871500ce0fb401b80c901be05ac7e88f3f0e2a01940fd8e211f02384a14cc0c9006e42b42b984ab028642c2070c17b0d2e045427484e70922016468e834119d21b7408c81070d2a038437a807b02d6037c68d910d04ce0a6414d8d210b92034c7ca847b1c6215d470a45c980b205ec248910d050217247134d2181aa11bc7ca429b85321a5434b811509d205ec1a084e70dba124402c8d1d0dea03840b580df020e3f44398873f02521414836811919d2346c26b910d05020a2c79f87150d22373480d86db035e055436a918505352a5e7b182be853738947148e1f01a600e40fd8064853305ec1a08697022a139c36e84e90922016468e86950dea03840b580df020e3f44398873f02521414836863f023233a468d87370ff63f1c39982991a6d04a60bd812b02520b640a1901b035d0a6602c817b09224434140826702d601ec0268d1d0dba046414c8d5920ee359214cc05902f61244886828b04ce34741a086dd023234843e380db1a9e355c6ae8d7f036e187c108829905362a5a6a7c4910b91348636e847b08de35fc2ba8d4e9a3f187c3314d1d810a0a1c0634d1b820e037c0b58fd10e6e1fec398873f00f605ec36e8db1028640fc09482d90a0a0cbc13382811b1a347c6e98d211a3641b468e90778c3e11ec331506d9e9e3c54812c6510c71374e06f816b1fa21cc439f81290a0a3cfc38a807b01a63e546e980391b3e364c23d8f0b1b2d374e069806707923c826d8c17b0a9e06ba68fcdb11a42347c06d917c9b6336c48bf46f581c20d0434b811509ce13a408c86f502f633a46c18dcd82f60164248832b22191bd60bd8ce90dba041c348832f2036099c1458281050e156436d81af0f1e360c0aa86d5230a1bd469280f51bbd1bd622c8f1481eb034c0268de51bda37746f48ddb00720f9c1ac807d036e019c387910f01ea1bd2674c0e905de33962ac879c86b7037c6c140e18d2e045427384e900b21244070835a8b9305ec85681550ae61a44841845f095d15d6348804320da1b6c12b90770da90d6e0bd8dc71b020a0488640e182f60d0434b811509ce1b742748059092204640838691055e0c348c1826705160a1c6e18d811b8a348c6ea81fb01a617240d7901b0aea0b9c17786d51b7a0d6c07045c98dba37542488691055e0c340a781551b7a03841ad908281c30194070871086b700e46e090251b99038603e81b7009e339467480650e1e3e7c7d685c10d5a17242e282cd1ba61e6441980e10df20d541ad83c707ea37328c3c0e90f3946161af804508c2027c32b83a6a30705ec1a0832f05ce0bbc1a0817b221a153c8c0c15d035d45fe6c58d9f1b06366403e826902d6037c8bec4751f2b01347ca517b87da019a8bcc0470b6e076281fc16b207e1d0409351778dd61b7a8bac47f0b860ec28b9c0c503e6007478d481b8916206a7dac1651f6a03f28b8c18105e20a1c197516f85e23d728b6cf630f6945ae04c815ea2d32dcc8b3ca790c022daa8b2c5850b4d458e4088804a2c31bc436a515f8c1a1ada8aec4bf0719456e1448248a2b31bc48abc2d10d71206e1b383c68753202440d439f873e007c1d443a186c20e828aac2b10f2a0afa8a9c4bf09ad454625f84d8a29f026409a815ca29b0e5c26c514b8726136a312c759103a18928a4c3970b79451e3d18f631fbd451610e8f48a287164431b5141834e0d3a89fc4290a3944f63a58844a2770dc426c5139826a147a89bc5950b2600ca88dc533223544d609a9133898a147a898c3010da9444e29491128337066c063512f851e19da896c781047d44ae40e8758a2530c3419b5127843a18e2892c84305663f3417251238ab21b8a890c21d05e9447e15982e4a23b01fc03e9116a23701ec03c9119831e052288bc5870c4944562478676a22712dc2895111809e1f2c7e28f8b0f8e002c0f4510f80fe11ec400510d8102031a885c2bd2213006c0e95107860e031c040815aa20b011404e510385ba0c7a6d8c0d50192034c6d85101876240dc03450ff8d4a076287ec03901a608041f48068a1f7165c31b50f980720f441d890f7a06e019a87ac283091219da2abc55721e7131428e50f182fe038c09d50ef8cb211a2876c5171dd143ae14082a89e33010478c50e982e20b1c07b501d81a607ec13881b72039439e26285470a391c8613881b70e414396067803b088a024a84bc64f212d) (ReplayFast.packedGroup 6 0x1c266f88d271b7e0b1c0fd8df9067e37d2088c2b710ee0afc3c9870905a2215400c8f51010a020c0c583410222043446b485985a2006405b80291f523d4430d885910be230444c82b1057e1e4c384891d03160d241a08111021a370c0fd8dc68223044469982c71a552476040808312262456085810d1a4d21661688019016e00a47d48f510c3602d4040808320e2216448181ad1226245409184f312ad2456041810d1a49244e6de8d81028a36fa481c61b0de202e401586b72192404c2a7834109d615ec2ed83f9078d235e6e588679b8a0b746de4859856e020c42c8867057e048c3c58dbd1bb63f3416382e28fcb1e543f248bd810202140418da11c8e08cc724489b897e148a44bc1a305ad223e00c802903a5220672282c71c6520ce84682c71b79186e05a8027020a242c45e861b110220cc838888f05a2235c44b8963024620ba447c8330c3638ec4c848339102186c45e890b004e02d408280ef016e00a41978833056e240c44d8897057a21dc4478fa092231e3415f488f8d461ab444786e90dc21b8c35b84df0bab175434c4903a046225c041907112c6048c72f48db82462582419c027016a041443d890311361ae43779071035e20cc476489b822a222a440c61b117a242c01380b5020a02dc0148083061a41c4488888102463fe486481af1226247435186e90dc21b8c35b84df1f520af434c85d5211a226c46d818f1bad226e187889b03c62452846c0831bb52476481830f12393fe63768ff899eb1b04042808305ca33d4846510d860a020400c808500523d1c885d0ff04c53fe605a8027020a455c30d8990910321ec44b830f11023fe48ab491192c623b448d830f0d720b4448850bd8eb2202c2d24eb1810a020c6ee4e8584c2399605b82aa9c87006401481d89c6f44ac3114e27a1a21aca6f6c939212e24da6f1c12312b5243e360882091e71b046f6488d92f6190c4c4488b8102020c4458de29067020c43d88db11e6048c0c78e428c3702d40139071020a1e3c30d88331bc23bca445ce271bf120ce48588bd111623b435582b701de02dc05a8081065e24441878e85059a389c17187a10f31186e05a878f117a242c05b888d065e186c8648eb08c37186c864890e8c3703bc30d81230106378a30dc6ab056e1a6c3608087010a221c44084b70a520c3c16687990f4220cc4108ee50b06190430d90bc911b02d40138105111a378637981a911ed223645e890b1c6e1e3c44681230106009c82c8de09c6f1e3c45e890b1d620cc405a80270f1e041408380ef016e020401480832216045c7d4888d024638dc4a288cd09ea360c692901b1bae00dc0648067062e40a271bc12301061aac15b878f09e2232471b88a29c631e54718488d9cca2232885d10b1cca048c0418de0a217020c44681231bc14346385883ca1631a6c360852709e2221c091908d05c523de2a7857c91eb021c04286470c9623d447b50838962119a83bc2b30581246e187891aa0e3021c0419065898a148a7fcc6ed11013996278888692371bb44884831806e019c7fc8830917b242c01380b5020a03bc04080831cca22f4832891b0d9a0572832c027016a041405b808101060cbc81fc307203b068c0ad48f5a12e23d280dc6ab056e3e8615f900d05993bce49f84f112ad3ace4a584f112d9246e48d830703460d3a758c8e909e223ca750c081010606940ad491b91fa246c04080831d0a062c0ab490f922613c4487830f11d1244e489830f11e53a1635582b7061e3dc245ec027016a0414732890b016e397436986cd06120c1c19788bc9ccb0204041811502ad22f60438019010a1ae4481891d117a0c3c750820d131641c47424e5d8102020c0ae4e538102020c0ad4e4f816e0aa271ec6bf104138ee37886b89c6f349415f8ddb0f2a07fc718c83d0d65389e0a28d909c4b09fc6e94e1f808a027a70ac78d058537b6323820d10863f341704de98392072c34c4dd580fa09a47f14dd3837607ca6e8c09f061202726e7c35f21a1373623d835d0b9a0eda6d8c5cd076935fe89984369acb01fc23c88009abb09dc0ba87c69ab3043407e4d4f8ace150a69dc17b018d115622a86d49a5b0d241564d2182fa031a68dc27d0551208e24284ac8e6309f41218721837a089a38ec17b05020d0c19746f58bfe313a2e4c5fb0bea312a2bacef30d65038602a80e08957161c2d542e79a3a031c04182fa853710fc21d8d92853304346c041298c7e194421840e180b213aa056c4930dbd023e1a0808f05a502462f381f2811f1a5c0bd8119022a139c674808f1a4a041c08c81150d2e139c274817b0dba03842ac86950922016468e906d011e348c0bd849100b234741a086dd012234dc0b580df1fa21cc43e78fc700f234b469d82750c3e11ec20d8f95002603341098d2f05b20a041974091892210e469b843f088234e469a857307e612aa047c6950d2e0454274817b0682139c36e849100b23474070855920da041c01b80c9015a023c6e7843f22f61c643f087110e3a032401b8091028606bc6ea856507da11d424d408f81c202b40bd83410d2e045427384e919d202242ac808f025103d625b8f02811f1a540bd83410dba124402c8d1d20da045414582811b8e37448568dcf019200dc0838143011e1c7c389806500ce07ec1e48f211c6d023e06480370922024404784410466))) (q (q (ReplayFast.packedGroup 6 0x21ae49088e510d622942778861129121ae303886a91cb17040f188a509de21844724921928221ae00b802303b202f4155892103f621ac74049418c0e183471a492180a6005c01181d91a9621ae435891f91f2078c4bf48ef917e0afa434c2d32045216e81182d110b621a2450c0bf1cbd21a6437805700aa370c02b8053021a34aa42dc6f10d6e408c168885b10c3016402a84bd09d1216e42d860b114221a443184ef10c1228645084f709e62482450c94109fa247a42dc85b11422294279894903c62392452c8ef03c625a2450c8a509e6228272fc60d096121ae05f860b0961216e42b886b10b539567fd81ec9ca70c248b5486b83c621aa728c0bd0555392e1928e4985fe0d42722c0571cdd38e60fd8e7a9c6b23740f189249c67004c1db4e2380b2015c6fcc58f0bd937d6368910a9be71c543e483d7075e001c0334ded84d63d0a37bc6f703d1378e0b5816d1ee1375e34986970399371618082f69b7b0d5c1e683ae9b5b09e40f44da5a0fa1f723e0c7c10fa1368679c83c699eb124c1e34ce58b2e18fa4c4c45712e70d8421845178a2e1e724b6c32519c9259e7bd8fa892c70c0c36a49598a1204aa4abc16b1f11251e0a7809a928b131c1b78698927f146478a493984e207b249bc17101fd24ce21085568ef31de43d78660924f247434c4923a192404c147854f0dd61aa43558bc511fa23e433980c702f615f248ec48f0c5e0dbc21947f1903a1fc248dc05703e600a40634915906e201c2d249038fd6052247ac2ff0da923ce3798f4491db184c35b48e98b0e1692471c4c50a3a206c27648df8da61b2c7f048db82f6347246cc6d302b123362c8909722b618da419c58f10650e862dd85b9008e0e8245dc591042e18e2451c3090cb202641304395870a0e5401948998c960a5c120488b808a028a43dc087010a427a35dc1111c761aea43bc6a120ed219e407876d04051aee05b80291f52044405c8087010a1aec30890970cee23f445689831312078c7468e950c3e3a6a35dc6bb016e00a47d4811111fa22b44c181e31d311aee08885f310ce1aec45689830bfa2642436c6f10d6d219e2f980b700523ea408886bb132222b43028601125e25ec42ec58f10b30efc2f648559f1e01a2045c08b121520ce30485b8846f1ab42c48efc8117022c11b89908e13161434e8efc8c47021c0418520862f00a47d44237822238ea045c8fd0c36044445d808b062e188c44a88990d3602dc04080850052020c2968123056e1b0472a8da51c6a08dc36387a705c60b1c7d48e508c4722ec0888623041a021471146239176022c18b88950d361b0404380850c4625144b68537212e259c32586c70f2a3f7c46646239176022c0888317112a0204041862312960e34499808d1b4a048c443893e8c4722ec0458111062e225404080830c461c2449c808d1b4a221c43b47098de613e427a886d124e06a425485808c4722ec0458317112a0e3449e81110102020c0468da50246221c4b0438d810e021484b808100560064328888a862f21cc4b9408b8102020c0458317207e022c44a431790b213fc42a4315860e394a045c8bb0d361b04088861b0a6613c404588f511d21b1c384874d11da048c25e853309fe13ec42e88df071a238c046814903160472045c4f10286159445d81110c360adc045864b062a188c8388ef302460c5c85846238c36044445d84f10d3614cc360808b0c961b1c3d382b70c460b8c09188988c471c2446d861b022222ec278831501160c5e18685a30c3602dc00c802901061bb4370866903e6075c43d43158d3614cc04582b70d56159418a8709062e13ec43343178d82192c4218819056e08342c388f319ea188c18681230cba246c37043158d82192c42180870106252c106858719ea1a2c09184b50a4624fa045c5330aca1a6c3608087010201dc0428083106621143ff84ff09f6022c4339097128e248c38484bd12b20e340918937011a3692045c2b70a6608344798e551c7236b47518317062a022c0a28f9708de11e42b84867828602040418eb3124e1c2425e8877071a228c6d24833810e020404286410c9a191c433897b212e252c1cb84688223186c088890b106622ea445c46908ce12a41d2483391b202dc0148fa9106623f243ec6570d4a1b52419c33f069202040418157112a21f444582dd1065236618288d781020214130825b0cae390a460c5a7117f202c3c848bd85620afa088c111121521ce1838081010621ca395c47b0e55228e0468938913737bc0a28d86910322b4300897a90f722047254833810620cc445486583520b5a088c11110ca21ea44cc70912c121ee11880b7111e0aa4838887a9123161c2d34887810e020c2a5852090fb0214758887d028a37ca43ec081010a362a43dc961112a048c45e48779bc62242439c1a702b5219e04380850c8e192c6f64865860e0204041901d05ad04460888859860e3972088c78f02211c2604380831135044616880191ea2186c04080850106044446c885d10f622fc47482b3057e1e4c3a58709122a21ec29b80b5010e062c0d681470246439c476470990ce244c1a08dca8223044416880b700523ea430d80b5110e1c2448181ac8e13228c168886500323d4404080831226042c384411185a2006405b80291f523d4430d885910fa215443981110e12043c42fc10b1a45) (ReplayFast.packedGroup 6 0x6f42de51ad895215e28d5c38f0b7946a6023846aa34f0e6c0e885bca34b3d8c45e51a3873611aa312c6bd0c49468627784f11899467e13e82aaa2871a748a1519d831e051a8a7c18f1849450e35e8643228544963609124a287161c3124e2fa1e213b2700ce2f0ace15bc7004b2f8d821af4597510389de13c45a24e2f9c5e15a46ff50ed96d6190c5b8477182da1dc2797c6551e5d427e247909e922b17d448a4df58d9e37d2873c0db054535760278d5c9a9f11cc6a74ce9831233a2856c27322053fb613b8fec9e9707f47a5470381aa1c0a83bc49721cd3ed632990768df3013c37c494187ba2502466c6d3119925660b789589eeb06942be4db188fe36c237ac5f50de93d7e1408d3a91ef1bac47b4f558606453a107c273041d213606c884c9097035c4254ef788f621222a2c1750a89210601b8840838b07140fa4e7983063ed273ac2831e2d22ee32988ba8957190c2554e47851a024267fc17d2159338e17f8f5499c3193c8a145178306145a124c287049125ae37486b692871bbc35c48b5830643b240fc6311ebd112e37486e0847f0a1477b414991a61a84320807f00f201f44a18653117208fc3c0844b0292338c36341498896250c469881f00f201fc320807d0ca622e411f877b1f9a25ac4848f690c3210e403d88b51cae39d40a480430a76028c288813512bd22d622589430c9e234c03c807f0c8201f432988b9047e1dec7e6896b12121e0435082251eea33fc363444b9286234c03c864100fa194c45c823f0f021a84316844b19c21b1a225c9430c5a193c469807900fe190403e8653117208fc3bd8fcd12d624247b486190da601ec0a4853b0a22257c28c8e471eb23dd20a4c07f00f2190440f807d117208fc3bf87d70896125c3bd8fcd12d624243a5878108721a844b288b5029246544af86bf0d8d052603d807900fa224c0518149008615ac73c422d886a10cc018836d227208b28cdc6cb0dbd46662e686f6a32f04d429051958da644ae09a911d8a3e261e34b82fa92d701ec03e911e92cb1b2c2bc4943930e250c46949558512031a4a1c6a112861af432088b90eb201e403e877d047d250e35e86410cae25e4895911c916b207c320807f00f201f44b586530c9e22d44b2823f0ef61dfc7b487d7089a0dc41bd894309b201ec03f84b5097e144c4aa5193834e15fa86cc13521b1464630386b6a25b06ec7d4481f903e195449d481f92f2190403c807d232224ec328898711724474896881ea323196449d518f864a1b828c6c5f90c9645928c5c27f03ed4626016801b03b146160dd81f4a307435c86951818862425a8bfc5910c9e16ea094c1290c7145f608488e4a2f73e44033516b86ae0eca416c48f051218cc33b46f7905a1bda49cc1b71271456e262855909c944ce2ac9132a29b1bac3714ec79d8e3b3430f8ea4a217442c662864918ed442e322864318e543e64f089c906f6274a873c3d71ee1312617d82431ead172662685c91891145e0758516a1cb1cd407e50d9897e147a7bbc52d1eed432e34c83630b37166c01950b18bb633d284fc6331afd423620280729eb7070c7ad4e7f81d6146c3ce496d83020bc414380e3065e1e74262896d09c939c673881fb1cfd41f60718fd6a0ef087412e438187be111401d80cf08e20d5c6de87c51f8a1efc3ee838109e6126a7ccc07b01be05ac7cc503f86ae11c4872871f203b3f141d74ffb8082100c0394ff98c92169248ac6a90b0a24543594fe185623bf26d6c5cd1b593ed628c813c9f5b1a3c276424985d209227d0c1d30b793e5e37585809f1f1bac86c4f8982e63f427b8cf7107c60fa47704f719da20fbc769415582aa1b527a2c54b09611be603e81b70df13c2634984d89de7016402b85ec92830f544a04eb38b1e16e21a5c34b21953ac61068ee49d47016402a869309d93a56181813c9d1b1e541614e6781a607ec13588011f2a1c3c00180649cbf06dc7a14e458c960b0c71ac8bf0b59388e1388fac9be73f540f4497f9c6222f246ec8dd12ef153c07049698cd21b8246ec8dd12dd257633e82be92a71f247e28f3f0f8e00247e848dd8aca23724a4c7910ed608124a0c3cf1ae524ae2c386430b4d24962c785ba92431a4c274491f8c2e18542c785bc922f16142d248e584ee1d8a46ec0bb09f613bc430895291a312f48a648b7885218da454c2c704ee3ed2452c659013211aa450c16b1f2d21ae6938d17028a349242dc64b0b5920b600980052201133e0ec86570da902ee454885b10d6125c02c80530176133c207860b123d1bfe15886fe899f02ec435805900a6005c01184cf03b224ac1e983ed1a91133e02c8053099e20b446e81e31c462492267c607123d02ee435805900ae22944728e1d099e125c357805900a6009400b80231142103c204860d074e076472286b5002e008c0ec8e4505a6041c48b80bd055611c406a88d100b2015c02a84e91be61f9c281856f12420a5c73388b71e1202ea490c0571cd923e61ab90f891cb1ba435b88e50c1a2282472c05300ae005c01181d91a7d234602c805700a60f4c1f68d5490d7038442d886b114b21844a6486b80b20154274886b114324ac277896e90d71ba445486b710d6228430588f912fe156445248a180b2015c02988a10c1a355c74f83db1255229635684b50d3e23444bb895d0562161435f907b057d)) (q (ReplayFast.packedGroup 6 0x30d43028aaea4cf326c9328b5699031afc35e8c80a4cb47543d886ab175547561588baaa35f04d432a91af23a92ede34f870110863d8c7b49113117a2eda931c6ab0d522e9a8eac13524c219548ea85b90b7e16540e951d5826a4984096830305d6195430a891f03a6496c15c81bb06561b648ea83c505cd468e32a80972345498632a801f012e0e6c8f64237995a1a845df8cbb168a08dc65f525fa446496292ec4ef18a9311e27984f7188d496e7fe81d305720bd292ccbbf09de2e52881c5291941302e15886ab05952fee34a859524592ad62978529194527764ee8c0a8dff2eb46088ab50dfe2c025a2cca3096e323a5a0cb41168a2da42778b5896832d0488184fb167d2d065a084f516a1277627d8bfa93ab2e8c27a8b8e938b27744e284ef13a928d609880831eae368451a9244a107020404380b92105495e92182f4990b149c6425253a4a649128ecc083005248b28d7c0bf23b212c4231421fa35e02f410f92449f4300c400f85931f414956246848f24712d7e35f86bd16bd494e05e8228a4a329e43028b42a49f17f45b7524d85ee0be40429242a49714ec8d952498106021417c5247897a1a62922c303248600cc098922ca4870ae415d80329ecf0be40428f66a4831a84160523f864a0d3a656c6bf0d7a32b28f6d1ed08d148f613e82289ecf1bb41928f6705f248ee14486e0a46f1b2c370522585ea207c34c51fd90863da4777511585622ef286cc36108653d5e352923a9d674454322864715e531e66558647160931de666864716312bd663b86450c8e2bd263bcb170c9a31e25e5d1150c8a319a58ac647161520ce1f584488733195441942eb8d4a19544b1422d85d608b48d98cbd193229746118399031e1ba4371830d179228ee38388bc930b1a8422a422d845a0bac65e8c99226a14bc91a86a119561afc1cec7011ec60e72116c2eb045a0dc465e8a3b222a261464c4a3b871e32642778c52930b14bc35086810739249e45e8bca88ab2084226c7b3067508b6175822d236632f42268a3b222a2c5452e8c77184602340c792310299113632a8454873b22f45e4422d85d60c0c1ce81350a3e1a4c34b8f570b7a1954116439d997a113421a848f24720e7222acc991d660e62226c6551d6632f41cecc99073313c466642eb8d4e48dc25f851f197a0e7426c8399199a1ba4371892705d611521ccd23d097e436426c91fd06c20dc491a84bf0d4e021c2098cc5162a261448a8cc921960e649128045089a31dc66ec08d19b9432e01982b9219548f686c8a5c873b48dc25f91fd0d4e45441cb8361073a10cc79c923b8572165434c49278dd21b8c91c82ef124d113651d92350d4221143eb8c77162a113452e511598ee193458a4a3b8a6614c451d4eb39d66445291cc6e90dbd445637486e30dbe0cac88a52379e9e12f42725235998a192c58a52339dea20dc34389108cfb19f447752318d421d243a68f630d8e48be34182bea33b14cc8ce4a558c96488a527ca4f194614b452a4a4f8a4e14cc527522d85f60bdc1438228944f289c504852d16b5289e2938533140d28965128527144d44ee34a82f4889b023489d844ca457230416152298a7227b2913d227169614e450452278a6214cc5015225897e011c26c52238d422c3a8d7d1af04512bde57b852715f1290635091f3174928fe51f85270a5a290251fcc7d0a6628fa2bac6430aea23a237fc2970dfd292629b8a48a4433cdc474521f8ff61f2a90ec1a302bd46be2ca91ae949314a42978a48a4371a7c77f52198a5214bc5ad52178a5214d42978c62a42b00b41145195855e0bea116d195045a123c8cd5213865a1b8a7eec5850d523f72908c2b10d5a1a2a592c6a91649483e35986a916cb13c45b2520d917e0b0a905c51b0d31482645e8bbea4070c0c09a9202a40f0efc27252058d5a1a742fa8fe8a3f71aa48fd512b860644aa746ce8d0d8d2bb63218aeca407147c638c68f0da92c3e8aa86c695e32c3c325864915e12c3e587864d18e12bb6323864515d928d602a84ec946328d49018a310a622902901c5330a72316251ac5350a5e14dc51a52018086027288cc18f20550ce63a687bb031e0c047a482f502420c3488c833901120a4c13051ff8d5217f44bf51fd899a04e428f51fb8bea1aca340c7930f2a1f8c363868109a518963228624a3f30d9c2458432880f101c020840ea3ef3d248fac2f5030204f28f9c6bd0b0e190c8f8cf370b4d47be24184b0959318142fd8ac8a3db10dc241846a93832704621850113b1270627d84ff138147ae0178436a3d30e6426c51e7860a45825b6c69b0d3a2db28f2c6e90dc5478e0618104a3c300b4017822f018a10da8ecc02523b1477e35186ef0da9445e3219116a3bb065c06351db86e217cc47451d9817e10da8ebc6ed0dbd47562c785f0a3a71b0443b51d189a620363f1880ca39f3bfc88951cd86de0d842dc51cb839606f42dd51c989e213d4622507b856241ec45e4833871e20ca8d9c325236525764108701106e3d8c4ae86b2a38f063c0a64eb38c0e3aca77ec6ad1df947163c582be8c4b162431251c380660aec8e0c4c90d3103b626480eca37f011c0ec51bd831e22f48b6833aa377180477a51b9803e07628dbc3bf22b546d601180bd045d46ce37686e2a2c31a8c8b04237856208da8d8c0c10361451e8a3911ea35f) (q (ReplayFast.packedGroup 6 0x1ba435189630c82049c05f82c116be1a8457884ab1786329c2938b0e89572bc447786a10d8e1c043ca8809117a2f245c98bcb09560de45d54b5f8c822d7c5b08b7116d62d0c293869d0e0220245e584ef16ad0b0618181351dfe3c0c34b82c10a4644e417c80870abe0cac05d80c691df149c6558bb5178e224645e88bf112120ce477889089472d0c27e89a885cf1afc35e8ca485830ae41768b9e817f2edc37486a312c61904093830305ce21a484e81d50946048409a80bf0656112c37182890a760bd415782c110662bc635f86bd195520ce29786a1108a1c043f98f63184e20ca160c6a119021bec16044a392d61ba435c83031ecd0b9e5b88bb70dd21a8c4b18641024e1af47d08121026a21a484e896b0be6075405f832b0dc614ec173869f0a5e31ac57842e796a62d3c34e852723e502fe4b5860b0dd21ae4041830303ee0b9c05f84a30ac20eec777913509ca045c08a896d098e375c0af8409008a4912173c96b0c1619dc22582ef01760b9a8cac1e30b9d44d6374844b222b125437142e7825a0c0c1734fa18dd22edc181886912d61ae47b3c22d1eb63d9c34b82b9057613a402c83f907720fd47a784650102025c0194f678606476491682fb05ee008c143832d1dde031a7adc11502b13c0e77f830323b248b417d82f700460a1c19680c69dff157421085209ddf1584760c3bb09d53afe25180c69d7b1fc4310425f80b2097a75cc3bb0ced3a8e4b582bf0be623025fdc37109b52f2e26d91db12d52f1e2f9896a976f1a8c37481270606196c36a4af1a3e62d72576caed15e12ebe34e91f2973f112c144822895eb0a344b349878b72011c0e949018c1a25aa175c4fd1871049e3c782eb024e2d9c5ab86e91201249e32e853b24712406277915f168523fe14490aa9033131c34c4435891a10d2345cf690a1d0bae11682ea873b01140ae42eb824e1e3c34586e905d625ac51a860d0c0e3acc350839d0d7a1b1c3ca8819106722f45da48198d421af436387951066206464b84ef189d206620b86a10d7a210c40c88450fe61b1c3ca85890c42197491c853b0a1a1a2415f4833917a2e721cec39d0d7e32aa1ceceb30d420e723ebc3950b711bfe15782be8df7149c641468b824e1ba417586ff0d421e3c65e86bd0d160bac1168a348d171b1c3ca88bd177914f629e8c8c8c4b0c947b3453d8a6a31b2224c48d0865049e116812687cb1af4410437d8a62317a093c12716e6049c1b9cb67056b1e3c11bc4f116ad087e2c78e68824f087c1f2868b024e32ba105d0490bd1049e6568af50d421e3c51a88450fae20cc25b820b046e0dcc20b8f030ace11249118ae106fa1a8457a8cad0e023d8c09382b5057d0dce3508af50e023d8c45e8b9e846f1e3c51a8cad1066082c25b86a115ea21143f9830318de2edc78181210a76261c11b420b95ea1a844934127896e32b457a88450fe60c0c0a182d9173e23fc4808eef06e6105c78181210a7614f44c38127178e1d04312820b0df5249e3808f63124d20ce3c78c9a8d17087c345878f146a2f2c41984f10f1e320a419c6a1155e1c047b188bd175d1a2e10f83e5106613c465e86ff096e1afc350878f146a0c0c42288430fe6206463684171dde04845fd868b0cf61aac3548621177619743048e69877e17a2345c6a10d7e21143f984b71dde0484781853b082e1c047b1884306061a2c45e898717751a2e2c486250d1608248ca4c9f8a1e322e29d86e2930f2fec30483bf0bda13947ad898690671e3c51a88330d421afc3808f63117a2eaa63cc569067531763c78c8c946b485c51a43e587ca1e3c5a04ae7a49614321f2c21f0f1e0f9457384f124b92b9e6608aaf242e1a8437f86c70f2a22f44ea43e58f1e0f944198a3519022b9c9118bac95cf13ec61b43e5906628d464086a118b2323c5d18c3118fa322c3558417108a20843eb883707ca1aca419c8330c9a191457e483398ba191c57343e587ca20ca635ceff184d315e00e8aea984f12dc4154bb798de2d146518eef197d2bae04f815c955f1afc35e8c9e946b28d4298852718ad28d662c852b18f91fb6613853118611bfe37f86450c8e2baa37fcc6b0c9a2c2210fc21f045b156489a421f8caa28d41c78fa105d61bb4181878f24c247b4040821f1d4616f484281d324b604840968023061a0cac06384a308c6104c1168c77195a2dcc37f8ab5176d08b632a8a35071e0bac7d0926123da020410f8ea30b7a16e40e9802306064214096925b0656031c251846308260eec36c86db029e04841cc91850be61bb43c7869b155e08b45af9219241e20dc3f6911318f22082116c2d5045a1af473484f109a22c54748d115248139a67348ebd1d223afc75c8ec10ad6173465c4aafa4c62d5c2dc85f3155d3a8e18186950b2a0bd492286db1d452abe8ea87b0946b1e3c5a08aaf146a44cc9288c77195a497a928d1c9155f28d4899830317f62aba8d7c3890b7928d632a908305d604d493091af071228d49284c47988e2712933c4f109ea13e44df52539932191c57f4a3586061a4c34a85950b1e28d492986db05e9494609a878f155e494463b8cad1682497e55a925ea4a304d48e48aafa4c20bac37683030caa1e3c35292670be616ec0e9925b03763ccc18686d9096a17ac55786ff16b12abe9338c810d36498c92891d5057e1e2c3458c990b12) (ReplayFast.packedGroup 6 0x132427450a3808e428a94bc453095d4a5637786b6a1e715648794ec38b9a171476152938446085405f4fb782ee020c7db529182ee04ea947c65905594a3626e8de88e4f012c393528b9ef607d2944c5df1b9d4a1e23e8dbca50b11c46de5283810a0a14063528188ee0d741d750c787ce110486341cb8456089c0e58636a4ff164431c5275a4ea1eca645c30d191549f60698068a4f71c5403352798b2e449a7b2c8bd1eca051a93bc30f24e549d63d0927385660b8a7e9c2b705953cde06881911fa6019a76cc3d11db1359e79b8ff89aa335442e68d66a4e30adc18782caa2430c04890526fa24e087489d51278ca6449a873c26f21cd42b60b690aca47f1bb491f5193813243ba310c6430c4129263799192947f292451f51a78cb2469a474c64311d1452632a91489f6b0c047da482387f2208a92fc6e924bd482632b920896db1a845b645078d7e141a7f2c69b1fc922a602788a88e5701fc3954fb1809a3ec26f1c1631bc54206138908092a701344a94f938b9a3e4c6d6526d87c600e4033526b8ec21c54226c065000a07a211cc2391c2a1132934c2a5018d498e2958700a4bf1b7c14786e2a4bb19d4370525ba1ea1b9292ccf651fbd4946370828916120be4074813c8843108428e524d85063482925c329064e031a46fc6eb064e1b8414188dea47f0bfc91f5245999a191463d523b808201ca91ac04502ad488631c9219847e17c2615c081010e11a25fec307034e057a3f6c7ed0a5e14d461549d593aa2ff290bc4bf09861e72907c30f0e0d48262ca81cf0b75472e8e5822ea3fb05dc3ce51f3826605728f4c17b02ad476e0198131249947660d2857d02ae145c26b423d841a08f28eac4bd23d1455e041808505f5428e04390a2a273062417b4f6782663d9a892c27d050618e288ec27d044d30c62c885bb1862261e02385b8837f1a540df8986a21305fc0718104a20706043ce50cb805a4422851c3610065419e7e8800910013ce630f821097170db421849d593aa13ec5c547078e0e0afa733c491078d112626681331cce11242914e678a3a147c21981331e7138e6097851e97172e2c5c784f1172935166a28e391cdd311e0c484ea9863164431e8ffd0b7526fe08084c909d9227646e889c937b26fc4de84ff186126fe27c84f1137d27160278e6685d7311c4e282eb191d3ab66b48ead03f63a62832c15f02ba065c3ce4f038132119a601c6a122492ff692c8bac93bb27746018c1109de306a4eec9dd09ea13c45fe4e8f857a0d8a6afc0c3036114f67818e8f03fe357a1bec53d0a5e0df27f0c69901ca13a27d0c1b70ee132ee56381e319753d9e266851e9e0707f41008d50804b0c242c88653043a18e40128135223a1b7417c40258b22194c10e86390c7a123c7b38431004a021c1848f029eeb0c2482f4f679ece1644329821d0c7240e44514f038ce2031c1968f029ecf1a9479ac6531e8d0c8619090a29e0704b417c4eff8ca623ca748c2830dc138d63008a7095f702fc181854f21920384196832b1cba2bea120c4b70a5209026ebce35057d32fe27490c509c932ce2fa8b6e995b04d42914afb8dd62bec0cdc5790b02154c0cd46218b0e18822fbc5f7199532962ff8601153d3246641852b18bd32063008a9898ff069447b468b8dde153c34590c898d70c948644c3f8de6069c2c04bb7834a40f2345c9431eea40f42be42418d16210a0a7c14f04812ea63778f7896c71bbc8ab4b3386060cb409682f6962f0dec1bc8c2896130cac91d82f495f712940634ad589e2324a3f8c6210fe21442557c6bd0a5647f233ec67d0b4d166e34c85990b351bee59a909d166502fe3c780be824f104c83240bf8df6049c55780bf190e2d8c1168c9d1772049c65986bd0d362c1c3238529161d2abe05f86fb024e13c4557822d10552abe5a98ba50d36324435e8afb0c8e2c3a05fc6fb024e02fc66346fb97522c5c11686fb155e1a745db8b0915aa2c0c32185870a5212dc56e86ab1fc12ede37d8ba9045a2abc881864b0d3a1c047b182c316cd2ea637d8c8c962f1bec05f8cbf0c86323c1168ab5155e1a745b48f3524112b6606d849c8df71bec2788ad895c31a542f44ad98df614bc116869d017e32b45d48ad9162e190c3808f63117a2b825d4c0bf045a32b437d852f0d3a192c3808f6316e622f45e64afd9ed2309a520c5610dbd1bee1168127176e1bec6408afd187e2c7c5d48a4118bb180453e4c3f8d3a1c047b188bd16ad2f2e27f89d2976f02fc64d4ac18bea18045604afd8c96190c57e47e58fca134a5cfc68b0f152d7e1bd837918592ade8338804817f02fc0938cb5017e32f405f822d16ce317465086430d7a14a47484a97954a14ac55b48ef8a5e2d5a3c0c12102b112ae91a86470c862c42251c3710b550e1e2978af685831af4910414f8f02203a05fc6a3024e0c0c3748bb712c6190405f86252366020c0908135026204b429d80bb22b204140a782c1070e211457884ab0945211629786fa89571a8442287010fe612ac2778c82905714bc2938c7e8947128c2978527185d128e35084a30d7e211438087f3095720ac3448a9689472e3461f82b10d7a49021c3d15909450b0635184bd09b647a44b583872196184a0a7c325226a112c09a86e906061adc305867711fe0a0c17a83510d2e053c27483f907ea3d3c23240bf976e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c42a4e7980fe11bc39147639b020a643b14ce982fa146473c879d0db6258a5dbc05d1b1d25b61998d9091f309bc2e183d508e20ed480f87ca89bf3f141da43d9830a137c082801b07a60f6c1ec8d991a2e42346ce44df9b1e045c1b1c3db1a2d017602e8d8520b204540718d8302da40f46c8405d82c605a40b38d831b36364426f8cd900ba4afc6c4405d89c625b46c58d952212045c68b83db020e017436e8d9e80bb01746d8800721ed017623f85cd036e01f413c8055009e33647c983b103f61f147e287cd1b1a361c38c805d0f8e2edc083811511f2019c6c28d93006a058c0b481671b06366c6c8808301c6137c7998ce906c600ca02ec0d100ba361437c80dd20b12ede8848d8302c605b46c28d9121862edc870535b9b0e42d46c7482784f611d41e384e30b82366c0ba86651a9e1fe44135267822e363a5f3c5cd06ae11fc1db42e985d20c247ae49cd87ea42c24dec6bd17cd0bae17589bd24ce140427d89cca6b313e427f8c869cdb13747bd4dbf821a043c6df49a3860239b24cec99d13452f9e35f86c117cd38ae14d8e2a9c5b4d6471684411b314d66222843b1b2d4d5e16e82129b4b03546d292a0a08b1a94822535588e215bc1e9849ea6a7007c1e3535188ea40429a7c16501f94d3602383a690630324418534b88764a8430f93498fb61f3c20d52a188764a829a3c27903fe1c8a808c0d507da127c8088066a68b1a3473453438d460b54683534186c20e9299fc2751a3d3ab67ca895300220eba736cf4903020bd20cfc19f0af914f629e8eac9a9b14bc29989ea9a8703a409d4d3f9a9a39b469f8d4d1cda350a69fc1fd1a7d35d61eb83cb1ae94cf60208f1aa53f0e94018929ea673007401883a4955f19145575327831e3dda4c1c3f30b7122069938881267217cc4c1858f016e00a47d4885893074c9c45685fd13054ce64979339264d4cee320887b11194ce630288ac9d7b105c3228ebd0a194cde1198e06a66b194c43d4f078cb23c1a672c087010a339288cc53322313dc62f983dd1ee1226e44d8dd89cdb07fc1008e6ca6670b7419a50839f8a4a026a0c65521060e3c6154d199a8234641198d42a66344b449240b5816e02d4045832ea65f3f141d8532d810a020c994532b810a020c18082f8a6530bfc17c5327978e2642974c59725d125264a482bea64b00c401782bca64719542dc4f098b1e4bb21cbc3971e124522448c643112146d61318265236a40ba990c301048a0a0417d8181018d4c7e3628c138c0219f2512ca250a6614b460941398b2200bc10e82bb224e425c7a4848f027210c298ec085010e425a98dc21d0602027413153198ab21b7a688c37b11d1343666a8d0d1a214c5e34886d10d9e0214040915704c2022a686c3d71a194c5695592fc9beb1a443688029010a006404091571bea022a989c3fd09d14c46324867ca61f1a1c15f530d8d5625fa40bc78d11791c2e3858816a6171a943518616a613192c33e5307834e15f28d0cf8d0b491fa686490131f1e0c9c1948fd88eaf1fa43ab510588ba441265bc585217915460cf85510af90b0632182c0992b32548d08cb6a60713d4981530598864684619530389f6321a980c4f109f2276a97fcc930bea325a7c2c0db1f091fc632284170a561fc297ec5eb0be20efc30b52fb8ca64be62cb8638a32b1ab48ca4fe79fce080a97bc17d23654bd615886ad03c60afc2e788110f154bce2cb86690c714bc629b9240a5df1a9c7834e2f9c5e1492976d2ab0be14bae192834c843308647a452e98cd217a2973c0311f514b9632b85baa49b125492652e38cd248e2970c429232d4b7e2b186e2a5bb125424690faa273060c89c4fd38cd217aa741c4c5171539ce0f18fd29a9b353473981fb1d054b6e0698201255d064e2b58192a5b31b4c0ad52d7806200a4011801d0606495a96ac6a70da91f061ac841b0f820e0a01ec03d013d2ade29484b70b0e0dec7fc8417156d482e90582faa5a7194c10e82f905ea1a540748e790c7916fe32a85bea5a302141448fd8a59f09dc0f5519988fe466288ad1150ced4b36144822ea5971ab40f192708e1b3b94187870c9cdf3a1c73d81fd1cdd4b26376924b0dc54b1e34f85371041379e6f38d949bfb4b1c6c44dfb803e3c6a6f2cde5028a37ea6f3cdfd028a379a963cddb028a37c2961d2c525862b42962d2c5159a17d456752c58bfa180466152c3998e17e466546038c06331a18bc317018d4b06100806ca57f0a2c4b352bd83f649aa95dc5910c9e449481d50e39bd2089a79bc18105e2438a0f9c16502123cda0e1c1c30bba07ca95ccde91eb94ade2ec8698a56b0d7423b83b0a56700dc03350d989064362958c1d51a510b8e15b82e2a1cf060c09d438b808e00cc1c5929e9b4701f403d8da29f0b09bc7c290e69f9f36446c08d831b123f3c6c54e8f806200bc7474fef82ca3fbc07b52af84d20a8a956c03f03b2074c32b85b8a557070c1428fa8a1b74a2c0fb80e721b54aa688883b1254f00340098f42a43f487c330527f8c9e49fa12cc2cf161a013412c52a58852148a951c54b0a3d48ce14681f68cfb48cc33d867ca46748cc35952a188de127294fc04703b52c3616582cf02e23f42580c48d0861267e34b84e6933b4a7c4cf84f11339268e5808b0d09e6268a94fc4ff09f22be294ec65122c14a6e217851ca533) (ReplayFast.packedGroup 6 0x2c46c881891b364edc0c28d8103020d6c0bd8d8501a203f43a88d95138a360c03d901f1b12013c0b08d87114241024e2c48108f2367c4728d969143407c6c480c104e209ac7d24751816236440c08d8300f605ec6c280d10312366c0c28d81276e407c6c48161018211f44e288a11b1a09c46c58ad91b0d03f61e483ff1b2600e48bd8f88816304dc6ce901f1b120584060827701fa36040bf818702f2360c6cd8d8500f6034472a80b11b1a1d446b2874f20a9359680f8d89009e05846b288011b2e120423e8d9f1b2a0fe4472c36721611d4619882aa8163395407e8d8102f2361406881871b36407c6c4816103f60ccc82a80fd1b0205e46c280d102fe360c03d81871b36407c6c48277009e05843a8874f1f8e2004058847d1b3e4d5c6ca40fd9caa407c6c482c702c203f480f8d89058e09dc0b080c10e6e1eb47c588e503f6363415583310639239680f8d89058e058406088e52066034c6c38fa59b162b646c64137a03e36240ff813701a236140bc817702f636046c18d91058e39547d28fed0e6e3cfc0028f8b0e2a4ea42e092ce826f4ebc80f8d8903fe058409b8d950b8e0f7495482771b224edc9d193b99f2201b209bce55026d4ede0bd81851b0a04246c04137826e365c03f93af22fb407c6c481ff22fa366c1f8806d0e1e1c4c3978d5d2746364209bd01f1b1207fc9d78161026e0f241f98d9300724ed46cf93b304e209ac6c58d8d0c660efc87a53b39caa407c6c4804f02c23e0c03d8d8302fe06049d953b583fe09e442a413786ce407c6c481ff22fa17cc06180c119b2206c2e093b51b2600e41f480690e1e3e7c7118d8b276e3d3c6bf84c5026e37a411753b78b2e18cc2f553b58186113a9d7d01f1b1207fc06180a922fa366c23c8d97275e0f241f48d93089f113c25653af8162367c054917d1b3611f46ca93af0e1e3954036517da03e36240b08187031205f46c0917d1b2102c605480b1203e36240b084811b36061c0c493b38ec636429d8c2c71b214ebe397876f0152407c6c48161275e36449ab8d9b030e05f46c0917da2fa36129d7c17b030a06046c28d8106b603e29abc0a90162407c6c48161018614ec23c8d9706ce1d8c0bf8d831afe427c30c8d8b036e4d5a9d2c3ef27494eb606b80d3275736149b88d16a74705840c28181274636029d4c06500d603541f483dd1b32364c7888d949f4b05e40bb8d811f4a360a6f6c17b030a06046c28ded1b014e9e9b8810b1b094e962398726a7470d6c7e85267a4ce3d429bcd16b1b25311e0c28c46a133395468b810726f13ef63fc87c89cab0a6408781791b0937b67de8d8295b3090c154465f80b222040638d1d04ce0a2c1408d8b1b12363403e81b71caa07a40698ded0eca197c3d783ef2132366430f8ad91b2d4e8613c846d0cc94e7e9aa87e10e713dfe7bf8d86a73b0ff46ce4dbd88e21f747e28dbca737002407b4dfb87f637ec7865399a6f607d29cbcd9920e70fec9c3501f81824d9a7a2c28f2162124c01580c69cab22042e385c51b2a41cc6cf482785ba04aa1e1cd9f08ea036c2e08267018a0efc1e18d81009a05c40078d89050a362c80f8dd4801f05c402682c7104e1f1c7d78fd5001e07b2413c009001639521e1c3c3104d3c7e6cf80c508ea11fc240847b1b3236546cd8d9707860efc78f85971e8a04a278fc3bf1e9e151c78f5395820e04249c9c1051b014e466c2811b0ade138c6cd847302d2150a9c7c2f10a2e06241438cd9065e438c6f48f35045d4e3630c822ea71700440098fd10e6a07a29c4c7c90f963cfc7c58fd1001e07a29c3c0711b0d419e3ee87d90e66419a9c2c019010e22046cb8d9d1e3610146cc83fd04d236529c1c053018d04ee0a1813a84e701f413987c6a10704546c7426987a6036484187dd26a9070e133826904d609bc6c58d890386367a9c0c7c71f8a0f4c940537f867e363a9bec4751b3d4dee0dd8d86a6e34dc49bccf51007e361a9bbc40500e94dd61a48d8ea6e7035403453718232363a9b7c0db093d4db69a38d89037620947e2936b0b8207d29b5c3d708fe0ed29b4c06b03fe36249b3d12d1b0d4d961ae83591b2a364c1fb933c9cbf01f472f5363a2e2360a9b0c07d00fe362c6cb84831a394d7e9af83c900e14d7e13c847f0b9a4d7487b88250cc94d760fe81fb1b3a361c68b93471f7636629a3c5cd08fe036c86c8d171b1e3c946c2935507a648b626f87dca1ef173423f8fc51faa0ec40098daca1b3036c13c81fb07ae4662861c44f21b141be06b816904551f7e3ef8d8b1c461d943d786610c32187c6cb8f4b8a323d3a3efc4910312014c68e465f814a17140fe8e230eca1ebc32f861f0fbe365a32fc5c504d6197a115c5c503fa09ac7e5807d00f6002c6c58d831e9607a4178828704621d9411587af0c3219827e5c26b009e3d0c7f18fcb036a06dc3fd8d870462362c330824922de3d7430c82ed245921562e28855268d1f7e0fe8161015e1f7c56cc48b00b217140fe826b1a3a362c71187651f3e1ebc3878d870cc218648fc844f1b2643f48378d168fbf1714057816104d6366447c8d9500b2122c1b387df2186364468e8d8b1c461d943f087af15b2198421c86190865430e0ba816d1b3614646c147df86ce122c78a84370872186424e90990ff61f7a846cd8109c6366a7c9cd8502ce3ca46c848558002)) (q (ReplayFast.packedGroup 6 0x14142848d991b2e434c75f8f148eeb367c0718d8302da0c347f78d89009e01ec07380e51fda0374017802d19b21a642cb82291b1606dc16e87750426187c6cb8dc520823e9c09585051e621b9a6e2c0e501c6120423f8d9b1ea636523bac07b1fda03743ba8fc71f4e1c94095847f08f614146ca8f4f1b2d08a61178dc5045140462f286989fe3107c16c938c8dfb33642f18d9f08fe170403d86990bb236741ee8bb70df93fb67f682671fdf00b47d445e38bc61a627f6c009004e099c7f68021018d3fb66c482791b3e09c46c5826b1b1a099c016866f0452090c6c34fd98c621a626bfc48f0c5e35fa7e1c107021e363c81e8d849f630f242b384730fc24dba427c17302de05d46c08d831b22213c083907c909f00e42b38473202102ce025856708e6035440087d9109e37b421c8f150a0a02ca7d2c475092e365c7168ded0c3e0d649a44f939e36345a79cc5c504f207fc0f487650f5e4e8272ac611258636723b7c47508fe11ec6cc8d951b2e021c41d427b88ea09ec3e346f9809e362c03e870f1002363c0c8cd9102e201746c0413b8e1e1f0c38883c9214e0fe41ff8d911b2a364c13b835715b2362c0db86f901ba04ec1418d9f08fe17341d8413b95b2362c8538d910e2a1d54387876f00120aac1548f17066208c46c28ff5041e043c0b382d91b0604ec0c84ad984fa2b626dec1fb24f925b66ca83c91b7a21323c2cd931b2a0d5c2388051010e0f2406a8009091a1e146cf896d1b0a39540299383205a40bc1408d891b1636442e68167265e09ca72ac497081125b624b937108111e16246849700120a0c9c184088a7f1ff43e68d9309424a146ca44a1879215bc06a84a11b3611cc0b4849b087214fc78a44a19b2615bc25083fd12da345c6cf8039021e4d42250c3c90ade035424b8d9d08224dbc25084750872367c8fc8f150c3218cc31390b90a2a361c6c5803f19b23ccc72381db1b1208c40fe81b70f0925b61e4856f03160354249805907fa176c6e78d171b26043c93687150e321d543f08ded010e3e4c794896d032937b606a84971b2e38b4237849a9acb124c004828327060064440883f907e367229fc5050a7d30a61418fd8938b07f46c38fbb1b39254e1ab847f079a17041d887cd0e3200e44548d8512a63624450935d1b19254e01c835708fe0f342e083b10f9a1c647e2805112a6363406980671b0e0a647c08d91255601741398d8a92a70f3401c88a91fe23612454c0d1021e019a450c5c1075619740048cd91b1217bc13c8d8f1b0e429c78b8d2d06920944121824d1b2203146c58577036e06c4258811507fe36046c982c703da3f0c5f347dba6fe42921b4c61f0ccd0c7613a8f38830f17040c381e5a31636220c3c1871a2e170423880d500a200242e68d9f092a0a0c33b86dd0c3236440f0902f018e362c04181b70ee2360a0f0c27700aa36040b882c71b1e39d47288d850662042418e87a90f561ccc9cd9040830f00249b88d85270a09a46cb848d205a4e0c6c482830b9a367a0bbc953075d058600f883e81fb11d407e40f7801203da07ec165009a03542b783eb20ce127a07bc267270502c616390e5259d002607b8d1700120f240588d99267a0f7c6c940f7801202c41f68d98815749b46c94009a03e36240588d99001211cc6cd81891b22061c6c082c702fa36140c1835b01aa15bc08581771fdd00260588d9902c203dc6c280091b2206140c081891b020d6c6cd810b1fa21ce43f0884c801302c46cc80d5001202ac07b8d85203e3624027816104ee41043aa80fd1b02061c6cd856b02ee42640ca417781820cc419982ab1b1903f680f8d890162366406a8277001d02ae0588d9901aa407c6c4807b0156360c0bf81811b02003c6c840f78162366406a901f1b1205849b8817902ee05ec68b8d811b060d6c6c8807b04ee0b1c72a8fb081ab035406c93aa8013170407e8d950162366480f8d890012345c9b88d8501ee0ff41fb8d9d1b2617142b78d9f114203f46ca80b11b32407c6c4804f02c207840f2904110021fe43ec849b08723c54282855b0a7e366a0f2c0fd1b2a0d9c80f8d8904ee09c46c88d8b0302062484f41e18162366480f8d89009e05840608d971c5a0d6424d87db0fb21f3c400841b04e209ac6c386191b1636340de8243045103de9b88d8501fa36540588d99203e362406183c71036007c1af83691b2e1194039807f0536041c0818d81115236440c081891b0614946cd850918510026004901f1b1209dc0f281e11b224edc9dc8dec8013170407e8d95203e36240618e550012364c6e78d9d03fe45f400093b2801339540588d99203e36240278161007249b49d9870f03c61cbc400807b0012360c07b817f1b01228603e807f1b1620b46cb48478072364a07ec0b11b3211c407e8d8102fe360c03d8161203e362402781791b0a03640c28d9104ee41043fc81870ea3353c6cd40fd81623664238901f1b1203f46c2937102ee05ec68b8d831b22035442340fd8162366406c939f114102c60588d1726e2361407e87390ea23604450c10b203e36249a793a327611d46058935b1a2d04de85a8d8681fb1f3409b80fd1b3a02c468b901f1b120f241fd84011b2a364c2e3916a826f02c49c38d1681fb02c468b80f99f76361a058c0b11b2205ec0c281811b0a36041ad80fd1e7e03e207ec1371b3a) (ReplayFast.packedGroup 6 0x6dc7f681e90b8e36740378d17018a00bc0168fc70f7e083c10982310c32075c21b85a30b6e365c6c9835d082e0f4401c8382883f07ec9338d1687b3004c1538d9f051a362402780e31b060a3c6c882891b160b740db82831b1a4eb40b680c500f63fb406e802f0eba3f547e3873f0f8e084c09584770c320f62153c16d0026038c6c1807b01ce03947f68cd9054e363413e827f1b16362420f875d0a8a1704711935b1a2e07fc6ce85d51e7636522eacd89009e11fc39280d501a236644508d848a8b107c3ae8013054e363413f8d89009e038c6c182811b2209f46c582dd036e039417e816d00f63fb46e287250a8a36542e68dad26b6363c68b80d100c2361408a89b88a8b004c1538d8d01c60a04072865d1ea61b9a20fc0e31b06004c1538d8d0502364413e8d8b05ba09fc6c481b702da03147f680dd005e3f1c39f82130256186430f83d98a0a10dc6cb42a781ce03940168cd9054e36241ec8d95202207d21ecc2a71b124eb41ec8d17005a0394073841f01c6360c07280e71fda00b437e81f4883f33641008d9d256e07d21ecc01b24cd0a9e00d82a703f64d740fe8d17107e3652153d3ad02da004c06280e31b0601ec7f6802f054e366c24083d91a2e107c6ca85450b8217149ce83c68a8b4dc46c2804f275a3f8c3c48e5f1b160a1c283c84b1b21107e9af8d8687b305b402780e31b0601ec7f687c71f8a3f8c7c583d91b2a17347198dac87b305b40718d8300f63fb400980c501ce03940178cd9058a0e8e1e48eed07e23672162c7230e4e4ed42e080391b3a373c6c942a79b8a013c9d6816d0026038c6c1807b1fda3f8c3c48f8b054e36441628d1726e2212c6c242c582da013c0718d8300f63fb43e384e31b2a0f6c87b42a7850e362c0db8dad1b9905b600980c501c6360c7f68021004e02940b7816302da366c6c28d911e524dc47af828b1b3e345c6c68d8903f6138c6ca83db2331004e01380210012031c1628d911fde362402780e31b0601ec0728fed004e11b41ec80130746107c6ca82a71b3e417424a848f0a8a3662153d35d1b1a363c85b833f1e920a9a20fc3a31fde36241ec80131b1606dc23682c51b22013c0718d8300f63fb406e84910916124c6cd8d971b3e05bc284861f0e5a3e1c3ea82d91dee4d9468b81fb1b1e42dc6c643a39fde36241ec80131b160b146c880e31b06039c20f8d950922122c2498d9b0a4a365c6cf816f0a12187c1d18aba883f141c6cc8fef1b120f640098d8b08da013c0718d8300f63fb420f8d9f092a123c2a2cd9b1b2e05bc9c0441f836e11b40718d831fda36b42e687651cbe1f340b7841f1b360d742468d968a0f0f640098d8b08da0b146c88fef1b12038c6c18fed004e121482e84871b2a367c6cd85cd02de397a1ecc2c51b223fbc6c480e31b06039c06a87751b32367c2428487090636546cd85251b2e173428483d90a0e345c06980d11b1a36141ed88a1187a040425390e08a0f360c06a8d990906365c2438d9b0a1212146cf850701f217ba283cd8901aa36642428d950b9a2ae21ecd35d0fb63632009cbb708da0b146c88fef1b12013c0718d8300f63fb48208fe30f8e1cb47d38f8b1f8a1f542838d9f07b2122c2418d951b32173420f80131b5a4d746c6937f0555107e23683d307610f660718d8300f63fb42368fef1b12013c8208fa70e5a1f542838d9f0f8e3f141628d9101ba00b46cb83a3045e0b644ac8d9b092236542e6835d07b20ec21d1cd971b3e11b403d8fed009e1cb43ea87c70e263f8c3fd861919c20e8c2848d9b092236542e68660874711b4017801b083e10741ae8359087236546c983a307920fdc1fa8d171b3a3f0c0ff806c8a0f11b406e802d092612542478d951b36365c284895906ba3fc2162cfef1b12013c0718d8300f603947f680dd005a0c340b685450eea3ef47d382c508da124c24a848f0e5a36546cd8d970faa14244ac835d05ba2f9c20f42c59f7a3e9c2a2877501c6360c1868fef1b12039c0728027005a336416285c121be17546ca8d9d059241540b68fed01ba00bc0db82dd1cbe388c09584770eba14146cb8fc7086e186410942c9801207fc9c18d16858b3ef47d385450eea038c6c1816d061a3fbc6c480e701ca0374017802d1b6240f41628d97203e08a47988d8b0a0a209a162c02f0a8a1dd40718d8300f63fb40b68fef1b12013c07280e71b623f8c3bb8fbd0f563e9c18680dd005a335c66c8fa10452362c0db82dd215a083c34c877102560b2416285830c8e141a7d0c04f19b2186434c86311f4140f62a2877501c6360c7f78d89005e03940738db11f7a3e9c18680dd005a33646cd903d1b2e256416e90559b163f64114503d9b06407c28f8436a03f013c30c86331f433e846c54db199b236c46cd84791b2e35fe6bf86989b6333642718d951b6211dc6cb4fbd8a8a1dd40718d8302da3fbc6c4804f00f63fb401080270012410423680c69b9b138c6ca4db18cee18bc34c47758042009c00480d5018e12246cc454581c6360c7f78d890042009c0048d9f0eea03540638d99090a121c2418d951b36365c284854497cf18641148d8a8a8b37347de85448eeb367c0718d8302da3fbc6c4804f00f63fb43ba8dc520821f1c3fc8fc50202407c6ca8be71b62364c1e4923b06c5407e0718d8302da00bc01080270012138c6cd85451a9e))) (q (q (ReplayFast.packedGroup 6 0x7fc6ce8d870bae176c34c8d9f01d6360c03d8fe30ff6199c30c82ad06023122076c02f004e008400d80131b0202441638d911fda00042e080fb01fa345c07f80091b1e02ac6c6833f065e490c41d8d9901aa397c6c5917101d902ae0098d810122363c1638d9101fa345c00085c11fda03749d681fb01560d046c2810920d649aa055c001025617847f680fb0b8203f468b80131b0202441638d9101fe00bc00d8021004e00b40048cd9015504ae7f693ad01f600042e080fd1a2e07ec72f8d8b0026360404882c71b22367c7e5812b00f60cc49b1412ba75a3f2c151800b1be61e1a07fc281050e36346c593ad03f6397a071c0fd1a2e03ec000809100263604026802d0bbe07c49558fa91b3a36346c5828b275a08046c8817101c637541878789255d03f600083bf270d03ee07e80fb1b2103f600080910026360401682c71b12179c9558f1f1f5103ee23680010042009c00480c71a3a0a3c78f40aba3860cba035cd911a3a362a000c0131b02037401780ab078e03ec6cc83fb1a2e0a6400080af01523f447c88318800300bc05583c701f636641fd8d1707e6364c01c801305320fe46ce83c91b0203740108027001203f46cd81731fa2000479f80d30e2a031c6c6806b04fe07fc6c440fd81f636640558091002636040108027001203f46c690a11b2240b41638d8881fb00bc05583c701f636641fd8d1707f236740098d810042009c00493ad040200040b88d911e52197c6cf40fb805e02ac1e383c9002636047f68021004e125c06a80fb1b3603f468b829901fe02bc0b2817102d636146c88d831ebe36349c78d8b02560fd46c9926d0e321f8424e8439127e38b20b6c03901aa369424e8d97087224fa095cd1701aa0f2466b8cdb1b3a4b0410087170e321e243f092db053e127c24e864d0ada40aa07fc02f0156004c07e8d17053203541e383c91b0203747e880011e7e11d438a8d9f025649b40368d891b2607fc4e68d9c81fb00bc05583c70792004c6c08fed01ba4dc41fe83f7274e36146ce8d9302ca15bc07e8fd11b3e1ce46b287e10ffa36342508dec81f7035401780ab078e0f240098d81009a3fb40b984730002345c9b893a71b0a419c4264001805e02ac1e383c9002636047f680dd01f63f447ca8f3f000249ea07dc013053102ae0098d811fda03742368491091612146cd8d971b3205cc03f80d51f2a36049d382991a2d02460098d811fda0374048846d0922122c2428d9b1b2e36640b9807f01aa3eba048c01b01563e4c0488d8d275a00bc05583c70b82004c7f6829901f63cfc38a92bd1b12177c6ce83f1258102460488d99005e02ac1e38021004e00240b6883b185240bc78f4091805e02ac1e385c100263fb406a93871a2e03fc07d829907da363439b8f3f01223e2c38a8d8900ce00140f640ff80263fb407d87371e7e0a647c583ed0e2a0e0c1538d888157004c1e480ff1e7e1c541078d17015636240488d8d275a0c646cc829907074eb493692c11b264a246ce431987f20fcc14c8d9d2012364a095c02d08ea04aa048c02d001205b413f80908157083c68b80ff1e7e1c5439b8f8b07923fb415380ab1b1a02a40b6420f81fe1ce43f083c926e20fec1fb8d851b32364c2b78ded0a7e36340b68d6526f902ae1e480131fda083c0ff8d9d07f20fd414c80ab1b31083e1078068854f07ec6de820f800a079a07fc0131b0203fc0b28d8526e2345c07dc0131b02037414c80fa81ff004c6c080dd01fd05b60098d81009a3fb406e802f02da0a0c13f828104fa367c6c48d911b1605c403e8fb30f8e03546cc820f07f236742e289391f160fec39b8d17053243a2107c3c70b8224dc39a893881c7038c6c6820f054e3622048c76f0122367a153c27f1fdd083e0098d81058e05c47f680dd1f661ea418f412b9c8e367a071c0e31b0603ac0748cd90256362480883828257004c6c081711fda03740db82c71f661dcc3d48ff506320a5c81987611e7e24da071c0131b0205c41868209009a0374017812101c604ac28282a71b1206dc1d68d971e9e18647e7877103f607f41078d171b3a0ff485843ad81ba004c6c0817101c604ac7f6807d0a0a0a9c6c482c7036e3ebc4ab84191ee50a9e7f680131b0205c4026820902420a9c6ea87fb005a391c6cf83830b82179483683691b2d0e0e01681f4854f00b4723820f9b3e120423d8d9b1b2e41b434a8f5281c7004c6c08171041201f40268fed005e1d047d38713208211b40718d89041e0a346cf84751b320a9c1e38f111e1a0fe46c98d1721fa3672153c28d1e3d083e236816d8042009c00480c681c71d143d687770e823f540db82c7041e079c14b906280273fb406e802f19b2038c07280e71b0601ec009816d054e367c141828f05120a346c68d911b1636249d682dd009e0e0c6ca84e31b3635fc6cb895908f23e6a1c1c013054e367c1468d8907b20a246c581b71fda006c1418d8d083e07a42e38d9d01c6360c1478d9105ba03940b680e701ba00b466c8d87070604ac3a28777041e08c484a43838036004c1538d9f051a36241418d8d083e0a246c583d91b1e06dc7f681e900de345c02793ad02da038c6c1807b0a0a0e0c388872508ee11c41d68d971b3236f478588468707141400982a71b3e0a0c14780e30512360c6c88d8b05ba006c6c6828d1b12107c6c383d91b1e) (ReplayFast.packedGroup 6 0x124c0068d9d11024dc46c280530012031c133828d05120a3c6c48d8b1b2207f40db80f70b8207a409bcfd50f0e212a07bd3711b0a01346cf828f1b22059c1448d8b00fa35946c6800d1b3a0a346c481fd009e099c9d68dfb1b32212c3c387831faa20048198473058e4232026c00d1b3a22040298001009a17042e285c31b1236540fc8d8b1bf6366406a84751b0e00fc0dd803306aa0d7c1b380f71b26365c1e4934a81ef3c6c8b99352809b361c07b8d99009a365423f800d1b3a3c3c6c983cf06ae0ec43e58f8b026e362413c816326be36349ad8d8f1b020b1c8538d9082c700346ce81eb127207f46c581619b1a2b646c34137a73201340068d9d0cba220402980010bde361c01f81bb006616642f440f9855208c418e40f7809a36540068d9d07aa035423f93711b0a48b49aa404d809a03dc1de938681ef01342428d9926e236142488d9b0ad615ec65c404d801a367444080530002013407b8d8d03fa36246c3803f037600cc1af836b255903de0068d9d110203dc9b88d8500a600248179383205a362c1408d8900fa06dc9ad8d91009e4e1c6c0816707f60b1c6cc81ed01aa3f5413d404d801a36744408009009a362407c902d1b1903e60268d8926f64dc46c28fab1b22059c19990731b3211d46cc88ab114e3e12026c00d1b3a220407b93711b0a01346cd8169026e36440b08d8d275a03e44254161809a366c9b88d8502d212040068d9d110203dc0298009205e362c7118e5f0ec203543fc8d9907f640842584137890200346ce888126e23614004906f1b1a0a049c1404d801a367444080f726e2361402680af02ce058c6c887df1b0501360068d9d110203dc9b88d85009a36349d680f9109636441158475272d03e6027800d1b3a220402980010f0e1e0c7ea910f03d2365c0da8d8706ce00fc019404d801a367444080f700a6002481793831b160a046c8804d058e363c09b8d80809b388c3b087ab0eba1f3c00080090ebe0c7c6c182d90f3a141428c8d9708f64d94424400d809a367c0068d9507fa0584858400d84d236340e180f91b3203549b88d8526b63604238816502160f4c0bb800d1d5901361348d8d038603e46cc80d526e236149ad8d8102ca013423a83ad1b2a042c833935482ef042c1e98176875b0ff49c34269a70e3c646c980f91b324dc46c283fd1b2a25b41348d9b0f0a365a1d1c48f05064e0a0bbc16502ed0e0e9b88d8508e212546cd83d30ad64dba028cd951b12361c135805101aa11b49a38d9f091e12546cb8d9b00fe0d741e98f9d000200240b481731b0a36049b88d1725021f3438c806d06b7041c082431999b239b40fa42c983f64eb400080090e2601b40838105053105b69d6849e80b7364c01c83ed092e07ec02d8da51b2e05b4208881a82db1c643f0870f0e5e0fb40fd826b275a000466c848b1036373c6c9853f1f6236146cd84e309ba360414c82a71b2205b46ac8fd11b1e023c1ad86991e9618ac674416d815e05ac0b68d82854f36040b8876284df09bc9d683db230a36249ae919884ff0f6c1f38d951b2612146e7413b8b2216f2071cd8b02ce09ca054c4891b3a00241538d9d1b1e02a46c6827f01f2345c135804f027636149d684890012043c164806d0e2a1c5c3aa878901c60ffc6c980390632212c6c883a3018e0e0c04181631b050e8e02a811b10ad0e0e2448009018e4d840558f8286330a3c28340e3a75a122400484b1113e22742b280c7051e36440b380e284ff1224004827f1b1207ec4e28d168277122400493711a2e04ec0fd82a79b1209fe14685dd123504ee9d6848904fe0c646c5870f054e3624146813a86334dc468b848900020b24036905905310b261f383db1b2636542ed8dce854f00040048f9f1c4640cc2e090591b020b1c6c8828f068219dc30c908084ff4dc468b84890012021414492d1208e016446e8d95053201b481b92811b2e20b431985c121864de209dc5dd1ba6361a07ec35f139902a66ce848919b20a0c05480fd095a04ae6c782ab0696196415440fd8bba362407c8d1707920ffc6c980391b1e39d46c280d1115204ec6c340a98506336487a82ab1e6a0aa2053c0d102563612052c2991b02220406a8d990012016c058883b1b2a0f7405480a5014e03f46cd903b090e015c6c482c90b8e4e2c9c483b081fb0a646c0888101aa3664004805b016220ec6ca83dd015209fc07e83b500ae171c6c4427f87ba1f243e68f3f0e323e240019368841f4dd46c240b19a2e03446c280b10257420c084c00100120412058cd8105324eb46c6827f1b120a046c881ff0506367c2e280a5016103f600480d51b3222049d68d8d1852367c41d80c71b2a120c07e835d1b2d03fe3ce8d8281fb0f748ba40fb8012015c9418d8b0e1e1ef444080c7051a367c23d933e81db15a4071c333032902ae0008029003200ac04388811b2e367423b8d950bb60fe46d04091a3ae45c2010c5cd26ba004e88892a7076d0006009929901fa345c00085c10122004c6c08fed005e00840138cd901c636241638d911b1e02ac052817302ca05ac0798d9b1b0a360c248834101d203ac8b88f5f1b1636340db81fb03d23e7c38783a300d902ae0098d810122038c6c48d8f058e364407e8d1701f600042e0804d1fda00bc00d8021004e002466c80ff0156363441d833f1b320cbc06a924301da)) (q (ReplayFast.packedGroup 6 0x124c6cd8d971b3e02f402ec05d02e6360205ec07d1fc61ddc07c40b19b1a01346ce8041090a02c41fc84b110464a3c1568d87049a363c8ef82d4816301346ce8041090a02a46cf800900b240bc6c58275104610e405280bd08a2116c6cb8d9308f6187c1ac841b0fa61fec3334041814a01346ce8cd91b2a05dc02080a91b3e038c05884ad030e04ac21c847f001a345c13e8d8b017a114422d8d971b26187c1e8841b20620ec20c3c35d06ae365c0da8d9281630ffc6c98357001a345c1ff8d9300720f2423f83b10f9a1c640584167895a3bc425840e383ca01346ce804102ee36540068d1702ce365c0da8d9307a236540268d9d02ee01040b38d97036a364c1ab80a91b3e11fc052800d1a2e012c1d88fc50fb6061c1558d911b0a09f406880e2836b0ffc22741879b2a013402080a91b3e11fc6ce8177014a003468b800919b21f6c1568d871b1e3644128824d0aee12c40d883ff022a364c6c08357058e05c41db8f411ab1059e6ca804d008202a46cf847f014a0d740b383b10f8a3f1c15582ad04fa08c46c581b70639059e0068362808305dc6ca80a5001236640b38d97036a362c042902f205a36240e180551b02003468b80410e0609dc0c3404182ca05c402041b59b2a02940068d171b32059c6cb80d503c23dfc6c48271036a1c0c5db8d8083c3059c6cb8d951b3207840f2cfeb1b110786052800d1a2e40643e28fc701aa06dc13887032072363c6cf8191063a0a0480241679b2a3664238800d1a2e0f5c06a8177014a012c0b381c31b160aac6c782811b22064426f827283870024728902e82cf05dc0048087205a36246ca847101aa02940068d170096059c6cf8283018e008c02a8d81036a362c319822f064a07846c841b588e2003468b80d50096363c19f8d9103220b1c1398fd51271059e238800d1a2e0f5c06a80a50096000400482791b0e363c1a4833f1b0a36440b38ad91b161be41398fc50762001c9ca8066830f4dfc6c84177818a0aa40bb82511b0d05de06282ab017b33641a58d8e814f0f5c9b9404180823642052c0a51b1217040268d9d014e40e46cf85cd1b2a02f440d81771b32208c78890ef055905de053919f009a367405390391b3e02946c485cd1b2a170405e881b1b2e003468b8d8b0212364c6e78137818a0aaa084c61f092e11ec01c83e31c5a1f042d18612817b0f240528d89009a367405390391b3e09e4004805907f20fd46cc8d93017a40bc0848d8b1b3601f40594109801201648178d8b001a345c01c8d9901aa02946c484750212021c06384e305020a6437c80668213366423a80d5001a345c0048d971c5a3e941ac861f0aca15bc20d8d850fa206c4389810724d902f6248848b1b36365c03f80b2814f02946c485c1009a36740068d17014e42cc1548d9f018a099c140827d0b9a362c6ca8dcf1b2600e405e8613078e206c1aa8d9702123664411865508d1042623d800d1a2e03541f1934a817b01346ce800d1a2e0f241fc8d9901aa11d437c80b19152083a053c0a51b1201346ce800d1a2e012c00482a50162366406a80a7017a365402c83f51b2600e40848d8b00fa09c40db80b31b3612440638083010e360c6cb84e308de0d647cc8d8081670fd46c983c9001a345c42780b28213016400483bb205d02f6053804d014a362415280b11b3217040c38d9b021202f472a41099b3211c41e480d5009a36746c385b70486364c6c5835700fa4dfc6c8901d1ab9029e02680a51b120a940588d990b82367430a80a71b2a061c05ed37f23c9029e0268d9d0b82185400480a7092202f42498d9e817b197491c40a780b2029c06340b18b82367400480a91b3e17346ca848510760fe4053c02b078d02962e0918a809b01342e081e5009a220400485c50b8e367c6ca828304bd01366c7804d014a02f47ff40a5801a345c02b8d8903fe01540528d9104ee0a9a026c00d1a2e01340ff8f7f1b1101360268d9f1102003468b80091efe3624053902f018e362c0588e231f3e1c3c084800d07e2345a084c06d020e042414c40a784f222040068d170012031423680a701ee365441d8491091636646cd8d9707de39e479c816f02ea06dc6c18d911b160bc43988d8681ef0f7437b40a7801a345c05380a4809b22040068d17001230a41418d99018e03542368493091e12546ca8d971b36406403f87cb1f8a3e2c339804d1b0e38946c48d5d1c4636446c5866f0e62092417882ed189101360068d1703fe0792020c3431b09003602085c1001a06d46c6400d8082170407b8d95009a367c0068d9d1102014c00481371b32122478780c71b260a3414483cf06ae36246c581fd210e388a09bc0410b8203dc6ca804d1b3e00346ce888100a6002423883d5026e0a34063848f0706365c3ee835d265d010607b8d95001a36740bb8d890b8e01346cf888126e236140298009026e01046c641379b1203dc0268d9f001a36744408053001207f409b80c7091201446cc4137801a36740fe80f71b2a171c0268d9f26e23614144828f1b16364409b8e22836b03dc6ca804d1b3e00346ce888126e236140298009008330a414183a3055636640638d970662035423883d5092a0d746cd83b102d215ac3e48fc50eaa1f740ca849b020e0a6c0208f5082ef01349198d9e82c700cc1af83671b26365c1f092a081ef01346cf8d651b1a) (q (ReplayFast.packedGroup 6 0x12c00080091e863cf400282c71f060d6c6c04069801e365c6cf80031b2a12140038041009a3624135800d1a2e07ec9d6804b0012171432f872b00a336440b88175211900866cf80031b2a001c020804d1b1209ac0068d1707920fe41648d9d104a1714332400f9b3e001c0018d95008201346c4826b001a345c0fd93ad00423644007881b07920fe46ce82a710aa138c0ba8d9a801f170402680031b2a01046cf80211b22001c6c4826b275a003c6c084e30dcd00860018d95090a001c02c800d1a2e01040268d8903f6002468e865f1b1636741fc881b0b8206d47118d931f3e00e438783e71b79001e0018d9500b201040268d8904d6003468b81fb275a00242368007054e0a646c88d1d1b1600846cc805100d2367c788847b1b26365c01c881b00ca0fe43878d9d1f3e171471140218042366c020804d1b1209ac9d6800d1a2e07ec00382a71b22000c6ca805908ea11bc6cf8d97010e3ca2034c0090006365402c80511b3e11ec6cb8fb908da01040268d8904d64eb40068d1703f6001c1538d911a3a3c7a028c0211b3601040268d8904d64eb40068d1703f6001c1538d910006365402c80ab1e510086020804d1b1209ac9d6800d1a2e07ec00382a71b22000c6ca8059001211cc24084791b32367c6cb828f1f71001e0008009020a02bc0018d95001a345c020804d1b124eb408384e31b3611cc2408d991b3e02a405583f120ba0b246c887531b1e04540768d848007001c0578002800f01346c480511b32001c020826b001a345c0fd93ad07b61bda009c0010012041c0799392800f17340344003800601540098477000e365a009c0511b3201040268d8904d6003468b81fb275a004c01080698b8e02a46cf400780a236640068d1700123ee41ed80511b3201040268d8904d6003468b81fb275a46646cf80a90512171c6c58e230eca3e7c3e6870f0766001c6de400380a236641d58041009a3624135800d1a2e07ec9d68d8100d217040528d9f015217cc44083dd01ee11f46cd80031b223ca44908ef2800707ec16392cf0ec23e7c79f870f126e000c6de40a5808201346c4826b275a0292034c041009a362413593ad00d2367c052c47f004101a60288d99008201346c4826b001a345c0fd93ad0152171c1ee88511b2e20b46c58e231f3e1c3c14c806c80a30eac020804d1b1209ac0068d1703f64eb400490d900a20f5c2388d9f00d2362c0428289018e01546c080a710a60292053c17101663642034c04d1b12003468b804103f643646cf83ab00a201a46c8828f014e02cc6c090cf0106360c0b780b0816705cc058c6dd1b35029e0268d8900fa11c40068d1707ae010413581fb275a0296025908880d301346c4807d08e2003468b83d7008209ac0fd93ad0096422402bc1711b0201049d68bb6809b01040068d1726ce099c1468d9f00d2366423a804d1b2a361c9b693990b821992026c04d00d236649b382851b160a346cf80c5001a345c02b92890bbe364c40d81091b2d015e026804100d236640068d171b3a08041f78a9e809b4d9c1468d9f008201a46cc8475050a362c03e828b1b22099c05b8057275a361c0dd80a7009a36540598d9d014a366c1df8318814b003468b804b000205d49d28801006a1f640b1404d809a17048c2404d91f2367402680a4814f003468b804126ce099c1428d8b00d2366403e82011b3a02cc6ca80b1014d02ce2ef80b30632366a053c00d00d20eac2044069a6ce0a346cf8041001a345c0538d8700d208046ce8d8f07f20ffc6ca8d9312a609ba034c267051a367c1428d8b0516364403483c9275a003468b8001017a0354387878300da212c6c78d8510520a6206ac7bd0cc502f6133828d1b3e0a146c5828b1b2201a40068d17275a11fc23d84811b2a365c6cd83f907e636746c990fd0e1e1c5c3c4884b054636141988cff02861cf46c18f4b24fe25ac78f92c280d3003468b93ad079201f402580010c32187c6cb90c31b2600e4034870f0e2e1e2414f884b054608c41068d8f1b0a0cc44148d8102e220042408d9b0ae633fc05f8a90814f361c02080a71b3a003468b820100ae00040dd80bd2146364c1f48a9e817b06ec020800d1a2e08049b382851b160a346cf80c5016e015c0008d970c3e03ec87e8d93008e00cc1af83651b2a18fc1ee8a9c814f029c6ca85df273102c66c381bb22f1029e9cc9367051a367c23f8285018a01049d6800d1a2e17042ec81ef0162365c0da8d9300720d5c1e880a7220102c66cf8d8b001a345c209861f0c7e029c54e83d11b2645e46c340a7801a345c6c38d8f22f2254c6c9405d80ba363a052d3ad001a345c0538035000e00e441a8d931b0e1f2c2db81bb0f12402c0eb404d801a345c38787c326d501066c6804d1b3a01040528d890bbe462a052c0b11b3236340208059001202f4052847508de367c6cb8283010e031a052c0bd1b1e36340208059001202946cf82832072031c088833f265902966c680a502c2362c13880b11b3203540068d170096038c03e87c71faa24e439687fd017a010402c800901f2365c04380c7050236441638d8109c61d4207ccd8d014a05846c582710162366406a800d1a2e012c071807d0e5a1ebc1b440e39b1e02c46cc80d51b1a429c0c840bd82c2362c0db8271001a345c6c780b11b3203546c680410096031423684910916) (ReplayFast.packedGroup 6 0x378c06f810b01ae0f447e844518a9e1b8c47b817b02c1113e699810d1b951126040825a887319145a6442597b619245f9441f9cce24820d5c305167505e62be811502f206aa20ec12307b1106e90487d688330fe44c1441182462e7c7ef43fb8a9e41e20cfc3fb0d9a153c0cf8301060a41e486443ff887e11bc3ad41ab835615f21fdc309060a1b342a7857d035605ec96f42698dc63e3c13488f687e7131427343ef8a6214e452940cb8196024a1f4c30f05c50f3e18083050d9a0f3a1f1c52f14110cce159833287bb33042798c9a87b349640a343d7a34a1d221dbc4c5076d0f565e1864317910f467e08736879f156489986e3030205821e5ccc1229e297a1e1c91d0a390ede2ac9133076b43c427340ad8ac202b2115c59704550a160f7828487670f546ba43b18d4e491a1d6c30125a508f6323823c874705f48664319805a0c621c3c53702950e0e379930686d7159405243698b2e3f4a1b2c0c925650d8e241929686bb1bbc8d641738dd605ca1adc64f217105fe03c8da2828305fc0a04359865649421abc3cb207d0d5618191da8667190c419431f8d3e1a0218cc01b08910b86323883285930c9c47f42c58aca0e1a153c2ff0c490a8e2af9212853f18dc31e849312a90a6e2a087f70e9d0a6614c83db07a60f346b9429985320f9c1ef8d7885333b441f68d6e851b101420188a485170a2c0fb4285817e19644b1427f8dda1b8c90384e5064e3ae20b6c6ed02d909ee3568e7284f322d427442778b1e4522139c659226109be2c2919484d3122400741478a6e051a12fc5a7117e3f7a126c655084a0e242344249823201d2121c243018e157c96442438aba19bc8eb42418ab638e2115c66921f618fc329823e84271a7434f8c32841f4c9486b41cd844a07320ffd20d22c905b60b686e283fb3dbc16541ef8ca2258a0f6c6ab03d71a6c7f441e9864a05b48d941e7861a0b8a09dc64f027502c68558639061a02c20f2c6ed05fe4baa0f0c55903af131489f41b58d421d64363880b0f2a06d20e1c64b100e1e340dad30f0b4d064602886932549061e5af8c3706ee317a0bbc2b31bad05d62ee923282e7154c0b7c6730dbd05b6376834f069a4934370416b851642a20b1cb3d06f62cfa0b0d0790dc5053e021815c82571c0433f85a4824b15342bd848509d50426180821d027200948fb40ffa27a3dda07dc63d04c6123c4c44009801203ec2ff8ac881f717dc66340f98ca222da07bc0ab058503b601f807281c7053c2d340d58ca608741808262817b0dec7fc40b38cfe3bd2058c20905c102be1848158815722fc2d440a99d6e3a9416e8e60814f3a5417a40a592463282036c087091a3482035cc670c92329a034cdc9021a34c2032c6f3060e450202ec23b20a20afa02dc6570b79015e329821d0c79014621490c0809b194432c80be80832ad46428c8e80730c0c96a40218d7e1a7c12040138cb23c0a007c28f1a7500361838350801706048f440098b921bd462a4007848a346a002c4530141000e22b8e1e800301049d680031b2a0004002849100ba366a002c0051b32000c6ca8059001a345c020804d1b1207ec9d680090016364468e8d8b000e17047118f9f0e1e3f0c84540078016364400080051b32001c0018d9500b2003468b8041009a36240fd93ad0012003c6c0816b02e6360c6cd80831e520a646cf83ed0cbe01b46ce8dcf00b5003e0028d99000e000c6ca804d1b1201040068d1709c6366c1f6856705921f740b6400b80ae00060028d99000e000c6ca8059008201346c4826b001a345c0fd93ad000200240108d8b0026364c01c83e3001e1c9c387807f00163e7c3fb8d9703ce122c68e8d91058e363c6c0810520b24e42009c0211b1602140028d99000e000c6ca8059008201346c4826b001a345c9d6804b00120d7c00987c700fe365c2458d1d018e36441448d9f0786000c6ca807f1b2e122c0268d891b9e26042e28d9c802700846c58085000a36640018d9500b20104004801300a20f1c68e80c71b220a241e14051808201346c4826b275a003468b804b000e000c6ca848b1b2e01fc39687fd0922366c0028d4f1b3100860028d99000e000c6ca8041009a3624135800d1a2e07ec9d6804b00fa397c6ea87c70b821fec389800f1b260d7c009881b19ea365c68f8d9e8027003468b8041009a36241e482c8801f00e41f19372800b001c0018d9500b201040268d8904d6003468b81fb275a012c0048485000a02a444080c70512362c03e800f0f8e397c38985c121fa3c446c9400f800a000c6ca8059090a00240548881018e0a3c0284005800636542428059001a345c020804d1b1207ec9d68009000a014468e8d8b00d217047888d930072003c3e887131faa01940099032801f00840018d95090a01a42e083c706aa003c6cb8d9f0012016400280511a3a362c30f8007206a106a034c00f1b2e367c0018d95090a002402c8021000a014468e8d8b0c3e01346c481b7000e0104135800d1a2e07ec0008e230eba3f1c3e7821305b212b421c841d0a0a049407f4005801e365c03f80031b2a12140038059008201346c4826b001a345c0fd93ad001201a472f800500d501a6020804d1b1209ac9d6800f1b2e01fc0068d17000e367c0018d95090a07ec16280691b3a170413f4005800e01040268d8904d6003468b81fb275a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165637586e086cb423c1b2406985aa01a2070c6490b0a359a034c06901c21654430886281c3408c4c680e109e2153c4b7406980aa014c03445d98cd217c22eac22505f51726329821d228a0be434886950daa1b6489345b38d320bcc87141e985fe0c9492481e88b53492c0b643b3876635f476c8ee08b4f1aa43558a828b331a5434b85ed15ea2b822cac05300aa047a2bcc6370c7a0a2487143b3a0ee0ecc6bd45778f3649c22b6c38f2645159e2fc8ee28ab74034167454d8b2a06ec2dd4545861e39cc8688452875323a41d48620828b00040a28dfe8a87048c60145418d9215e229fc53f194a312c3028acc8a7f31543018ad08a3333048e48c8c8a23055c05f879c87ef00fc1fb8f1a8a1f01e403f8da68a0f14542468b8a814f029c3ce449f852e2c621fbd18507ee461401f849e89c71bac92e44cd899a132c01944df979a30941878bf887ef0fdc0dd84a1807e07642c792ac893f06ec7d143f788060fda24ecc1f190230921fbd04b037646141fb803f03b216cc2f4449ba0060aaa0bcc6ef098a250c2a3817909cd09a63758268892f015c24791268923010c0ec44818a6248a2108c1b704e2084223cc6530b3e086c31c42fd8602087482640a7814e0bf21f7c3ef147a14cc63642ef83020bbc6a142339cee36a41198e8088df0bfc17a441f883e3c9a221cecd1d863a6221ec6930c56148a1e7d33700010c46370924d0dc50b8e7a0907483fb0ab475541e7863e0afa0d9ca7f151213c453e419f8dda0c9400640e38c960a5c071418d813219648f641478c96192457940db82420b8a065d17f071e1852049c0db0612024c52f819f01b60f3c049848108860c040658bef1946048c23740cb81b60f3c0498caf0196048c06d80931e55032e22180cb0902063c06d80930602051c3a48f63117a3f7c5c040cb8f1e032a0a6c30f0365032e06d8c9b01271204221819f079e0c2418083050d9a1b4c118878f147e032c0c681e7012605345f041b383fa0cda0a6c6cd060a0c0418483cf033e110c240878f019606340f38231147e1b4c049818f024610f2049c18f083a12dc188818f0d7e1a8423c87930f2a1e343a587e30d8e1ecc0a6814709a60cec04480cd024213bc1b8803b088e1ae435b809310621c7c3999075092e06cc24881191a45125e24b8913022e349a24bc9b71a4e4ddc2354479917a2dfa188c18f020e06cc1698df683cf1204184830103ce110c50e89f114b6288496588170f3106361e78309149a032c240818f079e0c04188844281970f3c0cf83090602079c3c78a3f0902110c1188ca10f1e2fb45298123019632245d192770f462aac3cd92ca8197048c25b841d1fbe06343c587931ed21d2c3f191130a1e0e1c2698479088200ec06585430fee1c6a240c19f060a306424083cf060a305a240c30509020c14184844306022f3c5158475824610747ef856915fa1e2a221c30516760c040cf83cf08ea2cc45b3844316c1124608a81b286271a7416041e781b60c4c0f38b7288fb060c09f41e7860a036c1898c250f1e079a237cbbf08b722f47b683e883cf067c06d8309079e0c4c52781e704623cb43668fdf0f161e4c7b48fcd0e96116c0918cae88b749cc8ce830d19462d1464f431383ce067c182831308b611bc248812308f912460918fdf0f161e4c7b4874b1eee30642b48c2709031e3c607447d88fa49648ce447d82463f7c3c58fcd07d22ef221ec43d175511be0cf830117da1b347bc830117aa13bc3c78be088b70c045988305033e079c1898b3b16ce110e091818f164e10f6187879f07d10c4e1e78305182e067c18083cf03ce2d84650818f06232fa45da82b3241d079e1848a0d0612036c52f86cd060a0c2451586b70be6181c184830114422874187830914b20c244488fdf14ba1e2c7e69091041219a497d40db81b613ec0f340ff86be02b41e340db81b603fc15986c1079e0c2411881e70622035c189843d141e452c84e84430a4e14c45194443a13a49045088649143110f67ef87930e960acc3608533264e49045c6914b213a01aa189c0db03ce0c441e7830909e203fc7ef87930e96291c9938c828623079c182831109e2300460780db01fe067c1e783050612289484e8fdf0f261d2c3c58f6905661b049208309060a0c4c5148c15180a048c7bb814b0ad2110c28843138c92301a188c19f079e0c141848a2503ce036c07f831122963002188c4f118123f7c3c9874b0f163f347b482b30d8249042788a2302463ddc88f845b0ad214420f3c19f060a306406d80ff1fbe1e2c7e6819f079e0c2452981e7024632820f3d277177906ae34d895c81ff0c040cf8bed06021e3c2788be081b7067c18080db165a13c43c78b2a81b7067c5b383cf16c21b34182819f08ea0f3c1848a2701b6063c0d540db82461b0434d8f7701fe1d1c3a6874b1ed23f3440187b909e2036c59b83110a762c6c0f386e2862314442b884fb087a1bea06dc123066e0cec186831306221b8c29d84fb0a2215c403f843d08de036c467901688eb0c2450644738cd243ea238cb5b09e22d3a22dc4130412187484b8c0c88a71aa42fe86b287ff182449243d19932191462f40cf819e0ffa171d275066d04762c4919482170b5408e40df891e10c206bc6ab061e0adc80d82bf0f161e543c687971f9a20f43d98c0b05c63f9419b833504d6) (ReplayFast.packedGroup 6 0x3472314c0171ebd189e00b91068c1f005c7944543802e40ea063c017018d142600b8eea8067005c01944c1802e1302109c0171dcd002661b86290dd21a8c00482130e321c5c2848c4b168618ac2a1860f0c4e0c04834462b8c561c047b188bd17250b6e00b854f05b51c6631486e90d4600243158719050a1fb4625862716861adc2f981b48e331a2c314462d8a9618b2314cc550c521c5e2a79013002e24bc13446b18df6449a314c4f11889189e3248c2c8c1f190c62945438c962b920cdc0170dd6066a292c27303de2bea0c2c5590a49002661b8009030a0eda284c5370a5e28b20c2c509030a2f542a186e90d463c1c6258c4515ca192c297862b10ee2d0a0c2c0090ab2150c0c290228a4b0c1c29241858a8606148f2850909660d047008c448a4b456426291e5065248e47b390f322c2041431391f909d9133e00b8a491852133a0c2c543001215648f286e9263213140b08181030a149427688e512d5172e32c8f468b53005c04c8e53114a464c7db815c8a8730dc28491c918a9142637c800888a3005c0b992c8882b19648f342e98b0a0ac490891c4845f137487141c9845e4b3414386e08163165c9104009986e0ba40e480090162312a1d4c307253902c65ea83a915ca192c3748b4305661adc15f85f30f16097c7e685830b0e16146298c4f0ca219a405843a98d460c1432c905f188a13cc8ac89c285d330dc0e486e905d217cc35b42e9839200245ea82e9188214a46258ae51686192c31581b486df194423942e998821ba43518f0718022d0c517812308b62e4a0e4cc3718aa07248e48017125e1fa20e4cc37188214fc0e48c5485bf196404c82628393072462585290c56314c32181eb124647220e4cc410012312c5ea81c90a7e31543258ae50ca20b7c62784730cd24bec21182172392005c49791770aaa031a16fcb4305831aa415987b0839314fc109800918962f5429484b70ca218ac0e486c70f4e0b0416f8bff0cd2404c4ee42df8c563b9410481ed25e63142160cb9108e619a420980530a7645dc4ea41c98a5212dc315858503920adc77e41c9972a13c45c780558dd61142004c0091859008e00b85a8801331046258023001230dc5e3805480130024629405586f6105c55b89270751008e6168c370012442c109862b17aa312c6208c5318aa161c20b84b706f614d41608aaf22861ac483f40098046002402a86a325c6165c28b8183230e1a62011c1c90d1e002437482df05d24b8c33484730a1209d40118653251a3d72174c0550013002430b81cba5d20da478a822a801330b40048719039630bc61c8c350d5214ac17442df9716141c85f41cb8a6a002438c821318960dec3158cb7189d07260e48f1503964954218836f082a0b7c61644158d4619a42f892bf08950b7e61b8c41042612dc5ea84151895072e61681c91e2a072c30b92e88397072462080090e3218ac29585430396183c0048719073e084c31584b717aa31546278c4b030e1aa42c28e631d520b7c8d041cb8a56002438c862b0c6a150c30780090e320e7c109862b096e31546278c4b030e16143548d0b23420abc34c41c98392072c13a8054882b313c2c2862b12d617cc5c980bd056e1ab47c641cb839230b413a839f0396310213ac5970cd218fa0e5c52b0e32084c31580090c1e312c2a186190c5612dc1bd8ea90396398c76b84150c520b7416f8ecf0dba18fc76f85830b3a09d48d08e671da6172c90f92b48c532f5c278854f17a50b6e13490128393072416d86a30dd2112c6f486710c521c5c11342db985a072462082db0a1319a491b847285b714ac38c839f042618ac004860f0a120b6c2a1cc39186a1aa40f542db896e0dec7678e630c562f5462a8c4f05b61aa42c291a08a1330cc62684f12192310a174c62b03d5072610481c9185a310438c853917aa150c5a141c9850e0724367865321c5072e76e8ed70a12398a0e4c287073e0ba411381cb03921b743348fd90d461c7a174c21b0e361a8c37486d505d228ba38dc39f0e361a3431b86dd0cd21c7e004860f1a1e33dc6898d0b0a1230ec58b8c2e8e370c3410487170dd628d461682130c562d0c38c88431f9a42445e88bd309e22f5a38cc64918951c5e04986d48b930c042e44715843a44ec02b40a38146222c021813a8e231c4417892a48e23194421486dd0c751c0e89f92e10d261992315c62b0d7a314a332c42900a23cdc290462b8cca18ac26285592266456c28e836709160f1c334862122e21b9a37ec017099a4a6c019462f8a961a4c28e862f0de918b68cb92030c5a44aa37dc01720ad1be600b854b110e09a437a46f78cd249e237ac54b22ed1a0619586710dc1199e2a786608c571afc3158c408ccb1afc620462b8ab218aa331c65111e918ae8d9862a8cc319a436f465f8ab24792315c6c117a9189632986d48c43165c334919b0c7101668fe815e80ab184c4b540538d7e3c02011c5970ca6486431f40178046005c02a80531a5204346e04023804601648ac886e802f016401186f1002d133e37983071f7d008e430898d12ee25bc278894c802f005c01184cf03a518763298638899f01641828017004643fc26746038d4e417a2fbc10d1b8d17be09083e88bcf141421845e58a8e238a2f0c1591ba2055a05dc6bf24c501a618480990cb2099202cc06900b20154275854f0175)) (q (ReplayFast.packedGroup 6 0x2df2109c2130bc6084c467883322962122109c213119e1062109c4071066236c1cc858f0426233c44085f311c62bc441480bf2412195c20d92e50fa20c62203c83311b60e648a588cf080d238e46788332296236c1cc837d0d361b1c3ca88cf1066452c46ec8bd046d236e419914b119e1f6a3f4c5290fd1233e4678c7f0425233e3c788b70fd9093e127809e916f220416d48a7975613e44da483f95fe3ac45f0483b8a9e43241a0857a87df20fc29c883a84270fbc1098f8e90df21bc27884ff13590fbe20c83ef229620ca1f7c23707de1f6a203c3d109e232f43228c6c87df1fb41f784190d4a084c41985f30416101c57888a687df20cc1f784a088331e3c20c43efa13a0fba44fca5b0bea2962109c78f1066220410984010941129e59084f1163d084e419888104261006253889f1141084e20082370426229a200c6bd0801229e200869b114e1b1c3ca88ab917a2122453d253111713c458a4887910e281429a8a02910f14dc29c8b46904b20944434849977a13c45d545fd93de14e4553453da4b60d42109c8330a7a129c1098881104d178e5e185098c022a1a271c4a70e4e11442aa84e30a1114f641985f30a7a082c8a587da8a7b084c41986af08324b0c376909d02de12ba20cc7890c021f52109c78f1066084c254841907321f6a20cc88b083212862508a470a663232250c52f0a6e294a20cc833236e1e244248643080332642788cbc842720cc2f98401094e1284904865711421a942c784190bd216646fc82130bc5128641986af1102227c96144018d5e0b542f987d30556229c9048fa9106617cc3ea85fd1cde14f420084a10fb1229e51886af10664b0c88591b710912286864912f2025227e1df90c90a9e404c82e84ea913b2ee42788ba490931a6c5788849161e08de11b8b66909321242788bbc91171f642fa878884170efc904858f04162172443cc5f0a72291a427c6ab0d522f022ccc6910b31040e1df884f0d2e040c89c84ea90a31b0435e8a8e8f8f21443e348778d562c92437c9b109f22e8a3e3c7c714851f2e3e585f50c022a52431cb6516a921865dd84f1174d1f369ac87cc8f7f2b043df485790ae2e6429a8ba290af14c42978b9690ab00bc2638cbe90a70c1c0cc8c4706a1213e1df8ef88b37213c29985391731101e44085f3077e13142cc84070b361ca2240c481154a14cc4f448518a6e14d451b401f803e026a427ca110a62285a3f0c7e1172e14e450947e18a6e14d450847df8fc214dc3ef482390463534555459b8202166a426c2b110970dec0f3484998ba2e923e7c7cf04b9211e32c92d485df152c17748338f1e20ca177c2ef22991d460c187508a03140427d89da87c33dc44a08d6f07c235e241fca4b0a5628da41dc52d18c920ce4198c371066181455948358d4a195482f483391020b6c8e448298d821af45fb48278e4e4322412c5370a6a28f2411c5370a5e27b237ac1a7017d0f0e349854b07861bd240bc30910f90b161628af70a522c0a401c3892645200693f90970cde10c23fec43916e11fee021815e87c70f8c502853316a11fe69278a788fef1bcc78247eda6022f2c6464417969a2dc420b8b608fd314d4633457f894a15fa3f0caa10a7227aa3efc53513d11f6e3ed87d48fbb195c20d47db8bfa1f6665c84f1192d1f46017801f1efa195c3e847d58faa2aca3ebcac50a5e2aca3eac4f115891f4e06284ae8bf717ec54f85fd189d17ee30285fb159d146627d85188fa322042f983950e7216e23e7d20104c106fe34a81bf0b75107e2c9841e8f9b276427889ce8f9730742fe8a928f8f14e462d47c58036027a3d3c6c10f4d1efe3df8abe8f830c1c90e44ed897a13b23dfc5fd19611ef6349851c8f5f1a9c25f86988f570a4c24844c189ae4754260449184ba124413043e38a6e0f8a208c52d082115463758551018d09a6375826883371bac0cd857d0aaa14223d4c495018d19d633a8673018d1e9e35e8bf08f3f4b143cdc3bf25d11e2664984f119691e16180926e8f07004c45280472681056e184809902b51dde37981a700191dd6335866d018d1dce3538f048ee314cc0f5476f9206144a3b6d1150dc109a613486de8ecb19a437344c3825a1caa21fc561018d0d0e8a984d709860162188c6ed06860c4221dc765087e10ec6d947659d7611146db4763816a1c9a372c3070d4e1bb436a846109b1117e2aa86770dc90196439845f1492154c39382d700c905be2b0816e80b301640ae4761a2064b7c3ce475f8aa6155419380c68ebb09a491c436f88520dba3aac3090132419216fc30905bd002e0b0800b0dc500263c780088bc3476426b81a509b616042be804508ba145c2f04753830615643a8c8b5027a0aec91245438706066c2aa85428e9f152c8d94567a31a0a5c407876d0acd133632e9194802f005c26641e9802e07a2134c01704d10c4600b8310853f005c14f441b802e106a121c017048505b600b816c80db005c036459b802e166a3a3c0171e891d1600b8fb88e83005c851473f802e30a2007c017001d1cf600b93208e73005c89b4737802e470a39ac01725911cc600b92ba8717005c1c5472d802e495a18bc017062d1cae00b92688e4f005c9254725802e3eda1aac01706a91c8e00b91dc8643005c190471f802e3afa38dc01724850e5600b83948e33005c46d462b802e) (ReplayFast.packedGroup 6 0x293e6f28000865f1554197450ba18a293a0eec50b03ba1b82541c37b0625294e58086de94a318e431d859d0861293e7eb86e2949b193463d442b8856292e3378636948332d43248c6c879f0f3c7024a3f9e4e18f251ec67b141d28de3258b12847f165c334823f0c4218e40b5923690c328a432584f115fd06461f481911dc9199635486ab10c118be2a5862f0cca4532519cbed0a5e2f82518c65120bd21164228ca10a523232517cae30c96307a0c8c20902420642516c37b23a202f22f5c597204a08fc2f549fb93f62c62514c64b1615289e8f784688a8f151c2724a25826a132c2178522944707b444e4a17942e331a510d3052606325250bc64918f5285697f8c9a9427194486082270c6d27264e4864913c12846733899e941f1a748f845ad8b5a45941bd8c74941319bc5204a078d7e1b045f24a0398da13c462f4a01884e43021eec3dd13c9155e2168556828f051c588864d18e527ee3258cc6938f38fc75a82c71d2d27161cf89c4935726ac0f189c693ef27dc1f383ed1d5d27de6b183df1ac1121e2c0857d090e12b24fac9e106f2274a4f7d013091222824f6c3e710d5265e0f1899693b3206c67a8ce08b8f38b47158e288763165c1d843a5805e0e9229ec7270a791716955817524fd170e2e185c50b8e3b122e1ce930b863a6a144c2891aae0f9c74e428987da0f7c6a942278512089a4e7c6390c76021c37d49c5876600223c3c1e31bf91c4e0f88fab06a111362db929e888b11146ab83d31aa911161ed83ed1d3d0a7606081ac84d7034c135829d0f0e1c4c7ea844c87c311144184037806e00020cac0d103290ece1f083b2936f356c6bb861f1ae126361f383db1d11126624c8c7a92a30204043846492571d9c1034519a392146461b47e98fd2324247fc9cf0a7223fa48fc91f0a7214ac4fd491f93ee14b457448e391c6281c2948a0491c714dc2968b4e919304cc0194895938a04aa41fd30913e90b1641f82c511fa0b6a445cc13036520fe3c782c5109120d65bb84f116f10b16162898d16e120ce359812b906e20e4403812a904302140408e848c8f1b040f645ef8d0a134a268c6c103d50b1641a82c51042234426885ef04261d8c35586b3106e1e3435e8833258e22f43234833912a0b6a3b1c95105b517be2688821058a20d42f784d1106a208416288d10d561af4109888b0ec517be46886ab04261af4929876289a327ac41082c511a220d448f80bf09a10b1641a82c50bdd1d8e25081ea8bdf12ac35582130d6620dc35e81ed0f1e1d8c471853716ae4c2457f44d18d56084c35988370f4220fc2788bed1d622c2a162c8c9123e20d43c78c7f0d7a12ac10981ed0d561acc41b87a1017e134405f86ab04261acc41b87a110660b142f79132906b208449588d10126084c41a893f8d561acc41b878d11b924ae10986ab0d6620dc3c688bd12562daa162c2c50a4e3ac45ee492f810a020413144d189e213445f58eb1160d1346355821309a124ae3598837100e24aa48fc213123e276449f86bd0d561e3c35988370f1a26dc49749d9919231fc3c789d8923f208448f89ed012620d24f6c821123e23444ecc21313b213c460c491f84261aac35988370f1a1e3c48f84d1181d276635586b3106e1e34497482193b21af41098eb3104207b43c78824904320844f5cc7f119127664ec86570d4a024c82f882093d313d45a149d984261af4885878f13d227640f649e9919220840498ea105b517be2f78be093b3084c9868886934b2024688483395f23ac44d248218f1e1aac10986b3106e1e3441089d9106622f45a549d98d56084c35988390d36316432280bb0aea31f2410c2130f1e1aac35988370d7a1a6c2788575146a0f4441044cd8b121332419c6bd13b115d687991f922b5134635e864309a215d2415c833105614a464e49dd993a14b452849d98c8a14d40f646478c8e2b5a4e7ca030a56281a268c4d103d52736506852d16c127161b8915093730bbc34c49b7a58e22f4500491f917a2ce22dfc655123e16fa4d8c39500b526b63c78c98919323243c788a6934f1aac35e81ea92ef0c0c4bb49a5817e2f7a464c21311924c344d448c9842626943c784f9261a232416d49a589fe13e435582130f1e25fc5a8498d84264c324c4c9a509e2269a4c1c30912ef397416d496f812621f24b6c3090d4a417a4aec9712236224a4acc5b71149255e034919f05bd082e304820a92ab1a94184865720bd254e955825c929b3d8434c4941a44e07b249fc64715c524de16d80b9114124be45e8b36887f158c21f49258b12244a3b1ca5913fe070c50640c98192249220fc58f083d1516192876283271aa42a240b38cf202ca06cc0d90325087e304821e90bb182442e471586021c52401c5931005143e03d850e924f1af471b40fb81f618e2095c69d02550ce629983388e7b020439e435981820d62492c03b218d02ce36180b29243485c26b491d8a563af248dc6532635244e3509210832705a40c949038c9e30c2398d31d0e611cb6924872c91ff14b45a442ef8d2e0bbc95148f9877e12f465f48f78ce6008a474c09700911466357851891cb2ef42978baa91c7324c9638a5891b7149c2998a4a919f233c29b85291429233e5d0852d142520ce4158c868fa3084c0f6441ba15615843934419864a1db2203cbf50bea2fca18cc6c10d7a))) (q (q (ReplayFast.packedGroup 6 0x1d3e35383c283cb0bfc192874f054e079480a813d005a006c017923d0e59079619282ff0dda07944328350898702440a38b6b18d6130c54685fd0d8206aa261c09118d6130c3b9c6692025130e864830d109e2fcc5e18cc31c4e09ea190cfb501aa020404a84c30642125c34a86fb026245123b2c04509b5166629c89f08aeb1a9c77f4557958613c455844c3843a1c549948785091e130a201c0b3147a07aa1d8c3bf0b320ec2200ce3516210ffe45f885a869b0dec5a64319a63e221a185c307001a225c1a641a9a64a25120cfc0950091066e7388d488203069c183815881471bb43b940918f1e028c08082c5060e0244376887c8123066c0488857014604041628b3d0d4a1abc75980bf0dda0c6456c858f13aa21bc8db83ff077e2a943b081a311b1066e0518101058a21cc0d3830b07a2237c0cd4101812221243528b3d01460244327811f17562e744918b7f0a6a1b040f58f7513710246080809113d20b12048c6af0146040401280910b22195c09d8309033e2cdc98e917f0d4a2ba43e88614812304ec8bf915b0aae156489980911b9d067e4f481018146067c0d48101167a1aac75980bf10a207ac5628531155109fe262855904fe4c620cfc1010d562cf40cf813b22fe1abc2e28765080218520cfc69b154e067a0d4c1a916921be40808b3d1d661aac34d819f8d6620e455e80bb1551047e181905e82031e3c080411b82de2a82080c101058a27a40cf41018aea067c32b80a306121abc8bf931d0276164459b895502360b543f68519072a100c080811e8237195c184859102762cdc98e917f1e32046a3e8c39507ea2a9208dc7ed0a32068c1ca8101023515d60cf86570d4a15d47a382c48aeb067c0d4917f02761464200c3f522b506a64aa80a2833f10042ba81a9033e1f422bac0a3035227aa200c1a90ae9067e05181a9058a1a9435780bf034e1fdc0cf9027080106a6357917f027617140d48824914f0e1439b482585aa0ab459c933d1a89100643981a7247e0b5c46f855087a3069c379848686171a943fb41a98146193c35283070dda1b5207dcad70c9a2d32051c78f01f6028c1858bab09e22ef447e8bab09ea229c0d48b9286171e3c41280a3167a0c2c64c83d1134d0c2e3c78af706162bdc05180fb11ba235427c89a9035306a42008f9691bb1e3c59e893e863f15648d940a381462cf409d878f0fc22c9c5d5917f157618245e286a906e20c7c22b804513710c7e0d5831f245d1f963f288bc81471aac3c78b3d0d6620dc3c688dd167a1aac35988370f1a22f43c78825167a1aac8bf8abb0c12171432780fb0d4a2dbc53c81e311e62d3450680a315ae19340468cdf03d52c3e4878b2a95772aec3c78b9309ea2eaa55dcabb15ef2cf49864abb8f1e0c2a4f4c6570d4a3d1a2cdc6b3106e1e3445e82bf0b361a0c0f54753a2a22aea22bc7b112fe0acc5bf4361864a46cc3a990aa861727a45ab427782462d8207dc6af058a09dc185813b22fe193c1c78093071216448d3931d0d4a0d8407d82170c2a11cc22b82ab04c92b8e180821d01f50d862148051043600cc00b873b0a450c2e162813b04ee01141db82c5027645fc18583f504ee164498e86a506c2086c1ca8aa589923f82185c2c5027609dc02283b7058a04ec13b830b008b246c02280d4861745fc35786150c9e16445714277858a0c2c8bf85c504ee1d963528b1b098a1564587876505da2bda13bc2c5154a0c2c13b917f0c1219a48098518954b0c2c162917f0b8a17662c88b3f0bb10c2e5528b45058a04ec327931d0d4a2d3c1c7838907361c6c185905f0a312d3e5528b54968b0b1409d8b4516b60e3c5a74b5b968a2d565aa8b4f969e14625aac2c522fe2cf435782d50b8a2ce43ef8aa70b4e33f40f54b4f858a2d2698e82da968b0b142c886a5248d2a96162917f02761abc5524b3f8bb63c546704b3d8be645fc1094b39a2fe04ec20182ad1a890ece1d9840b00112cde10d80fa964b2c2c2978afe893f127c5684b218e3e11aa56ac9fb1452218456a46218b2e19a497e42758c42141c13a4b1b8cd249fa58bd31d15e908467e48210893f127c6124b0f8b2e19a41b48f3b0be12c1e2f983692589088e195822320a52c0e21180c68b7f0e242df4afd9e664372048c6210eca19a40484af78c424ae43b24af58ce219bc0634af3a3160032550c43f0e69093e021824e952f2a8454b47d19d6628d43e8884895d3165c3298ae38cd208fc2398f150be12abe5578acc95c31bb4193925c851f07841474ad98cca07aa564c5970cd208ac97e4ac198ea192466147d190521f42147c4c50ab24c64371828f0cee02b42478e2e847f19a495592fb047d0b9617291131573082455bc413212d26e656f864d17390f0e25f83c313711b5e21492a50a421a4c36b80f88197032c09d40e186f6038255ac64917392abe3248aa89557193c0fa85c50a992a9e538864d15512a961c986149543149c2988aa2940f1acc0f588370d7e19fc3608a07100e2f7405e8bd8953b1bb4393835093bb17cc1ad821288bf1bb406080c30652117a46dca4d1631165646d89dc85930b24390432f8dd619a497d86610b2a085c1974a29945232d254ac4c50d312a4e6668643198d2a3e52f8533198124de49b838d871a0b6a029c4b700a52a2631e86370ce21c821b0c80106c2425a4a6c4c91299) (ReplayFast.packedGroup 6 0x9c04880a1183d0c661bd84d28303035448d914522423ed439e801b030204f424b8549085a1ef214dc08d11310286050829b263e0c6214dc42b07ca02843008027058a10d435586b3106e20f43c687bb117a10ec14d8fb5052640e421283348537180414d84028877024434d82e910c910d658e8ab5182510ae1f280a1004e2e0c355860112fe2cd21f2c0a10c92304c1f283198632489c3a788fe87cb1924050860108050cbe37b832e81432aa401382c501220f942fa8599085627c45438acf014219a4583840125564bea219c6af093910ae048916687cb4c441f2853913cd0f9632483e506e20dec5398a7503da1afc8a88a76884b0c343c240a1846229540508cdc881f1dcc16243e58d3620cc33d867921790c8629c864910990c5e3248a0285d31f445b5429b8c961924569426f8bf209ba13ac6a3103107362cf81cc848f0c242d442438b3a10aa0f2c6a720d105b62ce8a0082d31a8483d40d98a5a1dba059c6a105d1027e31186fc807b1c443814027812204ac059803d004e0c940b681e50e3a027c334867307c9027e3768091025602cc183803d004e0c940f2871d0d5e05b404f8275067e1b7419486bb15ea133c123409f867e1b741938329060e050c1988505013e188c1f2873f11ee11b43088ecb1cd63b240b4856b053603620f2c02702da00f4048812b01660c1c46b81e50ce61c9a0f2c091025602cc183803d0d5e235c013816d0dba0c94194861124660c5c39a8af50912442c4de8a490486009c0b686dd012204ac0598307007a1abc46b83250e6a122419484930c220794190840f13890c8685d84ea862f0c9c04f86770367123c879416d812204ac059803d004e0c940d9871d0dda0c5c19486df064205b41f2c32506520c1c393808301024b648da43218ca64cd496e872a862f0244095802703660cfc35786111d0d09d6977825502bd091e885812b0d5e18446848a3515b1090e73783e483cb0d0449080ae8367009c048812b016600f418388d70e4e05b62b091d681531bb4504409f8ca644341214027807a024409580b3060e1bb4357830b054a027c85581b303ca0c8413a86e30ce60c5c977824704aa1f0416b816d0106009c48580a911f2185a18bc435095e1bb496f843f062e006401580810222186c49e88fd074e10ec4e343218d5e024409580b3007a1bb413fc30b054a4cb421f86e284eb1abc048812b016600f4376830b054a027c88a90aa83cb0c1c37691150dc619cc2af8e5d018d06ce376830b02030a944398542813f00f4048812b01661bb419090ab0cd21aec96f8af4807b024409580b3007a07940d98275064a027c08042758dda1abc1858e4f202a1cfc61f80bf0201079601e8091025602cc37686af0366196c782868f0d1a079419386dd0a3a47e424784330cee00c47d585ed04fe185a0f2c6ed224506ce048812b016600f433785450d5e19c437682a9061500f6048812b016606cc01e90ab064a404c080c65b014628d40a3812b02021aac41a91d3046d040651a8147140d00f60d98091025602cc35790ab064e0c9408091d7007a0b5c13a8091028e1abc30881e51a120f9654b85a703d500f63578091025602cc0d990ab23ae04041928327028e1e3c51a8275007a169c50342758b2e2b2497e92e7160100f60d183070c220a2c0f2833f1a7e00f40af41e5851618441548e6e82030c9404fcbfd013e040400d910283671bb498c412b8dda1abc10992c3160e19a42cb92ab0dc209d431c86cf257d02ce0f286af01221a6c21280b309022abc261812b07ca1c040f681eb101219ec0d98bfb0b490f963608a9082571204376832507de04ac53f8a8509e20c4c5fd8a7c82572abc24086ab0d6620dc1f281ed02561afc35e83710ea50f96240869b07ca155a261c48101222afc54084f103da2ab436086bd151a1d9456540b3884a134426180b3263e17f455a81b48bfb4c34261cb27084a134426185fd165e1f444a044c38bfa079421284d1060a1bb435780910cce130c23c8fab0c8e188443b46478ca6191a333c6530c8e25a443b46478fa2489c34d86b3106e191c96a8b0e8c8f13c49138b4b06f604aa2fec0910dda079419283ef221610942688c130122079421286ed064a0fbc5b886bd244e442c0f68b268aeb1aac25344d181221e3c3c4442583ca02442128aaf09a231ac2ba88510f1e1a6c3ef81ed0e022f2453d89a514f915d65578c6b060a1bb432985750fbe17f433385a68bfb1abc50387a70a96198430844d1955e17f45408c6b0d56134454644258122191c635882512461acc41b878d1fbe109460948258c8e31ac4128b2f16e21e3c42b4865921e2ca242bc31910ae1aac58e8a83163d215e3e881ea904b404c63584c321911f463248b4c8f4f07ac66786d48c8f404c0488b6b18d61e3c86487c70986442c3d38bf303da0acc50c92f11749130e334866f0d761c9a1f7c3ad0dc50f0e9848a7083cb079404883c3028e130c6098481261229ac53186ab09e21acc1f7889514cd130e9138402878707940488c6b028e1f4426188250d4e0f0c984891f0c8d20963ef93090c8f29943238a628fa302440a381e50b371e3c4438402898702440a38c1303c90fbe98481eb0d7e29a20f2c09103ca0fbc3558bc287df2dac0a3859a83cb02445b584c30d5e07941f78aed23a62fca1f7c7c707de)) (q (ReplayFast.packedGroup 6 0x306a213c64b141d097e2c2825e8843330424c8c5487d31dd481242518cb2094405043e3975e2dc21c1c0850891077e3d081de85d71e3c1754343812e46a2175c06505d60e341624317834a3e5a175c5a3062e17fc004860105d50c9e2138032862f1e3c03282c5062e1acc41b878d115608da18bc6510d5e1aac21d866482571944181812b18e20f8a095c1350dad027e7b3809e80cb019418b85a302550c5e193831703010c9e03286010bfe168c00482eba13a1f5213fc55d0841050632884230912118a05ad1eb0f39019613f80b50d4e172c03240a38ca202c41fc85ea80cb02d4353827f03021abc37680a30a4a05042f0806517f905060c080b50d4e09fc376852501161abc175814106220c2a0a0c18105d6068c0cc80b50d4e09fc376852501160c1c0f285a3064e1c9c21f80ad028213b2175c181016a1a9c13f86ed0a4a0c1c1a183510d5e405418386ed069e028c17582d68687060405a86a704fe1bb429280a30b460ca4175909d0a020022175c3070f820564230921709b102d60c0827f0d5e168c1a180b50cb2172c886869107220e0c1758e5287231bb4183832516662c248d987a90dc10e0e3768659221a07241888e528393228c0e48068816b060405a81a306860e0a0a0c10501ca0fa205ac6ed030209fc18384350daa1abc228835305ae0e4419280b506520c9c22b85450ac224cc05681411f59115e18386ed06a6189c7ad843f015a3eb221ac181060e057c13f86510d9e060418386ed07220c9419485a308b2151421a8158877b185c30883bd081111468758390886b43cc0b78761230e25321f4c16f12990e463768181060e0d44154828321550bae18381a31cba06641758391054a1cac38f842300250e4632c8099114601a410d821703b20e4459043e3885232b21c1c6af133a4c244c484f909fe2d421b0c651204a18dc9498b028687060413f831782020604151c2a30a9e0c5a151c8730546154c2aa854515ea42aa18bc873034e1bcc1838a4908a2129429e42a390e62924252873484ff060418386af0b46009c0c886ed04fe0a8c353825706850a8e2d18191004e0ce437682a306c20c5a13fc6ed064a09fa18bc3170d5e168c2538b411fba1aac4318ef5236e05bc2c1858708622dc402b8ac8854706042d18191020304041514361862e19f219cc03123710a8e43983830ebe1dda13bcaf50f09077e3c09272839306f40e4419183aa009a0c0c2770b460a8c0c882c50d5e060437b92c283030ce40ef818105460b1413b83610be619441f183e5a5e64aac1b443e38bea168c44f8b1319521afc2968a54867309dc35785a322d106460c881df04ee17fc2d1800903020a8c1628651085617d42d187cb113e2fd419c8ca90246116a19cc62f22ba0f8a0efc50904ed064613b85f305460b140c08a0d164e1aac6598b3b166206441b487a303be15da13bc277261a0f9213bc3e50d560a8c359883d106e0604162869d04ee28340f08339139a38f45b043398f7619442d1864b16762b5c180821d07d20ce45b343e98c962b5c18088d50ca21bac3018a3107de2d5c346832b09f2125c2a889a884ef0a8c1f282c50302283435586b3106e1e840c8cb3b1662064413b83e887cb2c9c1f282a326120b1456f86f7178a103e8fd8e15106d0f9659383e511fa0a8c162818108ae1aa44918bc5177a19a4278847909822eaa19cc18f06720cec15c87aa87c717d43ec42a38546168c2f982130bfe1e7c004436183c2084a170c2ff06c20a9a151c78f05460b841f185870c861af421a86ab2376208c0f643e385461af432183e305c331ac151840f1122103c17082a3086b190c357888a881f0b8420782a285c30b840c084338cb2443416d42e18546190c35e840708660b8498484350d560ac43b892f115f110d656e84f115b50b8641f82b105c227f427889f888670a8c203840f8c861af41f1c3e308490a3e2a58451051d0a8e151840f0d4e172c0c0440f8546103c219930d179110ce3768433086910ee21589d4886b10d422b86ab109110d64918456881f103c5b84433864a0fba207c40f046d10ae2cb866925e60efc97644258aea07aa207c38d03010a8e3c7840f0546218433e42a395ae103c1f18b710302192c21284a70d5607ac35f847105fe0c9492486ed054646cc331855d0d222c24063442587c61a7425386ab0d6607ac41b86c1161e13c4596440f98d6101e04582da8807192c56b403d8852015c38a869300790f96593930915bd0cd627a8b568303168c0c04321805e04f20c0c3210c020604554432186424c3455a867c86432d340c0c181066a0c841f286490cfa17fc19882c5001217cc3cd43e58c9219f47ee869b0f7e2f1427888bd25fe3d8c05d915319510c860c0833506420cc420743218c9219f47ee869b14b62f1429c88bd06421e443ca92ff10161b1c26d867f09450cd68b386490b3506060c08433025606060c085390c92100a0c0c181025628aa0c0d311141902860508181012231ca0e6c2b9039906063c78181004e0b120c0c3e50302024405087c7066a29645b58bc319260ac444092f10d8243248098773080e0cb457a43358ee61be442786b303d620dc35f878d16ba22f45d84181866a19340c083e5814202443c441818c82028404883e501260ba45e180d717e60604348905e87cb02840488b10866b) (q (ReplayFast.packedGroup 6 0x164402b81cf03a204e42178032851f078405d86550d4a0a3c16283b111e90a3e05d82c5052a0b143c78b5711aa0ec4278828f16cd02ee5b582b5002a02ec5b791fb16d6459c15a801501762dbc2c2878f16ae20dc40380bd07b90ad63c7833481770efc15a8b6701762d84262854681772dac15a8b6722ce1a6c49182eb0d662d34174883901750f761758b4c87630ec43758236878711c453c43b185d623445b543af820a03944a6422f83c63862058c64f163608bc05842e3a04e0b8a120ce8304810e8e3298a4a87230ebc1d1839116d64c345e14391875e0e8c1c88ad7261a2b7a1c8c3a3075e0ec40ea82ad07862cec238839087870e8c1d7930887630f0c53c43af87462db40ea85f308024b0c29f821322d20b542f183af0c9622f417586010f2a2aa467e86c70a6a0ec455943af855a158473d43a3855a127c0ea839185aa39ea1bec1b507c50d4e58a8cbc869f1a0c75142e38dda0aa43938e9084ff1bb48c742478da61b2c1a990eb069d019e20d91d680230f6c03380110e1d090678a84e480231f0c39783af00223f4211ec2e3250908363f683dc839315bc0879029115106962a69048831b1ba491c90a90dc103e667986d480832394020823d01f208340c6870d052e1f5a07cc0f903922dc207cc23d039203e402081a5090108f625080410462072405f8a3283930df40f0884483631a8c3748284834b069411e87d6831b120407cc37d0fae06c407c818d263e123a0d8c295094103e607c848e824f219c8c640f981f2126425086a5060e1bc482d837c81f30634250830701f2458424c40f986fa01044228231094206c43288a33034a010410684a1108a08c40d880f9228e1e44090881d024e445a07ccfdf117a03e20d2cc990a5e32f207ccb770a5e2de2020c37d164a128412380410392196472985cb221a06643468af501f10106123837d164a17ac0d2804100ca20aa0e4c37d164a196412384a10b961bb4886868f0d2209fc12083910e560722123c24706f9093609a85c8848f0694592824d05d6128421a853d048e01047aa84a0849b1284009818c848f091c21d830f01b5091e5f1852f17dd06960d28b24836304ac05f41a5894212941be418d992614bc65a40b5812e0e6c234405b86524b7a00bcb170ced004e72989550026009400b84a7048d005e184809902ba004c98e86a50b2217bc075873a802717ac04c83090cae004c0cb8017234622942338545071205744ab81cf0aae04c409980b523c20314015c2ab1145005e00b8013034a35042f580990612195c0ae89570aae00ac0998131031a0e3c258849b018a472c451402b81320c242db855723e6063200bc013032e069408385eb0132050c32b82310d4a00ac40183890b2609348c9805b1e9e1d142418fbb08b617d41e4839903520854451902d20720b541628ccb002e35444208db50b9a36aa00bcd6b108236ea009c65712da17ac6a08d5f0026091c21b83a3234617b49048017048206c22f6c8a50bd616dc4ab43a38bd635041d18f670bd9091e2f583890362030412345f58bd61834258895912ad17be2f585ed8aae255a05ac0b5049a2322009c01323260e3c25845eb8d4a172a2f0cfdf0f163da47e691131572447a0b4c4b702d1036e04c83091ca605740c580da8b7f0eb48d945a98fc617ba251c6a50945169e1048ab70a2516968aa880e8b3b1a8448745998dde15ec4b585992046166e27284eb099241622ccd0b10d7200bc263905909cd16361e692870f921f9c281449d8d3a12722c5c07d215d160e5e680651785156e0ea8d0086371abc2df8090852b0c1c35286ed20b5005638b801518aa1e3c28c427b873604ec93040f18caa1ce48d78354808b195c2c88025043a04ec57180510089017e15881e30ab622f200acb430dd21adc374827b17aa166460083250dc219740f482d113862a7c5c982b1001224b449485f30c0e313c00a8ae50b0622f200ac1e30d5a0ac445e92f50f221e2c2c5858d0ed61e5c1018205059e0b2c14a805f01e603c418d87ad002916665c980090b322b944b585f30c0e313c54f81e30aed1666351827b17aa1ba400486572261160e35681e300121e443c588150f2e0b2c18686e10aea197408e8c528aef22f414b8fe684f72e4c004896b0c0e313c2f98a9f16861ba40048fdf0f221e2c40a879704f60c3437086e30cba158c08e8b1718a515d601283ee847b0a5c11e90511fbd15862578c1e8aaf07440e780328aab1a642d891888aa71bc40064551a212055a0b5c17502d5152603282c48a8b020404384668a871374776453d975a14bc5df45398dd618b2284c655235500f6352803d0b2208748d3816d0e3645144d18ee90d311416352905a8a031a8474643e98b2e0fa227fc5f90b0a174227cd12d10b913b626e8f3282f705ec0be91e489a336fc42f8d2682d7112c0b59238899f265c4c9425ba556462c12d43a580360e92140c2810895130e145923308950e5e1cb80908983125482144af959a0a5c58844a7805e02641268754828b05146f544a58d461ba478344a38c9e1fda245c58912390a7e245829e893b1a7c3508b52893333042978c9a891f23bc5b34481983214bc6074471852e2b5a22dca27096511663258a7086a71b2c369835288af0e7426c4451998214c463d444986f22d1a21dcb690a5e2d6221acc110a5e) (ReplayFast.packedGroup 6 0x66682c80e52381039e80a8322817b1bc47bc80e70de23de400a8e3b05a21e3c05e819909de274a0cccf7909fa005205ec45913b5017e02f8e3b05a202f43c7801513c613dc64b40bd833202f437886b70be6457c3c78bc51986325c56085a50b59066605e86f10d6e17cc1d4819922be069e5e28cc3112233220ccc6f10d6e066430940bd96de01ce3788f791c76005416889a909ee173202fc05f0b821bc435b8613040a01cc05e8199860e1bc428240bd87a21a8c2e0928b0de21adc30980bd0332107c27484e70d32399c1af8f7d264a04ec05f41999c760b44884815720c206642a981a71fad066680a85e0817b38ec35185c125160b4437886b70c260d240cc8075017a04140d3d0cb0b7502f60cc8e3b06821a8c20f84e909ce1a648558e67162e02fc992407380be08142e08e3b05a21bc435b86130f1e0c1c26484c50a0a01cc13a81a70dea47f403a80bd18ae07d205ec0bd08b2005213ac6f11c76170415084c7051209d403986b70c260c1c28284c509920b441e8828c85430a2c579428d8a22418426880bc85131bc40619015078e214a13ac4c91c760b4437884e1020a405442940739c76170437886b70c260c1c28284c509921a5c34982d10f1e1a8c555864f094609d4146828900e6435405e813b09a2478c1d8428d8c9e0c1c3788505098a131c3498e3b0332166c5808b170c6d0a262e08613051216f47fd9235091e02f2144c03f008602f42a884d0840b170437886b7102e184a05ec4b3017a078c4da40bd802a170422280ff051101863c78afe80bf176471d82d10de21a8c19880bd10da17cc306878f00be2b7c57f8b111342078c2c28061117a0ea4292878b105203ce15886ad0f2e204448982cf0ba212d407784d480bf38ec2f982d10b82017c906859280bf1ab40f188bd00be1e44405876b231a081408689e0817b38ec16880f30bb21bc419886b722be1e3c2f98405051a30fc05e41699c42000470e83571c3502f605e8c9313c213cc65a40f38bb238ec16886f10d460cc443685f30c1a1e3c0b48f07017b16140c280bd061a03cc35682b103c6403a0c2cbab0bc6317a05ec585017a03ce55a8b9d22ca22fc25340bd8462018487c89c908021974225406183c60ac435685851c2a22f44a487670f32204c3c8804b00c2080c16782cb04de1744405826d01e611fc05e893b054105a62e08e3b05a2324c4f08bc303c606142f58168830b38ec1a0828b0886043e0878df082d331cc4bd8185215647940b48ca70cba14ec66284b7091517b6924811082d31bc496f90ab226a05a22f5c6f10d463c1a2f1c6490b4a45922f0d109020a1f140ab45d99c760b443458b67135213cc2e6c78f16ad172630783508b8717dc69745bb9c0e34a40fd8e028b53376c69281fb1bbd0a0614182808b272f0c8c68bc48aeb277c4ca87871365129e15f8689094d07be7ef8bec82db04c40b681ef0df6194439686d90c711536158900e884f1614213454b8612189224dc585117a17e446041278bf20a5c09340f78a6e0b0c07b85a90f25126621f91e48903192429881b484eb164413a89d888b313f421b41698ce2031a070c78f093603843ea8ad081c3152c559849b09322a64480896b159a17cc3058a87159e1614356848102d227c4070854c82d329e424d8ac5031e22f43c687b3066e0c3432f8abd0d7e05a2070c49b00822acc53c86c101c22aa4252845923a5126624c849b156613cc562454d83622a422a5cab309362b142a3c4ef0029039e0738942808b4c7402241a582ea069212dd18504b50c6629a83188a8b08dc5b9447d8ea211f2070c69d01c114f66158b208a7317641b4452f8a6e1f92260c78f126d129e29a8a2c84d707ec135444d808e1132250c4b702461044645882e893722b416d4499a2b2266a1bac3750029123e88484d08903240456686e91ef22b3c2c28aaf14f20ac475140e7a52a4324809883b18d6039a238d1cd0e6d119e15c8490807b164498e8057004a1d0401e813888b732ec5df4443851634aa15ac66925e61bdc10b818c8457004c01e40b18cd209fc058406d80da08ac2604045856a011221dca8f079610ec612898516e510ee61283cb0d062dcc19d89110f6510e64f084f7192510de27b8c8c83870a5c0e1892a886b2bd43584425860a18921c9c39313b9106e3768e4a882f153c91c440184de458c48b40e78652039a1fdd2ab1f020972073c6a30a9e43241fd84011fae039c01790b109c91006275899f0bb6460a1fdc6ef16c60fea1f1c9870b750f76471930d119d0ec67be8ffd23010dce09185e086470c8c72441a18b86110a0b9c1a115c205cc0634335964e078c53c42378f1e08dc46a82da85cb1fbc3d182e481631bb4352866915c202c433042ef8d5e032c04842e9864a1bb42ba40bb86e602ec5b888d50dd60a3e8648a09065a0cac06340bb8f1e08dc30c82c50c32064c05d86a505fe1bcc82d841708721e3c5ab8b610a5212dc35f869b10863da4573419385d2064c5b886bd051e1ff4109878f16ae2d3429a842485d3064c5b886bd051e1ff4109878f16ae2d3429a892303d5064e05d864f0d4a0dcc375905f0a9619845b782e911e60c0453c8b3b1662064c59342e986e61bac2a5866112461e3c5ab828f169a14d407d82e916621b043fc81ea85d302ec35283730b2214e41778a94856b))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc71d8e450d420b4435184fd05861e444058f2f086e01d447992b0802300444cc401f8de21adc303860b0be638ec168801500c626643c7801193a627d407b40078bf207fa002c78f003e1bc48af86b700be38ec16886a300760014884800720c23fec20283fd0022436c0674011803e1bc435b800707fa101471d82d11ff6418400291090076017c8af804e800f38ec1688005221200ec003805f003e1bc48af86a321b600440ea85bb067e40547058105005a006c01780dd0992039488e8699006e16847028619036e37643a1809b1135004671d82d1000a00ec00381110de2007c8af809300220cfc1528498806f376c70b803705ba26ea01bc10f1a5500d619a8b6e80230d440738fd6800b00ec71d80070222017c16886f1003e1adc2f9915f07921abc19880cd09a226a44dd8fdf05661e44405876b000a08c404980110002096c01a83f507f20eec01b89df1366078c6958e1b07c2388201bc001006e20c405e864922ca274201bc20705262a7201ac00109a2012427484eb0aea12d4262853b006a34ac43584ce806b0acc4188841017a10444e540118de21a8c12b8093013a09548f3400589a20f240ea8d291bde37040688165006e0014709856f0a061d5c0ca400587f2026c0028e0f006a384423b8010806f37bc0b280d1079200dc0f981c91136384c1fc8048819b00ec71d805f05a21bc400f86b722be41847fd840507fa0004024804f03aa38347078e131bb237041c0823c809f0004118825b02d2013c06681e3143900ee71d805f05a2007c37886b700760ff42cd817d025100ee00f8e3b0de2457c1a4803b03aa03fa01dc05f000e38ec00f86f122be0b441a480e72522044c01d83470d6e17cc1e4809d230a0ce42d48125000210549a681451b8634ac0868364828b078c3f081450296059c4d48b1f1646170c1bd81fb1a69059e1618791101645948e98b7a829719245e14145963a2e6c5ba8ab504bd049671d86f106920d1c04e86a304ad02762dd81f903ea096c7ed801d0139044e82c811301cd00ee01d817d09ce0494275403b9c760b4401d859b0253153c0d640ff898616ea01dc6a31c760b4437886b722be0d241a3834107fa0fd41fc83b901ce00ec0ea80ff03b20af4021812515fa1a6482686312155049671d834109ba479207fc6a309da479201dc3bb07721a8c2dd923303f207d40fb8f7b1cda00740e3829d098a00ec1ae81291e9e096c2e383cf15dd039e016918903ea16ea003c05f000e007a066ca4514ae286c50582b1017a105451c404f9bce293c1ab8144800f38ec06682ff0de2457c35b82d10d460c948d9804f265a197c22581d508fa0be40038ce28093442402440cf800207547018e13113638347078381099d012613c84ea800f1a5c34a82bb057232fc1fe83f5077216ec39b8007009103360fc81c5051611ba027c0930de20c941f7865f06b21db200fc4c3003d00ee04d809d01263f6a00fc6f10d6e017c102801f0076013c067804322c20c1404d404f807638ec16880750b760d141a4833f009e32fc25a8697098a033427584d10a7622d44d484cf05ee26ec2088288819b16ec71d83450de21adc16881050182184c43e82a8809f1bc4351801b013a026c32c825280771bc435b86131c760b4403a803b009e0cfc1a483450de21a8c0738657054a098c07f92df019903fe016929901ca2a9488485910451039e71d82d100ea00ec02783490de21adc3519015019a2a942d7834a819b32fc08284c51dd2134444d84ce809f38ec1a2833f0bda0d2416888550de21adc35186130b6e16c45528cbf0aae131480a81051dd2033201dce3b05a201d437886b70b76033c02780e709d6139434b803a81cf38ec37886b705a2039c2db80ff219632fc86288b5019903fe37886b70b6238ec16888550d46024c46b8aa50aad039e37888ec809f38ec16886a3009e166a067c5b50c25033626880150542133a027c3471e2500ee35186f10d6e38ec168803b0992142a01dc555197d007e71d82d100ea38ec00f803b012638ec37886b700761bc443e861280770b4437886a30076041482c80c3078e039c107403b805e432c1e390270b75007e02f80ff040a013c3788e3b0d46007c26883410692113c2dd85c304da07ec69182c702e200ec0218257013500ee40d8d371a6a0004066803b0882033c7be90d308ca34e41ef8b88819f08c43ad80cf08da059c69c401f80be03fc40d82051c760b44351801f069216ec092824521a612140b38f7c824b010c04d84152401007e71d82d11352017c10284cf01fe136c40d86f10d46049417f824b005e131c1e090d709ce0abc15f87930e960b2c044814b003e16ec19c887d1ef9007e17f833f003d052e0908183029604f42f28040859738ec16884cf002a09141508183027a179425842a193da293a125c6a31c760b4407f84cf024a0bfc00a90d3078e399c50880c309ce0fcc77482fb05ee0cfc2dd89f7049607ec435412589b6206c0928089041e434c122c5c708ca26aa00fc2f726522844122801e824b26a44dd8fdf0f261d2c10783c71cce04941f980410296048c144c9d703c626ba07fc6f101fd081610282891e2238ec168923b1a563884146c3ed00290a2671d82d1247634ac70e827587b60052102ce3b05a201d400a8e1b07ce34aa05ec5350c92212a02fc0bd00bd) (ReplayFast.packedGroup 6 0x14c45b08fdf23a61e543208645107a32ac55e842b08a632a2035c96105b500f601e80a516c22fa460b801500d60dac06b80e7194e03ec5b040e79fbe474c3ca87e9107a0e4c35940d798ce2fa432680d7176901ae6338be916c20424035864d160a039c7ef8795107a1acc1c9820b0fb504266338ca10a62474a07dcc1301c1029607d803d16c22fa400a8399071e32a44ee82c0807b00f405280fb85d6329a052c03d002a2d841c789dd014a4274641403d807a00540828b61160a2ed463382b1261a19341c989dd19061fa41b881e6807b00f407d8125194d03ee01e82c5065e32a45b0840f194d00f604881cf058a00f44ee8b61261a2ed2073c6ab01ce18240e582c480730c9401c85be81cf1aa45d940a589e20b0c0528e3081b306a421840bb856e053204ec3d3002901fe1e6801480fb4b944d8861480ef2b644dc930d01f501762848090803704fc09e801b01cd00e619283070dda0874371878505f2060c57a40278bf24592000c0e100ee009c0008039106e114c4c0807d0dee02ec45c805d11f501f648488d300fa009c47d8ee5234a1e8a03dc6510846050431b4045808a042203cc29701c101de000802706620b12013c001123201e400080771232009c03d895f052a224c0a58397129d01de000807701c2114c4c0858f00fe01ec49186b3042618144ee864f002a0e3c1c280cd2556217203fc0e100ee00044b884fb08a600544c0821f2096217203dc0011232019403b80e1032623ec35586b308a626044bc800100f601f4109860513ba00541c79147021e02c203cc06512f101de41b80398f1a234c45e88fa8003051448c800101b222e2000c0e1052e02744c7800100f601e403e823b0efe1d2c88d8129031601fc1c3805d11e2239c03b9153007104a63be87b71fe501fe04e829700f201f411d877f0e96446c3bd8f69131e000403d807f03162d9c37786f91196444c01c88c680bb0ac403c807d052e017206cc78f02ce04a4000814500f601fc03c81491196230c43a8b67118e12dc0c780d882930524094894f00f601e41c3814b0e924694475414b80f601fc03c814a8293059c0948001028a01ec03f887f1112221488987f50e9a2572094c129131e00040a286f910ea230c5b3911b031e1d2c3dc91290cbd04a60a9898f0002051403d8079029223ec374816502fa24141808129121a0f5c1c3417d8292059447d83d72235059637c88fb029201ec03c88bd0f261d2c1c3915319190526000816510f104a696a8847025205220b2c2b1131e1ba4000865f0ab24c6435b830d07e619748ad85f310e203bc1d585db13021ab40f182cd0e16174a0a9c00105b20eda087c909008a25e204ec001112501de37789708073160426d84d7220a3c2c2be88b50a1d00064c7816700ee257c00081b10dd205f403d807f0d7e054c293814900720594350810f1162238404e88e682cb1afc03d807f115e2314463864d02c9043e00086e902fa06c40a98527029200e435f810f116624c43269222821f01ec03f810e82a701ec03f88f116ce24d4295814900723234087d113234a1fba04ec64d239d01de000813502fa02fc51283030d4601dc37486d5087a052402084bf021e1eba000c17d00ee01ec03e86e9013a4954000815323ca48e40c48e5b001e39040bf807b00fa0d8c72c856b12e1062631981dc82a702740be800102a601ec03e8ddc82a7495437481dd0c66112c0c4862a800306b403c8000813b1ba40be86a3013a054c03f807b00fa395c0be81c1037a3d720e0c17d00f601fc03e844b0382395c11381bd837a39320e0c17d013a06b637486a302a7054c36a8149032b1e3c020409d8dd21a8c03f807900fa36bc28781dd013a479422585171df6207c2bc409d80f201fc03e8daf0a1e3d74016809c82fb0c24351878f00821ba40a486d482d3451410e82bb05f20cb421a416780ee0b6a0b2d21b2225052e88987eb070d0516002898e825314cc2988882824b1e3c089c125191a044c2d184f50011049627d81130b460022089c2eb0a92060403285a30d5e04443c78041022629045b38c8d02520dec5cc8c691826481435f86c1024a318a094c9151971044e03285490f1e010435785a30222044c324823723a613c432480410302168c3578a1515b21afc641822d17c1044e357854505d62e7435785a300ca152408882eb1e9a1aac359878f0226010441b859d0302304c56c86bf154604961168a8a82270bac55a930d0fa1044621586530721043e22b871a821b1944231846b012e033a082c6af072103fe002886881db024c37691b3064a15649248359087d039e396832105f10396800826481bb00c4329859f01b9037e32981d90382037610d80cc81a300cc38d8218819f021c19340cd8c72037c31e40a9953627cc0c78ac6813b43cc881409b83de2d9a03acc251982471c52f40738d9a053a033cae1018d018e023803f0811017e5499245002631da027c0a90e6a019c338843e809301943e6403b99e21b5201bc02f07ee3822017c00505ad007e955918b04b900461ff88bc800b03840028073000a00443c786f10d6e181c30580151c760b4421c4011800a017c00f86f10d6e181c305878f1c760b440088187073e34d40768e0c8023004471d82d10be6005437886a306f22eac4488c9900ea109495840119c760b442f980150022)) (q (ReplayFast.packedGroup 6 0x2a24216800d0d4a002c7418f328017432c0e982bd00861a6428a851b00e6002a01ec0630b22004c09f8091039e156404f400380aa018c001803d00a6004c06e8fa90a72016635787db0cca1acc41b878d013613c45f08fdf0a89014e02a81130f1100f6357800d0722015401e85f300b2014c359405980c6015400686af0d5619944ea823f10b9014e35788370f1a026c278805a807b015403b80630b221a94001835b22fe3a3c39088010ada0052001c063018a19c401e805300b21a942c8927f19c20a1c11080d90dc2468c36680cf09921a64074815d00063ff409d4059801a018c338803d020a014e062865308f2085c45d8a51114a46fc16f403d80c619c40628055001a1f4c25880530d9a00f4009821705be02640af91b123121d5201ec3c9007a018c02a80a300ca1644670805d06c6432c02c406580aa044c65a80550d7e0104357806480a7015406284b1079200f435f80630fa6194433880c10d5e0034020869b0dc205842158287021e14ec93f863b0826014c032cad509e2285456c405380823234514805280ab01944c180550df200f427a8c8280ab01943b1892300c61dcc35f852900aa01b445b81eb0982051a036c6a50c9e047a032c063071a0194050806300da00a400c931d03b501b603186eb051e0156006805480cb019400686af00c60cbc03692c3011501b6032818117850196032806d046d0196032808ba61a08da032c0630ca6164400686eb065e0bbc98e86a50df217cc024814d00ca0364466862480db0034031832f05861e5441e8bc508a60382022c22b0089019e294870880c70034162405ba4ca1512011c023083500be05986c30935008e192932d25ee0bfc01186ed2246058c017806702f900be3768325265a0c44002830a804700bc37686690dc20d0419e832519ca19842cb8ae100da008a017c063000a00bc02d92c30dda341c21281d51d0d016e00280630c2100be1a090ab068e0d04017819d0bda2bd2006c00d13d2016a032c66f0486294c1d1405b801a016c058808b019a234428c800d00b602c404580cd02a601944de829504260e6484e83dd04262b641a984f124a503363768505104e153c864833d0afd02c6032800d00b60a5435282e080ef0f2428c4065801a018e98e804e80b7016c203815300ee016c006809105923df440089bd00ca018c57084f880ef003404886a52196223c25e8f3307161362032ceb30082084c35781291681018e020821300ed016e376800d012231ac02d80bf0d0202c42c8864f0d5e0c940b191b303d21a940a98f7d06160ec40668349049e405439883e302ae18542d984dd00c5016e00686ed064a1b848d986a505fe054c23e82a70c9e23d2024c5f30ada17ea00dc3c9007a1afc03b400d8dda016c006819100ca040400d8049034605bc84e89c08093054c00d8101001a012405f806505ce0c1c0af81590f3a03ac3728041027905be0a98101001a0124032804105ce04f610984ab1445012600d83070dda01248348df5009d01260c8800d8202006c024813d00361bb418a800d02cb1cac0b1c6e3092a1b8209ec01b020204f4024c1a30f1e012209ec325061a019400d83070dda0c54393813d042605bc42786b3106e08dc0ef8bf2827b152c57a868d0dbe12341d141018036040400d82a30321006e00d813d02a6058c0b981650ca210ac00d80650b2a0f2401e86bf213a019442786af0305006e0b9801b02c6194c21586bb009d05ce0bf806502a616540b9816302a6084c1e4803d0d7e1e3c56c90ed261a0f520bfc17308be058c4f788a10a9e3bbc2a08de1075d05ce00d816302fe153c1df84eb0c36153c27181730af505fe0a9817f00ca165419481630dda05bc0328ae10426054c1e4803d0d7e1e3c44e86ab03d64cec063417f8dda4b7c37686e102fe0c1433a88d71c860944497417f8956006c37686e10ce6084c045819102a6058c1e4803d0d7e1abc413909d008207b42c1401b82a61bb417f832501da05fc57091b30dc219a400d82a682ff03b417f815302c60f2401e86bf0d5e1bb4635812500ca213c2ca817f014207940c1d2c315aa07aa0bfc0ed03a905f637683590831059e24484ac82c7058c0b2c06502a61bb452c8ca7046e31ac5f9878f0942324a0b1c0650d5e1e3c51041538ab21bb437191d70366188c39340a98152332c22d81e3170e063c50f414d8cae164409c821d212e1f741d0414b842224e20a4c8bd22da3fca0a2c54f0b32404a0a0c3e31ff904fe0e891a7012104f60ea80a0825306ac33c86830f61049637682ff23660a9c192831f017e0d6400dc563027a485400d400180020962087c62b0ca61874528868d1e0d02f61bd8649017a1a1c34485ab101a0c62084c52d1f9a3da409185a7223d007e8c2801e81cf058c1bb8448814b192c0da406b814a01ac65040a58f1e320c277803d807a32bc052801481af0b0c36287911016009a052c0a516c22ea465492950be624046538abd0b0a035a052c0a51202329a052c78f014a32ac3218af1008225ac2f9837c814b029407340fb8d860d3a073cb611952161437486b70be62af406bcbb5056222f40f18ea30f161b0c07940a58c161e6a01ec03d002a029419290c900ca329c5da8b611942035c1c9930c81af13c464140a596c202940328bb5194e0e3c4ee930c814b2fa40358c671942) (ReplayFast.packedGroup 6 0x2b63508842814f44cc035405180160352013c0991fbe451c3c5878d04123da43d98261184e0a4c63c401b8036029a00bc17900d5003e809896b01fe05d40078005055a009c00b90230a9e13ac08b85bb01c1009e013896b01fa105a013d023000a0b4c059802712d60fe43778f7920461be42a78f97219202b426088a10482259408a8719147d009e37780b31ef2003c4b5860d020e014400b86f90aca0304254806b01c2130c00282ad033602d40028027006a2dbc5b581271675009e0028147055a25ac2f986af016e2f0c5ce8bc5170a14ac2c28027052e038c75188051cfa11043448f690b1a143205bc005028e25ac2f988bd0f221dac05b85611dc6330a05bc8bd0f163da43c8877d10160ac44b585f3000a1abc42d918d1d46163463a8c210d0a14ac14d81c31132032428640b5828e2b5c5898adf09362c42059d0c901661bbc80986dd0af902ce0a2801500a2005c4b59023001e05ec6968573229a48e40ba874701660382028d023016a046402882da816b25ac7cb8f2300320b6a00bc00f111e0b6a007d0130a9e003c377857c801f003c24480b50dde05ec2b9925f0eba390c8c88016801f02d40658e43016e153c91c84930af6003c8a640cb9202051205bc0b7018202d44b585b71c860b6a060c2990812005205bc0b5204625ac7928fbb1f2d02d605a8281000a0aaa05ac38305b502ce0cd898d079a351a058c6f900d500360068198814f00340b640a3801a152a050c00d0a85027e0068624813700344a24097801a41a2048c00d0fed022e0068524810700342e54081801a0a1203bc00d20bd01ce006873680e30034905406d801a3c1a033c00d02a90196006909a80c700344b1405d801a3dea02dc00d12cd016600690d680ab00347a34053801a1a62028c0191ea1012616a81fc807f0de400a403d801a09ca01dc59f005a089415c803d00a247d201bd2f90b2e4c52006c00d00aa00ec347931300a5003601d804900761a3401f805500a60ff435186a5001a1b3c30885f107ee1b448308265006e0e42029c6d10d9e1b2435286a300a64b0c07c4053807e4d1402a403f80761b3c3688cf119d61a940ea803f21fe1a3c00680e51fee139c01d8cf119d6413c792805280ab33ac038803a80a700ec6788117001a1b4436486a302164c5c2e4403b81c200ec02a805319a101560068cee80a707ec676404783f6038201dc6a50d4600ec30892c303f2340400686a50da21b3c0dd805a8077011c01d86a503aa33aa023c0530bbe018c680403b80a600ec02a85dd1a1a005420580471a01015601d86a50d1a1a8c2f486170812003436886cf008e254a029c00d0d4a1b44367805d001a014c67c4047808e4112029c055001a1a9436886cf00ba334a01dcceb00b200ec35286a3258600ec02983bf0be6103201dc0530da21b24367803b07f203e201dc05319a200ec2064063801a1a9436886cf00bb06ec955805b8922075201dc0530d4a1a8c3478611007603bc394403b8d461a9401d86110b8207541189189001a1b4436486cf19ce33bc16a82d720b20cc4083835104d60fec6764053a616005402d805319a9016e35286a30a7d0166023800d0d4a1b4435386cf03aa0ce487f83a708ba039201dc6d10d921b3c01d405584020382029c3f107ce342a024c11719e100360248df500a6003415286c90235014e0248df505c50126852800d0d924974155400d8d4a1a8c30886a50d464b0c0248d07067e1b2496f804900a6341c19f800d0d920592029c6a50ab5012635286a325864d0a006c6a50d1a1a4436886a30d4e1b3c0428087016e02e4440907122ae18f46678d051a1e19dc4468d150c3e25f44c5894b16e2241c4ad89750d520acc00640438ed23b8a001c78f0005003625b80668013194c15a400380c600340018c93001a01540018237001213c45dc8abf23fe32c2001c0030301003602a800900b20034112927f0cde425c7ab805500123a0c2c88049008500362c8864f263a1a94006909700a60f8c23840538be60154021c043046d003602a864f263a164400680530d4a0f8c45385b880a71abc2f9854500874c34424400d8012087432785910d5e0bbc30a81408013018c004800d046e015432783e50be61abc98689d4801b19a410f400980aa003403b8008801b018c357800d022100f615c85d48037025c328812d026204d40418303008e0d0c3fd84690e4a2bd4949832b06c21a54053400380aa000c01e830300c600343578391055a1a9498e80430b8a088c00d828500a604c4096805b02da08941788ffd01e1016e32780b50736025c8d184230a7a12c2029c06302560034357839100860c0c029807304f5014e00686af0722018c2e2931d0b221a9484281cd00ba0c6c39b401b80c60034001803d0d5e0e4498e830301223df4865801b026a3d640a780328037003402a8003007a1abc1c88063008617142f980410a72006c30a40438c9e4c742c886a506060d6c8bf83e3037e240c8658ffd139e0bec905866f02da25ca01ec30300c618640a1800d0d5e08c43298025049a087437b800b05fa098c7128611258a0b549a18821067246247528db91c3209c40db90931ad200fc06f816d01a1002e1818081012a05a4098812d0869000e02980030d5e018c2c8864f007a002c214836f1512032a005c00300c61644327803d0122))) (q (q (ReplayFast.packedGroup 6 0x1ecc00e818b02160cda00ec029000e0364089811501f20072014c007016215140728105006e0f6409080a6803b0c24057815f025604bc58b809519c211e40b48032800f001c3c780dd0a8a19040148115061201dc07184f302520364089800b01be0acc7b182e502420072014c0070f261f8c3a5878b0f1e037425b80eb022a036408981190a8a1b1432080e50212134c06f80fd088e0ba403b8074800f1e3c06e811501b2044c2a280070dd6028c072802906e6037a003c0070f1e037408a80d90226151407289e9020a00a420e80de800f15140038fdf01bd007608980d9022a16443208159032e007458b8638800f001c00580be807304f40ba40378f1e0372015c02b000e25dc05f402b8a8a033407280cf056200dc078803901c6041405a802a807303e416d403781f2013c092402b8f1e037409e92f124621afc35e80a10266029c05b80d5024205bc1c3808d01d5009e68c828d046500865368a6314c22244537401d84120c2403b80e3046200ac06f854501f21b1402f821704361e3c027843f01ba03c400e811301860324186802709e61b9c09081290cde1c8c0ad401d887e007405380a1025e02dc0b680c6803b164425b84f302520084090911f0f4a1fcc289841308e6007431b4021887e16441848021006e1c8c05740378172090c4df8032800f001c327801a806305e406a40298b221bfc029402581ca0dcc06e401d82360b540d2816501c1001e012830300d6068c003813502b1001e0058007017e01cc2cb806b03461e3c181807b2556013401c8103006e1b2c389801d005200c402e83a70eea39a431f85e70a0e05cc1de8ec100de091a01bd2ab0b2e00dc31e866d0cd63a0c02d404d800e013203dc00b000e02fc039878f008200ac0268597000600e442c85f30d7e02942a24039822e14fc01c4073800e002c08d878f00820754001802b258618446818426809b013400d406b8f1e0834003c00b060601ac03180b30722043c003406b81220092031c00b0ca22bea028c02f023500e630b84b303aa3a2a015c00b0199006e00d805080430e740a785bc8037002c1818077017e00e407c8111022a018c00d86d90db649fc670822522de008200dc30300ee02fc2c8801b16660bd49498225005601ec063401b8572006c015c38907360d5200dc2b905760c0c03b80bf0b2216f4086802b05e6006a015c30300ee02fc2c885bd00f60be40a7802b096101262a380dc80731e3c35f830300ee0104011402b844a02141ca90850275009600583908047033c911854480430084005830300ee02fc9498085105a18d4373832d05da026c58185e702e602e4575814f0e0a0e7409d861107650086005830300ee02fc087839100160c0c03b80bf25e60894949866908e6043c784802100924cc41b4402186ce02fc2cb80b910f60e6403984b12345002e01083250656002c01182f10055008e005830301320572005c78f00420c9401c830d004a002c0118051826a029a01cc54f00720c0c72e826880730084192830d00160094181878f004604d403580db0196055c04380d1029e1c141ce819e8047000c07580f10082038c35e869d0c8603d42b4902a804300848d98023054a4cac21f4021804208549958039087e1b9a01cc02104120094001800b0cba161c321869d0f1e4324020892680430094001800b0b0e190c18182f905ea048409a803911460084365812c80431b8c370853b0cba1fc40104039a5ae07c418182f50d2a0be4012800b0556186414186e705aa4bf408d92c30c223b1c7a581a08017009406a80510016390c17e8039200e0aac195814c80431e3c01080ee804b0c0c0b1865700ee151401280d50026017c07481798d7a05d691180ce82cb08bc06740f581ea03720b1c303026a21f40ba816302ca1b6c99582f9042a031a0bac1350606036c065806b010e1a4c1b6865701a2155c1ce85bc81b704d40ba40c381e2036c2a240b9818602e414f407d8aae01f2003c00708664b0c08d8003022205e2003c0030226038408d80070a8905e62c2922b0a8904fe2c2813f084d05ce24185e681d3149c29580e8805b05bc5098173016e00b4873401587d60052035c51f00d505d6290806a82e7148c035416f885201aa0b6c42d00d504be097806a82d310bc03541658abe01aa0b1c55d00d504d609a806a82af132c03540a1898a01aa02cc0590141011698e8044824b31ac09241558d5a3daa0a9c00f036105369958276828b4c74115414183c201aa087c66904fd012630484b3022e043c024413f8d8a48aa09ec78f01ba14dc07241338ab201aa098c65900ed04b61808466825704cc03540038006331a054c003015104a600189e480eb000c03a41278006114208fc0030875046e0018cca8233000c52641178006108208ac00311b5044e0018a168223000c4fd410f8006127a085c00309bd041600183ca8203000c63b40fd80063cb207cc003132103c60018c2481df000c63040eb800631ea074c00318dd03960018a5e81c7000c66040df80062fe206ec00319350366001924480bf000c02f40d580063332067c003179903360018b1881973d9c03540718ca6165c10b91250cda0a42029c053092e015c5c5830100ae087403840c983ae01aa01dc6590602087401d8490816f147403540b58d8a08e48e387491ec60b0a059c65b00ed) (ReplayFast.packedGroup 6 0x17cc001801f0042078c2bb803300b6003c02940218f1e000c0008bab1786003c5de401f8f1e000c0008b1115fe2c2c007c02d0a8d00063c7800100b6168c00b80e1001e020c0ea803d1756159c00f400f80160004070878f0bf20612000c00b01c217e400085850b461a8405e8e150f66035c00182c3012a01145de8b9d0f261e543a586c7027e0f5456f81410126020c50e919d08ea063c0908b7f066e0c340544001801601cc08380e10b0a17e4007802f097212ec0f185f90d5a0ac42c2837f117a252470a878b00961d9c3cc88130406055458682cf000209bc27f80d30e6605c40dc847f0b15007e3c7802900d22bfa005c00b01c10076309806a8017002c001806b16ce2dac3c780370131002e3c785cd0016100c01e85a303aa008c1e1806b003a17cc67d8003000e2d9c04d80910a8d002e3c78003008201ac005801d0be60c4c00d8b7080171e3c035800b0092168c010801f06f62d340128b7121da1e3c35e800316ce010403585f30d3a008c5938a0d16de1d6488c8815061a047432e8062804b000c5b385a3004600d45938a0d16de1ab40c78025052600ec05d8b30804b2c9c03585f300460cec02187b48043020c1a685cc80171e3c005803f01ce020c00f400b8f1e168c03586130be6000c004804100150066024806a802f1e3c014401580ba25ba007c0ab117900360d38b6e800b1e3c00b800f00de01ac0248249009a17041cf80a10182177c2eb801500420064012803d1e2e0014042862904fa08c4133807123f2009c6b68d5b136e052c163800d1a79009e1468edb1d4e3b540db831d0c3e11ec3bc40259ac20a3475740219d3a0a346a94019802e0054035804904920134007839f008e34d200ac06b009a0124057800f8006003c03e8054801f005c037806b00be003c04083170071003e00b8039002e01ac02f8025002a1e3c024804d074a4ce4036844d007a01bc12485f3032e0af40328019011219d403a808700c6031431583e9004e008402c800e804b005c01c801700d60124124806f0182175c006805f00da1e3c0268317032e02744748081004a251c0a88465012e39fc7a584e6804b01bc033802502b9019e00b806b00be01bc18b80810f1e0104026806d009212744a8824901820f1439181970316019c32080b100ee029c02c86bf011e2ef42a380788163005c02f925c815f061c6398375192501be03580491e4202bc2ed806e815f005c03580491e42166a03cc05b00f21152054c21d05f101e602d807915fd028602485db02ce030204fc67f012902763c181d48137283c0da858516dd02662a38b56803b017c00b400f803a066c13a8d4a8007003c001409581f6000a002c0051cc902467bc80028013000c0028008811b054c0014089800600140b54087800a06340014085800a04da041c4a5000501f60bd800280f700145174077800a41e203ac00502c101ce07f800280df48e4001406b92d6000a031c44b0005017e35a800280bb1ba4001405b800a303a02bc0051455015600281ae80a7001460f4051800a308a027c0051841013630380028093182c0014045800a2e1201ec005055900e600282d2806f18340014033800a3062018c005179d00b648080028057004c52140298026291a012c6d308d5008e0028b3a803f004c5024017a046000a00ac46100cd004e00980410a5a005a009c013002a324a00ec09d03350056002800301c224046078bab16ae1ba40078c8d031e052457f801d061a0c3c37186e117c214ec1d68c99117a1e443c988150ffe15c400a9191099a325a00ec0051476303a009c013191a000c5ab80170d7e4a542f980a500064a542f986ef175e2bfc00d8c98802f000c00280168037024c04f4013800a303c0c780050006303c5ab8bab01c21ba44b58149056217cc57f88910e0e3264186830f07de2f82005c31316e1001600280038f1e000c00e8013003603b401540038a8a007c118800b027a000c8e9923101be03f400e8131023e01d4149808905fa00c200fc545001604f400191d3003d006e031801a8017004c005802a8027037c360800301ba008c003c0410a5202c2001c0070006004c0888033012604c2001c0130006037406780e10c86035432081410856151425b80508027151401c801301ca037401484b7004a037c091841d082220bc082853b061a4532012c0dd005212dc01286c3028a00dc06a80e3019e22f43c585470732249408d4029804a00e400980e50d8a00a406f8037020a029c0908f65019d00a616c8028804b004c015810101be1644012802c8073004c07280dd0a8a020c015810101be1644159802d096e04248e24013852a151407880390566004c06e80cd00be050415f878d1ec61ecc172803d046a4cca01ec03905660afc3c58fcd1dca033a01cc6410036037a01bc6eb007900b6050802c806701240714029826602841da80a6803b00a42b28545003a049c00391d2805303e416d80e2803b007400fc02b01bd007600e80df01aa001c00585450d7a00e200ec01d0d7e037c0038653003600e42a2401d8162194c00e80df00360c0437b821d003e4b0c308802905aa38640548e6b1e3a1f3a014c65300a9007606f931d0b2200a2003c0f90226036408a8591000e007406f8029808a015c37b8139057205a403e401d822a190402a854505660b6407882bf0f1a)) (q (ReplayFast.packedGroup 4 0x32e2003c01d00d617cc009800f0016001c00a80170012006c0da400980d6002c2f981b50cd2018c0048641028e4be40468287010d006e88580830955005e00180130a8e32d200ac01d0016027c35e80150012331200ac005095e075401e8cfa80270074005802300d617cc04f8003032a2ebc05289ad00120182003c78f000d00463c78c96801f1e3c007802b0a8e000c65a400f80d617cc005801d002e00fc07b8a1d002222444ff800914b900160058053000a003c035878f00ba016c2f98049007e03dc02b808b00620ccc0bb8051014601ea007c001009d0016000800500d60124027400580ba0004007804f000a121a007c78f003e016a000c0010026014c3c7800f002a004c02d802d12aa007a00ac021002a038403585f3005a004c005802500ad005600080530027003c00a80030026000452c8001001603840078bc30f1e020c03585f30082078c00d910b198a1af42c480f30159006e02e801a80471e3c649401380160384011806b0be600b4012802d0f1e000c0a180130a8e2ef2012c78f0286004c35681e3117a15343c8830d102a018c32e85cf0ba61a1403f852e8047017403585f30286002c070800f00022f0c35681e3117a15343c8830d061e2054031865d023a33141f78bf2803f151c019400f8f1e0384000800b00d6) (q (ReplayFast.packedGroup 1 0x2c001806b032a17cc04f8cb900222f1400684810a0231d451b80830282296c23a91bd17ea0a4c01d4009805a001e001800700d6013400080110a8e) (ReplayFast.packedGroup 0 0x38019000200246618009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31512 : (runProg 6 (evenMask 217) (s31512,get4 s31512 0) p31512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h10 h18 h28 h30 h44 h56 h64 h72 h74 h84 h90 h91 h107 h108 h110 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R Z4939 u90 90),Z989,Z989⟩,⟨Z1857,(R (R Z5595 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2681,(R (R Z7079 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4072,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5096 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z5764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z7517 u18 18),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4363 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2262 44),(R Z6394 u18 18),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3325⟩,⟨⟨(R u71 Z745 71),(R (R Z4699 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z5429 u91 91),Z1734,Z1734⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6884 u10 10) u74 74),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1062,(R (R Z4976 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1899,(R (R Z5644 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2740,(R (R Z7102 u10 10) u74 74),Z2740,Z2740⟩⟩,⟨⟨(R Z297 u72 72),(R Z4150 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1206 u56 56),(R Z5138 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2056 u56 56),(R (R Z5820 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1581,(R (R Z5320 u90 90) u91 91),Z1581,Z1581⟩,⟨(R (R Z2345 u110 110) u125 125),Z6730,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3378⟩,⟨⟨Z794,(R (R Z4781 u56 56) u120 120),Z794,Z794⟩,⟨Z1760,(R Z5465 u91 91),Z1760,Z1760⟩,⟨Z2556,(R Z6918 u18 18),Z2556,Z2556⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5014,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z1931,(R (R Z5684 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2772,Z7295,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5173 u84 84),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7747 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z651,Z4562,Z651,Z651⟩,⟨Z1638,(R Z5356 u90 90),Z1638,Z1638⟩,⟨(R Z2425 u63 63),(R Z6794 u18 18),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3445⟩,⟨⟨(R u65 Z847 65),Z4843,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1802 107),(R Z5494 u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2613,(R (R (R Z7039 u10 10) u18 18) u74 74),Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,⟨Z1126,(R (R Z5057 u84 84) u90 90),Z1126,Z1126⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R Z2848 u56 56),(R Z7360 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4327 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),(R Z5220 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2230 107),Z6055,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7825,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z705,(R (R Z4640 u56 56) u120 120),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6831,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3503⟩,⟨⟨Z924,(R (R Z4891 u56 56) u120 120),Z924,Z924⟩,⟨Z1830,(R (R Z5548 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2651,(R (R (R Z7058 u10 10) u28 28) u74 74),Z2651,Z2651⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z4945 u90 90),Z1023,Z1023⟩,⟨(R Z1866 u108 108),Z5609,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2695,(R (R (R (R Z7085 u10 10) u18 18) u28 28) u74 74),Z2695,Z2695⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5100 u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7539 u18 18),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,(R (R Z4411 u56 56) u120 120),Z551,Z551⟩,⟨(R u126 Z1546 126),Z5294,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R Z6563 u28 28),Z2310,Z2310⟩,Z3337⟩,⟨⟨(R u71 Z751 71),(R (R Z4712 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5443 u91 91),Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R (R Z6888 u10 10) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z4985,Z1072,Z1072⟩,⟨Z1905,Z5655,Z1905,Z1905⟩,⟨Z2749,(R (R Z7146 u10 10) u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2067,(R (R Z5829 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7665,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,(R (R Z4501 u56 56) u120 120),Z621,Z621⟩,⟨(R u127 Z1589 127),(R Z5329 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2354 62),(R (R (R Z6734 u10 10) u18 18) u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3386⟩,⟨⟨Z803,(R (R (R Z4796 u56 56) u90 90) u120 120),Z803,Z803⟩,⟨Z1764,(R Z5469 u91 91),Z1764,Z1764⟩,⟨(R Z2584 u18 18),(R Z6954 u18 18),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3609⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3876,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1107,Z5029,Z1107,Z1107⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨(R u62 Z2789 62),(R Z7309 u18 18),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4276 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1359,(R Z5178 u84 84),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5863 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7761 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z676 u30 30),Z4570,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,(R Z5365 u90 90),Z1649,Z1649⟩,⟨Z2429,(R Z6799 u18 18),Z2429,Z2429⟩,Z3454⟩,⟨⟨(R u65 Z854 65),(R (R Z4856 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1818,Z1818⟩,⟨Z2626,(R (R (R Z7043 u10 10) u28 28) u74 74),Z2626,Z2626⟩,Z3647⟩⟩,⟨⟨⟨Z164,Z4022,Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5065 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),Z5733,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z2862 127),(R Z7445 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4332 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1475,Z5260,Z1475,Z1475⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z6103 u10 10) u74 74),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5401 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u44 Z2461 44),(R Z6846 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3510⟩,⟨⟨Z940,(R Z4910 u84 84),Z940,Z940⟩,⟨Z1834,(R (R Z5563 u56 56) u120 120),Z1834,Z1834⟩,⟨(R Z2660 u123 123),(R (R Z7062 u10 10) u74 74),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R Z4955 u91 91),Z1046,Z1046⟩,⟨(R Z1870 u108 108),Z5615,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z7089 u10 10) u18 18) u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z4108,Z269,Z269⟩,⟨Z1177,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2021 71),Z5775,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R Z7589 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4440,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨Z1555,(R (R Z5300 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2319,Z6682,Z2319,Z2319⟩,Z3352⟩,⟨⟨Z779,(R (R Z4724 u56 56) u120 120),Z779,Z779⟩,⟨Z1751,(R Z5449 u91 91),Z1751,Z1751⟩,⟨(R u121 Z2538 121),(R (R Z6892 u10 10) u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨Z1919,Z5665,Z1919,Z1919⟩,⟨Z2758,(R (R Z7166 u10 10) u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R Z4195 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5153 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5838,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u44 Z3079 44),Z7718,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z631,Z4515,Z631,Z631⟩,⟨Z1606,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨(R u62 Z2362 62),(R (R (R Z6738 u10 10) u28 28) u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩,⟨⟨(R Z809 u72 72),(R Z4806 u91 91),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1788,(R Z5482 u91 91),Z1788,Z1788⟩,⟨Z2590,Z6987,Z2590,Z2590⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z5036,Z1115,Z1115⟩,⟨Z1953,Z5700,Z1953,Z1953⟩,⟨(R u126 Z2806 126),(R Z7322 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1439,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1439,Z1439⟩,⟨(R u44 Z2147 44),(R (R Z5958 u10 10) u74 74),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3206 126),Z7798,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z681,(R (R Z4580 u56 56) u120 120),Z681,Z681⟩,⟨Z1656,(R Z5375 u90 90),Z1656,Z1656⟩,⟨(R u107 Z2434 107),(R Z6808 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3470⟩,⟨⟨Z909,Z4863,Z909,Z909⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨Z2637,(R (R Z7048 u10 10) u74 74),Z2637,Z2637⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4051 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2866 127),(R Z7494 u18 18),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z496,(R Z4343 u91 91),Z496,Z496⟩,⟨Z1487,Z5264,Z1487,Z1487⟩,⟨(R u44 Z2254 44),(R (R (R Z6130 u10 10) u28 28) u74 74),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4663 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1712,Z1712⟩,⟨(R Z2478 u64 64),Z6857,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3519⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z1838 44),Z5573,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2665 u123 123),(R (R Z7069 u10 10) u74 74),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R Z4960 u91 91),Z1054,Z1054⟩,⟨Z1885,(R (R Z5635 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2719,(R (R (R Z7097 u10 10) u28 28) u74 74),Z2719,Z2719⟩⟩,⟨⟨Z293,(R Z4136 u84 84),Z293,Z293⟩,⟨Z1194,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1194,Z1194⟩,⟨Z2041,(R (R Z5783 u56 56) u120 120),Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7595 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z589,(R (R Z4459 u56 56) u120 120),Z589,Z589⟩,⟨Z1574,(R (R Z5310 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2336,(R Z6717 u18 18),Z2336,Z2336⟩,Z3359⟩,⟨⟨Z787,(R (R Z4748 u56 56) u120 120),Z787,Z787⟩,⟨Z1756,(R Z5457 u91 91),Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R (R Z6896 u10 10) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,Z5007,Z1092,Z1092⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R Z2767 u125 125),(R Z7228 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4243 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5167 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7741 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z644,Z4540,Z644,Z644⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5346 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 Z2368 62),(R (R Z6743 u10 10) u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3430⟩,⟨⟨(R Z833 u18 18),Z4821,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u107 Z1793 107),(R Z5488 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2607,(R Z6999 u28 28),Z2607,Z2607⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3988 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5044 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1960,Z5710,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7338,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4316 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R Z5206 u90 90),Z1447,Z1447⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6030 u10 10) u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u127 Z3246 127),Z7810,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z4628,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5380 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6818,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3477⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4883,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 Z1826 44),Z5534,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2643,(R (R (R Z7054 u10 10) u18 18) u74 74),Z2643,Z2643⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4063 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),(R Z7509 u18 18),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1497 u125 125),Z5270,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2258 44),(R Z6358 u18 18),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3319⟩,⟨⟨(R u71 Z736 71),(R (R Z4683 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5424 u91 91),Z1726,Z1726⟩,⟨(R (R Z2501 u108 108) u110 110),Z6864,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3525⟩,⟨⟨(R Z969 u91 91),Z4927,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1850,(R (R Z5584 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2670,(R (R Z7073 u10 10) u74 74),Z2670,Z2670⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4941 u90 90),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨Z2682,(R (R (R Z7082 u10 10) u18 18) u74 74),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4079,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),(R Z7520 u18 18),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4364 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1536 126),Z5285,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 (R Z2267 u43 43) 44),(R Z6395 u18 18),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3326⟩,⟨⟨(R u71 Z746 71),(R (R Z4700 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5432 u91 91),Z1735,Z1735⟩,⟨Z2507,(R (R Z6885 u10 10) u74 74),Z2507,Z2507⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,Z4981,Z1064,Z1064⟩,⟨Z1900,(R (R Z5647 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2741,(R (R (R Z7108 u10 10) u28 28) u74 74),Z2741,Z2741⟩⟩,⟨⟨Z298,(R Z4152 u84 84),Z298,Z298⟩,⟨(R Z1207 u56 56),(R Z5140 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2057,Z5821,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z4492,Z609,Z609⟩,⟨Z1582,(R (R Z5321 u90 90) u91 91),Z1582,Z1582⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6731 u10 10) u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3382⟩,⟨⟨Z796,Z4782,Z796,Z796⟩,⟨Z1761,(R Z5466 u91 91),Z1761,Z1761⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5015,Z1103,Z1103⟩,⟨Z1934,Z5687,Z1934,Z1934⟩,⟨(R u62 Z2777 62),Z7298,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4263 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30),(R Z5174 u84 84),(R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30),(R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),(R Z7752 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z652,Z4563,Z652,Z652⟩,⟨Z1640,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1640,Z1640⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6795 u18 18),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3446⟩,⟨⟨(R u65 Z849 65),(R (R Z4846 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,(R (R Z7040 u10 10) u74 74),Z2619,Z2619⟩,Z3642⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,⟨Z1127,(R (R Z5058 u84 84) u91 91),Z1127,Z1127⟩,⟨(R Z1971 u110 110),Z5725,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7375,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4328 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R (R Z5244 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2233 107),Z6079,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z707 7),Z4644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5397 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6834,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3505⟩,⟨⟨Z926,(R (R Z4895 u56 56) u120 120),Z926,Z926⟩,⟨Z1831,Z5549,Z1831,Z1831⟩,⟨Z2652,(R (R Z7059 u10 10) u74 74),Z2652,Z2652⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1030,(R Z4947 u90 90),Z1030,Z1030⟩,⟨Z1867,Z5610,Z1867,Z1867⟩,⟨Z2700,(R (R (R Z7086 u10 10) u18 18) u74 74),Z2700,Z2700⟩⟩,⟨⟨Z261,Z4092,Z261,Z261⟩,⟨(R u71 Z1172 71),(R Z5104 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5770,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),(R Z7559 u18 18),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4412 u56 56) u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1547 u90 90),(R (R Z5295 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2313,Z6622,Z2313,Z2313⟩,Z3339⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨Z1746,(R Z5444 u91 91),Z1746,Z1746⟩,⟨(R u57 Z2521 57),(R (R Z6889 u10 10) u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R (R Z4988 u56 56) u120 120),Z1073,Z1073⟩,⟨Z1909,Z5656,Z1909,Z1909⟩,⟨Z2751,(R (R Z7147 u10 10) u74 74),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5150 u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2078 u72 72),(R (R Z5832 u56 56) u120 120),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3022 57),(R Z7692 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,(R (R Z4502 u56 56) u120 120),Z625,Z625⟩,⟨(R u127 Z1594 127),(R Z5330 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 Z2356 62),(R (R Z6735 u10 10) u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3388⟩,⟨⟨(R Z805 u72 72),(R Z4802 u91 91),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1765,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1765,Z1765⟩,⟨(R Z2585 u18 18),(R Z6961 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5030,Z1108,Z1108⟩,⟨Z1948,(R (R Z5695 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u62 Z2790 62),(R Z7311 u18 18),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4283 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5179 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z7766 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z4576,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨Z1650,(R Z5366 u90 90),Z1650,Z1650⟩,⟨(R u127 Z2430 127),(R Z6801 u18 18),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3456⟩,⟨⟨(R u65 Z856 65),Z4860,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5504 u91 91),Z1819,Z1819⟩,⟨Z2630,(R (R Z7044 u10 10) u74 74),Z2630,Z2630⟩,Z3649⟩⟩,⟨⟨⟨Z165,Z4030,Z165,Z165⟩,⟨(R u7 Z1135 7),(R Z5066 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),Z5734,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2863,(R Z7451 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4339 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z5261,Z1476,Z1476⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R Z6114 u10 10) u18 18) u74 74),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z716 7),Z4659,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z6847 u28 28),Z2463,Z2463⟩,Z3512⟩,⟨⟨Z942,(R Z4911 u84 84),Z942,Z942⟩,⟨(R u44 Z1835 44),Z5566,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2661 u123 123),(R (R Z7063 u10 10) u74 74),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z4956 u91 91),Z1049,Z1049⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z7090 u10 10) u18 18) u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4111 u56 56) u120 120),Z270,Z270⟩,⟨Z1182,(R Z5121 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7590 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z577,Z4444,Z577,Z577⟩,⟨Z1556,(R (R Z5304 u56 56) u120 120),Z1556,Z1556⟩,⟨Z2320,Z6702,Z2320,Z2320⟩,Z3353⟩,⟨⟨Z782,(R Z4736 u91 91),Z782,Z782⟩,⟨Z1752,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R (R Z6893 u10 10) u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z5004,Z1079,Z1079⟩,⟨Z1920,Z5666,Z1920,Z1920⟩,⟨Z2761,(R Z7174 u18 18),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5839,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7726,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z632,Z4516,Z632,Z632⟩,⟨Z1614,(R Z5340 u90 90),Z1614,Z1614⟩,⟨(R u62 Z2364 62),(R (R Z6739 u10 10) u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3425⟩,⟨⟨(R Z810 u72 72),(R Z4807 u91 91),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R Z1789 u43 43),(R Z5483 u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2596,(R Z6993 u28 28),Z2596,Z2596⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R (R Z5039 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1954,(R (R Z5702 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u126 Z2807 126),Z7327,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5197 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2161 u10 10),(R Z5974 u18 18),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u126 Z3208 126),Z7801,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z686,Z4582,Z686,Z686⟩,⟨Z1658,(R Z5376 u90 90),Z1658,Z1658⟩,⟨(R u127 Z2435 127),Z6810,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3471⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4865 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1823 44),Z5525,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2638,(R (R Z7051 u10 10) u74 74),Z2638,Z2638⟩,Z3668⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4052 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2868 127),(R Z7499 u18 18),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z499,(R Z4344 u91 91),Z499,Z499⟩,⟨Z1490,(R (R Z5265 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u44 Z2255 44),(R (R Z6162 u10 10) u74 74),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z723 7),(R (R Z4664 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1717,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1717,Z1717⟩,⟨Z2489,Z6858,Z2489,Z2489⟩,Z3521⟩,⟨⟨(R Z966 u84 84),(R Z4919 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,(R (R Z5574 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2666,(R (R Z7070 u10 10) u74 74),Z2666,Z2666⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R Z4961 u91 91),Z1056,Z1056⟩,⟨Z1894,Z5636,Z1894,Z1894⟩,⟨Z2726,(R (R Z7099 u10 10) u74 74),Z2726,Z2726⟩⟩,⟨⟨(R Z294 u72 72),(R Z4140 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1196,(R Z5125 u84 84),Z1196,Z1196⟩,⟨Z2052,(R (R Z5786 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4460 u56 56) u120 120),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R Z1577 u63 63),(R (R Z5314 u90 90) u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2339,Z6719,Z2339,Z2339⟩,Z3372⟩,⟨⟨Z788,(R (R (R Z4765 u56 56) u84 84) u120 120),Z788,Z788⟩,⟨Z1757,(R Z5458 u91 91),Z1757,Z1757⟩,⟨(R u121 Z2548 121),(R (R Z6898 u10 10) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5008,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z1925,Z5681,Z1925,Z1925⟩,⟨(R Z2769 u125 125),Z7230,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4244 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5168 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z5845,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3123 u108 108),(R Z7742 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z646,(R (R Z4543 u56 56) u120 120),Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z6747 u10 10) u74 74),Z2401,Z2401⟩,Z3437⟩,⟨⟨(R u65 Z840 65),(R (R Z4823 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R Z5489 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2608,(R Z7000 u28 28),Z2608,Z2608⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R Z3990 u91 91),Z141,Z141⟩,⟨Z1123,(R (R Z5048 u56 56) u120 120),Z1123,Z1123⟩,⟨Z1962,Z5711,Z1962,Z1962⟩,⟨(R Z2821 u120 120),Z7340,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4320 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1459,(R Z5212 u91 91),Z1459,Z1459⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R Z6031 u10 10) u74 74),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u127 Z3247 127),Z7811,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4636,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1668 1),(R Z5390 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2440 107),Z6821,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3498⟩,⟨⟨(R Z915 u90 90),(R (R Z4886 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z1827 44),(R (R Z5539 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2645,(R (R Z7055 u10 10) u74 74),Z2645,Z2645⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5091 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R (R Z7512 u18 18) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1498 u125 125),Z5271,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2259 44),(R Z6359 u18 18),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3321⟩,⟨⟨(R u71 Z739 71),(R (R Z4684 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5425 u91 91),Z1729,Z1729⟩,⟨(R (R Z2502 u108 108) u110 110),Z6867,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3527⟩,⟨⟨Z976,Z4929,Z976,Z976⟩,⟨Z1851,Z5588,Z1851,Z1851⟩,⟨Z2674,(R (R Z7074 u10 10) u74 74),Z2674,Z2674⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z4942 u90 90),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1863,Z5602,Z1863,Z1863⟩,⟨Z2686,(R (R (R Z7083 u10 10) u18 18) u74 74),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4083,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5098 u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z5766,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R (R Z7522 u18 18) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4371,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1541 126),(R (R Z5289 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,Z3328⟩,⟨⟨(R u71 Z748 71),(R (R Z4710 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R (R Z6886 u10 10) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,Z4983,Z1067,Z1067⟩,⟨Z1902,(R (R Z5650 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2744,(R (R Z7122 u10 10) u74 74),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5141 u84 84),Z1210,Z1210⟩,⟨Z2058,Z5824,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7650 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,Z4494,Z615,Z615⟩,⟨(R u127 Z1583 127),(R (R Z5322 u90 90) u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2347 u125 125),(R (R Z6732 u10 10) u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3384⟩,⟨⟨Z797,(R Z4789 u90 90),Z797,Z797⟩,⟨Z1762,(R Z5467 u91 91),Z1762,Z1762⟩,⟨Z2581,(R Z6922 u28 28),Z2581,Z2581⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5016,Z1105,Z1105⟩,⟨Z1937,(R (R Z5690 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u62 Z2780 62),(R Z7307 u18 18),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4271 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1352,Z1352⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5857 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3191 62),(R Z7753 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z654,Z4564,Z654,Z654⟩,⟨Z1643,(R Z5361 u90 90),Z1643,Z1643⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6796 u18 18) u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3447⟩,⟨⟨(R u65 Z851 65),Z4847,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,(R (R Z7041 u10 10) u74 74),Z2620,Z2620⟩,Z3644⟩⟩,⟨⟨⟨Z162,Z4012,Z162,Z162⟩,⟨Z1128,(R Z5059 u84 84),Z1128,Z1128⟩,⟨(R Z1972 u110 110),Z5726,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7391,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4330 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R (R Z5255 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z6101 u10 10) u74 74),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z710 7),Z4651,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5398 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6838,Z2454,Z2454⟩,Z3506⟩,⟨⟨Z935,(R (R Z4901 u56 56) u120 120),Z935,Z935⟩,⟨(R u44 Z1832 44),Z5560,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2655,(R (R Z7060 u10 10) u74 74),Z2655,Z2655⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1032,Z1032⟩,⟨(R Z1868 u108 108),Z5613,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2706,(R (R (R Z7087 u10 10) u18 18) u74 74),Z2706,Z2706⟩⟩,⟨⟨Z267,Z4096,Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5109 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4431,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2316,Z6646,Z2316,Z2316⟩,Z3341⟩,⟨⟨Z761,(R (R Z4722 u56 56) u120 120),Z761,Z761⟩,⟨Z1749,(R Z5446 u91 91),Z1749,Z1749⟩,⟨(R u57 Z2522 57),(R (R Z6890 u10 10) u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,Z4995,Z1074,Z1074⟩,⟨Z1911,(R (R Z5660 u56 56) u120 120),Z1911,Z1911⟩,⟨Z2755,(R (R Z7158 u10 10) u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5151 u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5833,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3033 57),(R Z7695 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,(R (R Z4503 u56 56) u120 120),Z628,Z628⟩,⟨(R u127 Z1595 127),(R Z5333 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 Z2358 62),(R (R Z6736 u10 10) u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3390⟩,⟨⟨(R Z806 u72 72),(R Z4803 u91 91),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1771,(R Z5471 u91 91),Z1771,Z1771⟩,⟨(R Z2586 u18 18),(R Z6972 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R (R Z5033 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,⟨(R u62 Z2792 62),(R Z7314 u18 18),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4288 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R (R Z5869 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R Z7768 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),(R (R Z4578 u56 56) u120 120),(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨Z1654,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨(R u107 Z2432 107),(R Z6804 u18 18),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3458⟩,⟨⟨Z859,Z4861,Z859,Z859⟩,⟨(R u44 Z1820 44),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2632,(R (R Z7045 u10 10) u74 74),Z2632,Z2632⟩,Z3651⟩⟩,⟨⟨⟨Z166,Z4036,Z166,Z166⟩,⟨(R u7 Z1137 7),(R Z5067 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R (R Z5735 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2864,(R Z7490 u18 18),Z2864,Z2864⟩⟩,⟨⟨(R Z436 u74 74),(R Z4340 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1484,Z5262,Z1484,Z1484⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z6118 u10 10) u74 74),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z719 7),Z4660,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5406 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u44 Z2465 44),Z6848,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3515⟩,⟨⟨Z943,(R Z4914 u84 84),Z943,Z943⟩,⟨(R u44 Z1836 44),(R (R Z5569 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2663 u123 123),(R (R Z7067 u10 10) u74 74),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z4958 u91 91),Z1051,Z1051⟩,⟨Z1873,Z5626,Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z7094 u10 10) u18 18) u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4112 u56 56) u120 120),Z290,Z290⟩,⟨Z1183,(R Z5122 u84 84),Z1183,Z1183⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7591 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z578,Z4452,Z578,Z578⟩,⟨Z1564,(R (R Z5307 u56 56) u120 120),Z1564,Z1564⟩,⟨Z2332,Z6710,Z2332,Z2332⟩,Z3355⟩,⟨⟨Z783,Z4745,Z783,Z783⟩,⟨Z1754,(R Z5452 u91 91),Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R (R Z6894 u10 10) u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1080,Z5005,Z1080,Z1080⟩,⟨Z1921,Z5667,Z1921,Z1921⟩,⟨Z2764,(R Z7178 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),Z4227,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R Z5155 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R (R Z5840 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3115,(R Z7736 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z635,Z4527,Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2365 62),(R (R Z6740 u10 10) u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3427⟩,⟨⟨Z811,(R (R (R Z4810 u56 56) u91 91) u120 120),Z811,Z811⟩,⟨(R Z1790 u43 43),(R (R (R Z5485 u56 56) u91 91) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2599,(R Z6994 u28 28),Z2599,Z2599⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3976,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5040,Z1118,Z1118⟩,⟨Z1956,(R (R Z5705 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u126 Z2815 126),(R Z7333 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5201 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6022,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7803,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z692,Z4623,Z692,Z692⟩,⟨Z1659,(R Z5377 u90 90),Z1659,Z1659⟩,⟨(R u127 Z2437 127),Z6811,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3472⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4866,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,(R (R Z5529 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2640,(R (R Z7052 u10 10) u74 74),Z2640,Z2640⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z4059 u90 90),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2869 127),(R Z7506 u18 18),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z505,(R Z4348 u91 91),Z505,Z505⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2256 44),Z6245,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3317⟩,⟨⟨(R u7 Z725 7),Z4680,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5420 u91 91),Z1723,Z1723⟩,⟨Z2490,Z6861,Z2490,Z2490⟩,Z3522⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z4922 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1847,(R (R Z5578 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2668,(R (R Z7071 u10 10) u74 74),Z2668,Z2668⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1058,Z1058⟩,⟨Z1895,Z5638,Z1895,Z1895⟩,⟨Z2729,(R (R Z7100 u10 10) u74 74),Z2729,Z2729⟩⟩,⟨⟨(R Z295 u72 72),(R Z4142 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1203,(R Z5134 u84 84),Z1203,Z1203⟩,⟨(R Z2053 u56 56),Z5817,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7607,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4464,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R Z1578 u63 63),(R (R Z5316 u90 90) u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6725,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3373⟩,⟨⟨Z790,Z4774,Z790,Z790⟩,⟨Z1758,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2550 121),(R (R Z6899 u10 10) u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z5009 u56 56) u120 120),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z1927,Z5682,Z1927,Z1927⟩,⟨(R Z2770 u125 125),Z7233,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5847 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z647,(R (R Z4544 u56 56) u120 120),Z647,Z647⟩,⟨Z1635,(R Z5352 u90 90),Z1635,Z1635⟩,⟨Z2405,Z6756,Z2405,Z2405⟩,Z3441⟩,⟨⟨(R u65 Z843 65),Z4839,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1797,Z1797⟩,⟨Z2611,(R (R Z7037 u10 10) u74 74),Z2611,Z2611⟩,Z3620⟩⟩,⟨⟨⟨Z153,(R Z3992 u91 91),Z153,Z153⟩,⟨Z1124,(R (R Z5051 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1963,Z5713,Z1963,Z1963⟩,⟨Z2825,Z7348,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4322 u91 91),Z387,Z387⟩,⟨Z1461,(R Z5215 u91 91),Z1461,Z1461⟩,⟨(R u107 Z2226 107),(R Z6047 u18 18),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 Z3257 127),Z7815,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z4638 u56 56) u120 120),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5391 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),Z6824,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3500⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4887,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,Z5543,Z1828,Z1828⟩,⟨Z2646,(R (R Z7056 u10 10) u74 74),Z2646,Z2646⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4068,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5092 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7514 u18 18),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1499 u125 125),Z5273,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2260 44),(R (R Z6363 u18 18) u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3322⟩,⟨⟨(R u71 Z740 71),Z4696,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1730,(R Z5427 u91 91),Z1730,Z1730⟩,⟨(R (R Z2503 u108 108) u110 110),Z6876,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3531⟩,⟨⟨Z977,Z4930,Z977,Z977⟩,⟨Z1854,Z5591,Z1854,Z1854⟩,⟨Z2675,(R (R Z7075 u10 10) u74 74),Z2675,Z2675⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z4944 u90 90),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R Z1865 u108 108),(R (R Z5605 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2694,(R (R (R Z7084 u10 10) u18 18) u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4084,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),Z5768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R (R Z7529 u18 18) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,Z4408,Z546,Z546⟩,⟨(R u126 Z1542 126),Z5292,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2304,(R Z6562 u28 28),Z2304,Z2304⟩,Z3333⟩,⟨⟨(R u71 Z749 71),(R (R Z4711 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z5441 u91 91),Z1743,Z1743⟩,⟨(R u57 Z2512 57),(R (R (R Z6887 u10 10) u18 18) u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z4984,Z1070,Z1070⟩,⟨Z1903,Z5653,Z1903,Z1903⟩,⟨Z2748,(R (R Z7123 u10 10) u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5142 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2061,(R (R Z5825 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7662,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4500,Z620,Z620⟩,⟨(R u127 Z1588 127),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2351 62),(R (R Z6733 u10 10) u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3385⟩,⟨⟨Z800,(R Z4792 u90 90),Z800,Z800⟩,⟨Z1763,(R Z5468 u91 91),Z1763,Z1763⟩,⟨(R Z2582 u18 18),Z6926,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R (R Z5018 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1943,Z5691,Z1943,Z1943⟩,⟨(R u62 Z2781 62),(R Z7308 u18 18),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4275 u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1358,(R Z5176 u84 84),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7757 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4568,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨Z1644,(R Z5363 u90 90),Z1644,Z1644⟩,⟨(R u107 Z2428 107),(R Z6798 u18 18),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3451⟩,⟨⟨(R u65 Z853 65),Z4854,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5501 u91 91),Z1814,Z1814⟩,⟨Z2623,(R (R Z7042 u10 10) u74 74),Z2623,Z2623⟩,Z3645⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,⟨Z1129,(R Z5063 u84 84),Z1129,Z1129⟩,⟨(R Z1974 u110 110),(R (R Z5729 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2851 u63 63),(R Z7398 u18 18),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4331 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1474,Z5258,Z1474,Z1474⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z6102 u10 10) u74 74),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z713 7),Z4652,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u44 Z2459 44),(R Z6841 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3509⟩,⟨⟨Z938,(R (R Z4905 u84 84) u90 90),Z938,Z938⟩,⟨(R u44 Z1833 44),Z5562,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2658,(R (R Z7061 u10 10) u74 74),Z2658,Z2658⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R Z4954 u91 91),Z1044,Z1044⟩,⟨(R Z1869 u108 108),(R (R Z5614 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2713 u120 120),(R (R (R Z7088 u10 10) u18 18) u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z268,Z4104,Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5111 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4432,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1554,Z5299,Z1554,Z1554⟩,⟨Z2318,Z6666,Z2318,Z2318⟩,Z3351⟩,⟨⟨Z774,(R (R Z4723 u56 56) u120 120),Z774,Z774⟩,⟨Z1750,(R Z5447 u91 91),Z1750,Z1750⟩,⟨(R u121 Z2535 121),(R (R (R Z6891 u10 10) u28 28) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z4999 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1914,Z5664,Z1914,Z1914⟩,⟨Z2757,(R (R Z7164 u10 10) u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R Z4191 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5152 u84 84),Z1235,Z1235⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5835 u56 56) u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3071,Z7707,Z3071,Z3071⟩⟩,⟨⟨Z629,(R (R Z4504 u56 56) u120 120),Z629,Z629⟩,⟨(R Z1600 u91 91),(R Z5336 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2360 62),(R (R Z6737 u10 10) u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3422⟩,⟨⟨(R Z808 u72 72),(R Z4805 u91 91),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R Z1787 u43 43),(R Z5481 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2587,Z6976,Z2587,Z2587⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨Z1951,(R (R Z5699 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u126 Z2803 126),Z7321,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z5947,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z7774,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z680,(R (R Z4579 u56 56) u120 120),Z680,Z680⟩,⟨Z1655,(R Z5374 u90 90),Z1655,Z1655⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6805 u18 18),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3469⟩,⟨⟨Z897,Z4862,Z897,Z897⟩,⟨Z1821,(R (R Z5518 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2635,(R (R Z7047 u10 10) u74 74),Z2635,Z2635⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4038 u56 56) u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5069 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2865 127),(R (R Z7491 u18 18) u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z493,(R Z4342 u91 91),Z493,Z493⟩,⟨Z1485,Z5263,Z1485,Z1485⟩,⟨(R u44 Z2253 44),(R (R Z6126 u10 10) u74 74),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4662 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2472 44),Z6856,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3517⟩,⟨⟨Z956,(R Z4915 u84 84),Z956,Z956⟩,⟨Z1837,Z5570,Z1837,Z1837⟩,⟨(R Z2664 u123 123),(R (R (R Z7068 u10 10) u18 18) u74 74),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R Z4959 u91 91),Z1053,Z1053⟩,⟨Z1879,(R (R Z5629 u56 56) u120 120),Z1879,Z1879⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7095 u10 10) u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,⟨Z1193,(R Z5123 u84 84),Z1193,Z1193⟩,⟨Z2030,(R (R Z5780 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z7592 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,(R (R Z4458 u56 56) u120 120),Z580,Z580⟩,⟨Z1565,Z5308,Z1565,Z1565⟩,⟨Z2334,(R (R Z6713 u10 10) u74 74),Z2334,Z2334⟩,Z3357⟩,⟨⟨Z785,Z4746,Z785,Z785⟩,⟨Z1755,(R Z5454 u91 91),Z1755,Z1755⟩,⟨(R u121 Z2544 121),(R (R Z6895 u10 10) u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,Z5006,Z1086,Z1086⟩,⟨Z1923,(R (R Z5669 u56 56) u120 120),Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z7222,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4242 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z5165 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7739 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z641,Z4532,Z641,Z641⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2367 62),(R (R Z6742 u10 10) u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3428⟩,⟨⟨(R u1 Z823 1),Z4815,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5486 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2602,(R Z6995 u28 28),Z2602,Z2602⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨Z1957,Z5709,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z7337,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z6029 u10 10) u74 74),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u127 Z3245 127),Z7806,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4624,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u1 Z1663 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),Z6813,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3475⟩,⟨⟨(R Z913 u84 84),Z4878,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z5530,Z1825,Z1825⟩,⟨Z2642,(R (R Z7053 u10 10) u74 74),Z2642,Z2642⟩,Z3677⟩⟩,⟨⟨⟨Z194,(R Z4060 u90 90),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u120 120),(R Z7507 u18 18),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z514,(R Z4356 u91 91),Z514,Z514⟩,⟨(R Z1496 u125 125),Z5269,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2257 44),Z6286,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3318⟩,⟨⟨(R u71 Z733 71),(R (R Z4682 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5421 u91 91),Z1724,Z1724⟩,⟨Z2500,Z6862,Z2500,Z2500⟩,Z3524⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z4926,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1848,(R (R Z5581 u56 56) u120 120),Z1848,Z1848⟩,⟨Z2669,(R (R (R Z7072 u10 10) u28 28) u74 74),Z2669,Z2669⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1060,(R Z4964 u91 91),Z1060,Z1060⟩,⟨Z1897,(R (R Z5640 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2735,(R (R Z7101 u10 10) u74 74),Z2735,Z2735⟩⟩,⟨⟨(R Z296 u72 72),(R Z4144 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1205 u56 56),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z5819,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7613,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4474,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R Z1579 u63 63),(R (R Z5317 u90 90) u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6726,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3375⟩,⟨⟨Z791,Z4777,Z791,Z791⟩,⟨Z1759,(R Z5462 u91 91),Z1759,Z1759⟩,⟨(R u121 Z2551 121),(R (R Z6900 u10 10) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u18 18) u30 30),Z5013,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z1928,Z5683,Z1928,Z1928⟩,⟨(R Z2771 u125 125),(R Z7252 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4256 u90 90) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5172 u84 84),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z5848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z649,Z4560,Z649,Z649⟩,⟨Z1637,(R Z5353 u90 90),Z1637,Z1637⟩,⟨(R Z2423 u43 43),(R Z6793 u18 18),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3443⟩,⟨⟨(R u65 Z845 65),Z4842,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R Z5492 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2612,(R (R Z7038 u10 10) u74 74),Z2612,Z2612⟩,Z3633⟩⟩,⟨⟨⟨Z155,Z3996,Z155,Z155⟩,⟨Z1125,(R (R Z5054 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1966,(R (R Z5714 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7353 u28 28),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4324 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1464,Z1464⟩,⟨(R u107 Z2228 107),Z6051,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7817,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R (R Z4639 u56 56) u120 120),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5393 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),(R Z6829 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3501⟩,⟨⟨Z917,Z4889,Z917,Z917⟩,⟨(R u44 Z1829 44),Z5544,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2649,(R (R Z7057 u10 10) u74 74),Z2649,Z2649⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5095 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z5762,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z7515 u18 18),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4361 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1530 126),(R (R Z5274 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2261 44),(R Z6379 u18 18),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3323⟩,⟨⟨(R u71 Z742 71),(R (R Z4698 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1732,Z1732⟩,⟨(R Z2504 u110 110),Z6877,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3533⟩,⟨⟨Z980,(R (R Z4934 u56 56) u120 120),Z980,Z980⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨Z2680,(R (R Z7077 u10 10) u74 74),Z2680,Z2680⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31512 ok31512)
