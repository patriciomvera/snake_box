import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26339 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138716) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 125358553464916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362699776136) (lf 666607517547266056) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040935630) (lf 792724798580326438) (lf 16040935630) (lf 16040935630))) (node (node (lf 106507) (lf 918817891967795224) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1026926274868150324) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 936823494653034504) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058959936815292) (lf 936853181466984510) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1812111379) (lf 1116987273641295900) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115755) (lf 7379562422871689527354) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321375) (lf 81368558256148) (lf 15101321375) (lf 15101321375)) (lf 3162407)) (node (node (lf 102264984453258) (lf 126450683035676) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161584323) (lf 1026937269984641108) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996386) (lf 738675005982015514) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3227993))) (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 15301853284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576127045770) (lf 7674539163777948139528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056437) (lf 999890383050162214) (lf 2056437) (lf 2056437))) (node (node (lf 112711552835717) (lf 83568923934744) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352044) (lf 116556688949300) (lf 12886352044) (lf 12886352044)) (node (lf 1744981) (lf 6493920523659648335884) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 127550328864838) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840614172431630340) (lf 900819985864507420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107373) (lf 1116994970625966138) (lf 12685107373) (lf 12685107373)) (node (lf 123709957996704) (lf 7674638249566820237332) (lf 123709957996704) (lf 123709957996704)) (lf 3260721)) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835916005) (lf 909811793030365210) (lf 136904835916005) (lf 136904835916005)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 837764094731173932) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 6272640657369000624136) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 1044936280431722544) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 954846689926742040) (lf 1302673) (lf 1302673)) (node (lf 169328347856932) (lf 7822284278442500816950) (lf 169328347856932) (lf 169328347856932)) (node (lf 16510599378) (lf 693631314334793740) (lf 16510599378) (lf 16510599378)) (lf 3326221)) (node (node (lf 13745439023113) (lf 900825483422728220) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251522628260181950494) (lf 1008911878103760960) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442819) (lf 84668301131798) (lf 15772442819) (lf 15772442819)) (lf 3277119)) (node (node (lf 53330676293661) (lf 15704342580) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 134702523793446) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 855771896036704288) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 319495) (lf 954865384644313146) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 94566456442924) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 8560081958509419560968) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 1044939579503476798) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 15033171996) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 954863182601158710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 828750302635262088) (lf 109959619084316) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691389089) (lf 8634085142770878251080) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 114361557975062) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)) (node (node (lf 3422904355) (lf 12885639232) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 7231754255613330292744) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 7231916400593078714404) (lf 8523735147) (lf 8523735147)) (lf 136348502523915)))) (node (node (node (node (lf 155659) (lf 100064886702108) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 14228111444) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 720650709317632008) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449944113) (lf 101166210400294) (lf 7449944113) (lf 7449944113))) (node (node (lf 1155211) (lf 1116976278524887064) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 954873077803057204) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 909801897425715208) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563509310) (lf 1044939574134636606) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 105557411659804) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 8412580091001303466042) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 693635712381304852) (lf 6510338081) (lf 6510338081)) (lf 3309863)) (node (node (lf 2214830107) (lf 1026943867054456860) (lf 2214830107) (lf 2214830107)) (node (lf 1017928978064244931) (lf 116556688998484) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996326) (lf 747682206444732442) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342687))) (node (node (node (lf 1335443) (lf 13690830855) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 837764092583641132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 828750301493461000) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 1044926379995103270) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 6863008534118911098904) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 136347495645236) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 666609715362562060) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 999913472794493008) (lf 3482023) (lf 3482023))) (node (node (lf 116558434312338) (lf 1026920777309929500) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244535) (lf 7822338327135587500096) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 101165002440724) (lf 6913040483) (lf 6913040483)) (lf 3424565)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 134699301928968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 6493992592248802672672) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 1106046) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 8486367059599694495788) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 747672309632122888) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 882802289893998640) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 954846692342661144) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 738667310608580620) (lf 66526426865689) (lf 66526426865689)) (lf 3260687)) (node (node (lf 48929945346057) (lf 1026926274868150300) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327646) (lf 1116998269160849472) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731139018789) (lf 792723697592205334) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 87046201075363972919787536) (lf 116560447045686) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106405347334) (lf 134703328460868) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9224444023324234498218) (lf 1044923081460072480) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359103))) (node (node (node (lf 1122313) (lf 112159514902604) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 100061598367796) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 101164197134344) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284664) (lf 114361557975110) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715085) (lf 16643981340) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 954863185017077814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 745501) (lf 882782497476739084) (lf 745501) (lf 745501)) (lf 3195163)) (node (node (lf 101165808427144) (lf 1026932871938015260) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115557105825) (lf 1026930674659786824) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 107756837699606) (lf 61029942616103) (lf 61029942616103)) (lf 3162443)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 666607513118081032) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 8560081973902582349860) (lf 7449927727) (lf 7449927727)) (lf 83571943833624)))) (node (node (node (node (lf 548883) (lf 116557292929052) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 16643981402) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 882780298318888968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317522337840) (lf 999900283486847014) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1035937872303685684) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8781587002582412951560) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 909834882774548548) (lf 17248821441) (lf 17248821441))) (node (node (lf 945853788618653843) (lf 6040223772) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911211163) (lf 900822188511789114) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288929) (lf 6493992585651732906004) (lf 6510288929) (lf 6510288929)) (lf 3244331)) (node (node (lf 18143888187405) (lf 125352782102556) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1053958869493825620) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 855785094605422618) (lf 66527500755045) (lf 66527500755045)) (lf 3539301))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 94564040212524) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448837) (lf 720650713075810312) (lf 5436448837) (lf 5436448837)) (node (lf 2056419) (lf 882798991359115306) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 8412535036313332006936) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 7084387493895012302902) (lf 3557187603) (lf 3557187603)) (node (lf 134154714497220) (lf 8191020978444014092300) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211529) (lf 1071984262045827160) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 864793387331960860) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956079) (lf 8634031095177303195712) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181492323) (lf 936830091722801172) (lf 7181492323) (lf 7181492323)) (lf 3359031)) (node (node (lf 10805829787) (lf 12482723892) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1103472078591655956) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355080077512) (lf 8560036935707285307424) (lf 136355080077512) (lf 136355080077512)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 125353386082356) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 6494019600652427411464) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 1044931877553094704) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 426012) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8265042165009354391606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900403601361141784) (lf 7453232280287582666764) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195157)) (node (node (lf 48930482233353) (lf 918844280247222300) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015844192414) (lf 8633995070778330677320) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603336999258325028) (lf 101166210138134) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567)) (node (node (lf 864779649745617040) (lf 12214845494) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 48933166964805) (lf 5460866824533992112136) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726117) (lf 1044923081460219936) (lf 15906726117) (lf 15906726117)) (lf 3473791))) (node (node (node (lf 9740205143286557491204) (lf 116557293273172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 954865381221548084) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065200842) (lf 855758701897170952) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056429) (lf 130854232637510) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 837764092583575580) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184537) (lf 100064014581814) (lf 136902151184537) (lf 136902151184537)) (node (lf 696397) (lf 76971720097804) (lf 696397) (lf 696397)) (lf 3391773)) (node (node (lf 32437539397651) (lf 116554273030172) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 8265096220299510841420) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 122052099489814) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)) (node (node (lf 12013887651) (lf 13690945612) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 6124985639985762959368) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833839) (lf 1044936279626416164) (lf 61030076833839) (lf 61030076833839)) (lf 1008889888475185176)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 128657893703776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 1044909887320145928) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 882796791127900198) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 128653061865496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477585) (lf 112158642372660) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 5903624713299868942348) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 1044946171204288582) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 136347495333916) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 1008908577555562554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025113761) (lf 765693306419363860) (lf 123710025113761) (lf 123710025113761)) (lf 3391789)) (node (node (lf 10477894764999764770828) (lf 11543150636) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 1035953265466703962) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032805) (lf 882790194058133530) (lf 8121032805) (lf 8121032805)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 1138778) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 819749696221659180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 738665110377365512) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 882806693846089776) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 837753102030815256) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 8264979114614571089974) (lf 12282388627) (lf 12282388627)) (node (lf 1818834) (lf 76971719704588) (lf 1818834) (lf 1818834)) (lf 3326217)) (node (node (lf 10256632915856673923078) (lf 102260621656092) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823216672799) (lf 1035933474257322048) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789603) (lf 936830092259754004) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 14966579355) (lf 14227767348) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1103512760522489876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098538) (lf 8560081971703559094304) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 900819985864507403) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511147) (lf 954857685043019820) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 7010555456314998652936) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 1044931877553242160) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 13422362652) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 900819989488533558) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107586635) (lf 792710504929165324) (lf 6107586635) (lf 6107586635)) (lf 3162391)) (node (node (lf 88520954912905) (lf 1026930672914726940) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028256) (lf 1026930672914874440) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307497435301) (lf 96762929217558) (lf 130307497435301) (lf 130307497435301)) (lf 3342661)) (node (node (lf 1335331) (lf 12482986042) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 6051162634893771505672) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 747687704002871332) (lf 15906676909) (lf 15906676909)) (lf 1105931))) (node (node (node (lf 684626317392527492) (lf 83566373601304) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 102263037575220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 7674728314962298044424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 127555697705048) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 954857684640038940) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475160) (lf 8634112154473037873206) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451359) (lf 999876089399148556) (lf 69825364451359) (lf 69825364451359)) (lf 3277089)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1117004865827717196) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 127550328864790) (lf 131407277777063) (lf 131407277777063)) (lf 3277139)) (node (node (lf 29140078338053) (lf 128656551526476) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994831) (lf 936838888352776228) (lf 131407411994831) (lf 131407411994831)) (lf 83571944439832))))) (node (node (node (node (node (lf 155653) (lf 94560953008139) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 126458065109076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249731208) (lf 8191020976244990836744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040902862) (lf 792724799788285990) (lf 16040902862) (lf 16040902862))) (node (node (lf 221195) (lf 954846689523630104) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1116998268757737524) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 74772696842248) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438225983) (lf 104459510792254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 94566456066076) (lf 5570207763) (lf 5570207763)) (node (lf 34638576050203) (lf 7822284280641524072506) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 81369766215700) (lf 123160269275294) (lf 123160269275294)) (lf 3211559)) (node (node (lf 837756402512576650) (lf 128649974726684) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235326147) (lf 1035944469373599828) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 738675007189975066) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277145))) (node (node (node (lf 1597575) (lf 12483354682) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 693629115311538184) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1044926379994955814) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 1026904284635496472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879678096) (lf 123151745499188) (lf 11879678096) (lf 11879678096)) (node (lf 5704933445) (lf 828743704692031500) (lf 5704933445) (lf 5704933445)) (node (lf 3326211) (lf 1044957166320730182) (lf 3326211) (lf 3326211))) (node (node (lf 117108257235091) (lf 918834384642424860) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 900825484630753344) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668512) (lf 792714904183635988) (lf 140752589668512) (lf 140752589668512)) (lf 3309873)) (node (node (lf 6375612447) (lf 11543461932) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 1053967665586847844) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 936833390794637338) (lf 128108608659657) (lf 128108608659657)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 15435874315) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 837764097147093036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 6494001586253917896712) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 855780690921766960) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 8412670144302153367576) (lf 1695889) (lf 1695889)) (node (lf 169328347856916) (lf 864791190053584950) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287332425) (lf 828750301761896460) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 48929945346069) (lf 918839882200645660) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405495) (lf 8634103152771341254720) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442787) (lf 101165807435798) (lf 15772442787) (lf 15772442787)) (lf 3309887)) (node (node (lf 53330676293649) (lf 16643981364) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027628456416746422278) (lf 138001058676774) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411765419) (lf 882793492593016864) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 581639) (lf 1053944576715079738) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 837769590141796404) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 8781442887394336833544) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 1071961177267748926) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 15301640220) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287311026) (lf 8412670160794827784246) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 794715) (lf 101164465717260) (lf 794715) (lf 794715)) (lf 3326231)) (node (node (lf 87971199090824) (lf 954875276826345500) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691323553) (lf 1008916276150272072) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041038983332) (lf 12348751894) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293511)) (node (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 630578719320277000) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960527) (lf 792723699068698660) (lf 7449960527) (lf 7449960527)) (lf 9060728843)))) (node (node (node (node (lf 286731) (lf 102258473926667) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 15033172058) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 738665108095549448) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 909828290939273254) (lf 7449747505) (lf 7449747505))) (node (node (lf 1269899) (lf 83571339657240) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 109957203165236) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 8560199052099731406856) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884026638398) (lf 936856480001867844) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 109955995041820) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 9150449853951027707962) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018385) (lf 828750302298767380) (lf 53332690018385) (lf 53332690018385)) (lf 3326247)) (node (node (lf 15944730714125) (lf 1117015860944044060) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 8412724220483030745172) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 765696604954247194) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391845))) (node (node (node (lf 1597587) (lf 13691314252) (lf 1597587) (lf 1597587)) (node (lf 126456052375686) (lf 864785690750517292) (lf 126456052375686) (lf 126456052375686)) (node (lf 5167996997) (lf 7231844327605877866504) (lf 5167996997) (lf 5167996997)) (node (lf 2023651) (lf 792726997603581994) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 7084369463003828371480) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 8456454196) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 7453151215494289850380) (lf 5704818709) (lf 5704818709)) (node (lf 3514795) (lf 1044949469739286608) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 1053942375476805660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 918839883140268096) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 855765298966937620) (lf 7181475939) (lf 7181475939)) (lf 3473717)) (node (node (lf 4228112407) (lf 128654404042796) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 1103463281961631756) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080093924) (lf 738678305724858400) (lf 136355080093924) (lf 136355080093924)) (lf 3539313))) (node (node (node (lf 11074084997) (lf 1026915279751708679) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 7674593206973476683784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 936845484885590064) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 83571340165144) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 864791192469504054) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426767385) (lf 6272640659568023879692) (lf 66526426767385) (lf 66526426767385)) (lf 3293455)) (node (node (lf 18143619751945) (lf 1035933474257109020) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935583414) (lf 7822338331533634011208) (lf 105565935583414) (lf 105565935583414)) (node (lf 1603338648727339076) (lf 90164651393046) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3440961)) (node (node (lf 123705863954585) (lf 12214550582) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 16442392646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 909815091565248544) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 116554273030151) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 100064014286900) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 936849886690279432) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521933496) (lf 12348751942) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879456909) (lf 1032220) (lf 11879456909) (lf 11879456909)) (node (lf 106115288719513) (lf 1026920777310224438) (lf 106115288719513) (lf 106115288719513)) (node (lf 794709) (lf 882782498684698636) (lf 794709) (lf 794709)) (lf 3244315)) (node (node (lf 828750302635262088) (lf 1053954470104891420) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288670369) (lf 9150620998433449492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 107758045659158) (lf 57731273252903) (lf 57731273252903)) (lf 3195211)) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 5682263782215928414216) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735119) (lf 855785095276511268) (lf 8523735119) (lf 8523735119)) (lf 819738704125280280)))) (node (node (node (node (lf 548899) (lf 116553869918219) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 1032282) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 74771488489480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317119488048) (lf 1044936279760633894) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 109959619084340) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1044909887320686600) (lf 6107586627) (lf 6107586627)) (node (lf 141303889002688) (lf 936856480538820676) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220629) (lf 123151745187868) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 918836584605384762) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510223393) (lf 738671708655091732) (lf 6510223393) (lf 6510223393)) (lf 3260715)) (node (node (lf 2214830101) (lf 1053968763756265500) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 1117009264277127252) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 101165405093914) (lf 57731273498697) (lf 57731273498697)) (lf 3359079))) (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 6863008545114027376684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8560009900915381501960) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 936842186350706730) (lf 2056403) (lf 2056403))) (node (node (lf 385031) (lf 8633895965198249279512) (lf 385031) (lf 385031)) (node (lf 3959873587) (lf 7379535399074901999670) (lf 3959873587) (lf 3959873587)) (node (lf 134154714497172) (lf 8559955859918876213260) (lf 134154714497172) (lf 134154714497172)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 900822184887795740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 9150539929242110165056) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 81369766608916) (lf 15504023779) (lf 15504023779)) (lf 3424567)) (node (node (lf 12819112095) (lf 12885426228) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1103486372243030036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 765699903489130528) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 126452897726516) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 8265042159511796252716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 765686708141637640) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 909823887658270768) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 12214255644) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 8412616117599299239990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987383320) (lf 747674509863337996) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227925)) (node (node (lf 10330573015638421454868) (lf 954873077803057180) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1581121) (lf 954873078205808712) (lf 1581121) (lf 1581121)) (node (lf 1603338648727093284) (lf 91265370996758) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178821)) (node (node (lf 1008894837821472912) (lf 105565599039546) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259987013) (lf 630578716099051528) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726093) (lf 8781695102167609573408) (lf 15906726093) (lf 15906726093)) (lf 3539327))) (node (node (node (lf 9740205143287027277830) (lf 1117015861950873696) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6936768500368374268044) (lf 102260621656116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 8781505937789120135176) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 111063023157322) (lf 2056381) (lf 2056381))) (node (node (lf 14026940553) (lf 864785690750451740) (lf 14026940553) (lf 14026940553)) (node (lf 105565532897432) (lf 1008906380545622070) (lf 105565532897432) (lf 105565532897432)) (node (lf 696349) (lf 999876089399001100) (lf 696349) (lf 696349)) (lf 3178785)) (node (node (lf 50031738724379) (lf 1008922871206674460) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595480224) (lf 8412670172889455689804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777123) (lf 127550328717334) (lf 131407277777123) (lf 131407277777123)) (lf 3211601)) (node (node (lf 15235113123) (lf 123158993305676) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 6493920521460625080328) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324303) (lf 855774093852000292) (lf 69826438324303) (lf 69826438324303)) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 1105972) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 15033417824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 5903651732698609958920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 882796792335859750) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136398098442) (lf 819738698689445912) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215908654132681342992) (lf 116554273030196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 114355115524166) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 8456142876) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 102263037837370) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 828759098391920660) (lf 141302345490593) (lf 141302345490593)) (lf 3178801)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 125352782102618) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047258185) (lf 909811792090808346) (lf 7047258185) (lf 7047258185)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 8486322023603420708908) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 7453223270889304653832) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 101166881488944) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 7822284261949826400280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 16510599378) (lf 6272586616372495335436) (lf 16510599378) (lf 16510599378)) (lf 3178765)) (node (node (lf 10256632915856606773254) (lf 1008908577555300380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 1053947873035239488) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772475619) (lf 999880487445659668) (lf 15772475619) (lf 15772475619)) (lf 3473723)) (node (node (lf 14966841503) (lf 737332) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 134700509741082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630361895557480490) (lf 101165807747104) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1026920779659116598) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 954857687458938924) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 792708305905909768) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 104465953243198) (lf 2023607) (lf 2023607))) (node (node (lf 2214731785) (lf 13690830876) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107586587) (lf 792710506137124876) (lf 6107586587) (lf 6107586587)) (lf 3211543)) (node (node (lf 101715631349909) (lf 1035937872303685660) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926222913568) (lf 1117002666804461640) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041039229124) (lf 1044931877552914454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162439)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 6272523563778688778248) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 828755800930730020) (lf 15906480301) (lf 15906480301)) (lf 94567060045835))) (node (node (node (lf 7379382255801213173892) (lf 819738698689249304) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 900825483422728244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 882780299661443080) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 130854232637528) (lf 2007277) (lf 2007277))) (node (node (lf 7674638256168252833928) (lf 94564040146972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1116998273120780440) (lf 1035927978309894198) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 1044912086343942156) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 85232590957989897410068490) (lf 116556688949276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 8412724216084984234060) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288167) (lf 828750302701420570) (lf 135805324288167) (lf 135805324288167)) (lf 3342675)) (node (node (lf 55528894341157) (lf 136353133035596) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595131529) (lf 666607516339306504) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877774) (lf 999889283538681892) (lf 131407344877774) (lf 131407344877774)) (lf 229383))))) (node (node (node (node (node (lf 286725) (lf 3489890311) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 128657088397396) (lf 125905692565667) (lf 125905692565667)) (node (lf 127556839309448) (lf 8559955857719852957704) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407344877774) (lf 855785095410728998) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 352267) (lf 83568923738136) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 105561572507700) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 1044909887320539144) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884563640414) (lf 1044939574134489150) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812127763) (lf 100059182432284) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629418) (lf 864793389076840506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 828747003763834900) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 18143888236565) (lf 136347495645212) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1053958868151517268) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 828753601236353050) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3342681))) (node (node (node (lf 1204363) (lf 12886007872) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 136355146301546) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921925) (lf 8559982879317617229832) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 936839987864404006) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 1116976278525083672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995944592) (lf 125351037190196) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973385285) (lf 7010429357724455305228) (lf 5973385285) (lf 5973385285)) (node (lf 3350935) (lf 936859779073704010) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235077) (lf 954863182198259740) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565801365676) (lf 8633977051981774651456) (lf 105565801365676) (lf 105565801365676)) (node (lf 140752589553824) (lf 8560081965106489327636) (lf 140752589553824) (lf 140752589553824)) (lf 3375413)) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1053968765098475622) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835915977) (lf 999883785980543002) (lf 136904835915977) (lf 136904835915977)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 15704580202) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 7822284272944942678060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 828753600028393480) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 855780692129726512) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 8634031073187070640152) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 8265006136212335362102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 720652910891106316) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 18143619768329) (lf 954868679756480540) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 1026926276613275712) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 87965628104726) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 87045020344130017658339344) (lf 1032244) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 134704134553680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 882793493800976416) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 1122439) (lf 954868683179196480) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 864791188308672564) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 855785093397463048) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 107764488126532) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5436219409) (lf 15435874332) (lf 5436219409) (lf 5436219409)) (node (lf 1107986675685277862) (lf 8634031089679745056822) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 745557) (lf 855760899712466956) (lf 745557) (lf 745557)) (lf 3490073)) (node (node (lf 101165808427156) (lf 112156226453532) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115557171377) (lf 8486529204579442917448) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 104458302767126) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 11476967587) (lf 13422510152) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 7453115184498247565320) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 7674638258362913259556) (lf 7449960495) (lf 7449960495)) (lf 83571943637016)))) (node (node (node (node (lf 548875) (lf 109955994845195) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 15301640282) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 792708304429301768) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047094321) (lf 936849888703545382) (lf 7047094321) (lf 7047094321))) (node (node (lf 1400971) (lf 94568200896536) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1008916274136809524) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 936823495189987336) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 107758045675588) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 112155286732828) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 864793391492759610) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 720657308937617428) (lf 53332690018337) (lf 53332690018337)) (lf 3162411)) (node (node (lf 1946378261) (lf 1035953265466703900) (lf 1946378261) (lf 1946378261)) (node (lf 55530236715075) (lf 1008922873220038740) (lf 55530236715075) (lf 55530236715075)) (node (lf 1908841) (lf 792718201510559770) (lf 1908841) (lf 1908841)) (lf 3424613))) (node (node (node (lf 1597603) (lf 13690830859) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 900814488306352172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 720650711867850760) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 792726998811541546) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 7527091320773662916632) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 1035953265466703924) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 7674512144379207122956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 1071971067906162768) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 1116992771199516700) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211743) (lf 954868680159297600) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 882786895523250196) (lf 6778806339) (lf 6778806339)) (lf 3506485)) (node (node (lf 6375596055) (lf 136350985551916) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1130484879725854732) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 828753601639006240) (lf 128108541542600) (lf 128108541542600)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1026915279751708683) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 864785694911365164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 747672310840082440) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800679) (lf 96762929397808) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 8634112137980363456536) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 7527172402059630149686) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210304249880) (lf 828753600296828940) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326223)) (node (node (lf 48930482233365) (lf 1116998268757737500) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935583390) (lf 918844281186779208) (lf 105565935583390) (lf 105565935583390)) (node (lf 1603338648727339044) (lf 90165859352598) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473729)) (node (node (lf 123705863905425) (lf 123157516910646) (lf 123705863905425) (lf 123705863905425)) (node (lf 1646665) (lf 134705744511046) (lf 1646665) (lf 1646665)) (node (lf 9224435015574619766954) (lf 936836689329520672) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408255))) (node (node (node (lf 79791760533807327459983364) (lf 116557292978260) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 864793387331960884) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 101164197281800) (lf 16040714443) (lf 16040714443)) (node (lf 2056427) (lf 122058139484230) (lf 2056427) (lf 2056427))) (node (node (lf 14026940557) (lf 94561490010140) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 1053942375477100598) (lf 136902151184567) (lf 136902151184567)) (node (lf 794701) (lf 909804095509413900) (lf 794701) (lf 794701)) (lf 3277083)) (node (node (lf 1269787) (lf 1117004865827602460) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1053952272424058952) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 114354578571286) (lf 61029808136231) (lf 61029808136231)) (lf 3244363)) (node (node (lf 12013854883) (lf 13422805064) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 5903624711100845686792) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523735087) (lf 909828290805055524) (lf 8523735087) (lf 8523735087)) (lf 918817895927611416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 936823494652641288) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 1071957877524906022) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 10201284632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477615) (lf 954875276826345524) (lf 4362477615) (lf 4362477615)) (node (lf 12470404363979179180050) (lf 666609712141336588) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3187075) (lf 999906875724726340) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 125351036878876) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029098) (lf 954865381624414266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 828753600833699860) (lf 53332287299617) (lf 53332287299617)) (lf 3309867)) (node (node (lf 2214830093) (lf 1117019159478976540) (lf 2214830093) (lf 2214830093)) (node (lf 97926090784102505085681668) (lf 1026943867054456922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032807) (lf 101165405241370) (lf 8121032807) (lf 8121032807)) (lf 3424615))) (node (node (node (lf 1409359877) (lf 14228217940) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 6272631650169745866760) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 93464394514474) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 819738703521300504) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 7822257256844736544822) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 8781316788803793485836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260681)) (node (node (lf 10256524826167014998022) (lf 918836583665713180) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705567) (lf 954868682575216704) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772459235) (lf 999880487445512212) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 14966595743) (lf 13422362676) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1103503964429336596) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 792721500045443104) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 136348502523956) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 8633977040986658373676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 765686709349597192) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 936845485422542896) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 12482723868) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 8486403093894271664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087627) (lf 765688908372852748) (lf 6376087627) (lf 6376087627)) (lf 3277077)) (node (node (lf 10330573015638421454856) (lf 109957203165212) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738356162593) (lf 8412670170690432434248) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132933) (lf 882802288551657494) (lf 130307766132933) (lf 130307766132933)) (lf 3195205)) (node (node (lf 1008911880453079184) (lf 112162668904506) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 5682227753418909384712) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 828753601907441700) (lf 15906726061) (lf 15906726061)) (lf 83571943604235))) (node (node (node (lf 110511187370117) (lf 136348502573176) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 1026922976333217844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 882780298453483528) (lf 5436465225) (lf 5436465225)) (node (lf 2105589) (lf 114361558040656) (lf 2105589) (lf 2105589))) (node (node (lf 11879587985) (lf 900814488306286620) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 8634103147273783115830) (lf 136352328261814) (lf 136352328261814)) (node (lf 630813) (lf 909804096448970764) (lf 630813) (lf 630813)) (lf 3211553)) (node (node (lf 50031738740763) (lf 1026937269984591900) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 8634031101774372962380) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 114355115524118) (lf 128108608643239) (lf 128108608643239)) (lf 3244369)) (node (node (lf 1351717) (lf 125358016593996) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 828743704423596040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438324271) (lf 936838887815823396) (lf 69826438324271) (lf 69826438324271)) (lf 1035911486239457304)))) (node (node (node (node (lf 1597573) (lf 1138740) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 126459138850916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 7231817306008113594376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1666396739890462770) (lf 936839987327451174) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017453136196747268) (lf 837753097467363352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106114751766673) (lf 1026937269984591924) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 6124985642184786214924) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 1044949469739221062) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 837769590141796380) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 1008908579568877626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345375905) (lf 7231916391796985692180) (lf 141302345375905) (lf 141302345375905)) (lf 3211569)) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 1117019159478976602) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 936833390257684506) (lf 66527500738633) (lf 66527500738633)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 15301640199) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 819749698637578284) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 7674584199774221926408) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 936849889374634032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 864774699795087384) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 2015442) (lf 828747003226963980) (lf 2015442) (lf 2015442)) (lf 3195149)) (node (node (lf 1253401) (lf 1116994970222805020) (lf 1253401) (lf 1253401)) (node (lf 96114251527134608856825886) (lf 1116998268757950528) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007363) (lf 1044916484390453268) (lf 15504007363) (lf 15504007363)) (lf 3522875)) (node (node (lf 1318945) (lf 15033172020) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1103478676735262756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407546245291) (lf 936849888300892192) (lf 131407546245291) (lf 131407546245291)) (lf 3473785))) (node (node (node (lf 73735) (lf 1035927978913873974) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 1026915279752085548) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 7674638242969750470664) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 936853188446388286) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 14227767324) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322663) (lf 918834385582129206) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107521051) (lf 855785093665898508) (lf 6107521051) (lf 6107521051)) (lf 3227927)) (node (node (lf 101715094446217) (lf 1053952271081603100) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 109959619231816) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074085041039229092) (lf 1071953475719790614) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211591)) (node (node (lf 2885984291) (lf 112163071557696) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 6493884492663606050824) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 765702101304426532) (lf 1957999) (lf 1957999)) (lf 100064618266635))) (node (node (node (lf 900799099506311300) (lf 837753097467166744) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 954868679756480564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 8781532959386884407304) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 882809985267433534) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1008900880973791260) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 1053942376819408950) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357932669026334) (lf 720657306387398676) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3227941)) (node (node (lf 86871821664394) (lf 123151745499164) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 720660607472500762) (lf 131407143526567) (lf 131407143526567)) (lf 3391829)) (node (node (lf 55528894275589) (lf 13691240524) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107132035209) (lf 7453151213295266594824) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040935654) (lf 828755801064947750) (lf 16040935654) (lf 16040935654)) (lf 1105948))))) (node (node (node (node (node (lf 548869) (lf 9060122652) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 136353669906516) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557309112456) (lf 693629111150755848) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449944145) (lf 882806693175001126) (lf 7449944145) (lf 7449944145))) (node (node (lf 614411) (lf 1053925882802176024) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 918844280247222324) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 1071931485487415304) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640382) (lf 936853182003937342) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 102258474123292) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 8265006138411358617658) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338137) (lf 693635711173345300) (lf 6510338137) (lf 6510338137)) (lf 3260711)) (node (node (lf 18143888236557) (lf 8456454172) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1117009263874228308) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 747682205236772890) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3318163))) (node (node (node (lf 1335435) (lf 13422878792) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 819749693805723692) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436448843) (lf 6051252706886319079432) (lf 5436448843) (lf 5436448843)) (node (lf 2007219) (lf 999890383050309670) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 83571339853848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886352016) (lf 126450683035700) (lf 12886352016) (lf 12886352016)) (node (lf 5973385237) (lf 7231790286609372577804) (lf 5973385237) (lf 5973385237)) (node (lf 3449251) (lf 1071967769371279434) (lf 3449251) (lf 3449251))) (node (node (lf 83572884127876) (lf 100061598367772) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 900825487046672448) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 855785094202769428) (lf 1859683) (lf 1859683)) (lf 3391797)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 134699301781512) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899593) (lf 1071941381092212762) (lf 136904835899593) (lf 136904835899593)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 864785692495446060) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062963875027697860) (lf 7231871349203642138632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523817079) (lf 882802288686039088) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 9150539907251877609496) (lf 1695883) (lf 1695883)) (node (lf 169328347742228) (lf 8412580088802280210486) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426865737) (lf 720652912099065868) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 48930482233367) (lf 105559156588572) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309471) (lf 8634112159970596012096) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 87966836064278) (lf 55531981545509) (lf 55531981545509)) (lf 3375425)) (node (node (lf 87046200935750735069642768) (lf 112162400469046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736542807803314182) (lf 134703328313412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234498250) (lf 87966836375584) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479))) (node (node (node (lf 1368199) (lf 918844280247222279) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 954863182198259764) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 882806691161735176) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284712) (lf 107764488273988) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731940489) (lf 15704342556) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287311014) (lf 9150539923744552026166) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 745549) (lf 855760900920426508) (lf 745549) (lf 745549)) (lf 3162395)) (node (node (lf 101165338624136) (lf 1008918473160097820) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115557171361) (lf 9150611991234194735176) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 104459510726678) (lf 61029942616135) (lf 61029942616135)) (lf 3408201)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 630578720528236552) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735143) (lf 792723700276658212) (lf 8523735143) (lf 8523735143)) (lf 10201653272)))) (node (node (node (node (lf 286739) (lf 116553869918215) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 15704342618) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 101164196741128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317522337872) (lf 101166210547750) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1663115) (lf 10200973336) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1026930672914726964) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 8560226073697495678984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018049) (lf 1044942872669372484) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 116553870114844) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 900822186095870010) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332689952801) (lf 720657310145576980) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 1946378253) (lf 1053967664244621340) (lf 1946378253) (lf 1946378253)) (node (lf 46734412161093) (lf 1026937271729553492) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 792718202718519322) (lf 7047274597) (lf 7047274597)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 7674566185375712411656) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 1044936280029069354) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 7822239225953552613400) (lf 253963) (lf 253963)) (node (lf 3557187619) (lf 125352782102580) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 666609716570521612) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 1044957166320730200) (lf 3178761) (lf 3178761))) (node (node (lf 116558434312324) (lf 100064014286876) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956087) (lf 8412670166292385923136) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806307) (lf 882786896731209748) (lf 6778806307) (lf 6778806307)) (lf 3522869)) (node (node (lf 6375858207) (lf 11543756844) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 134699570216972) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093896) (lf 747685504979615776) (lf 136355080093896) (lf 136355080093896)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 116557292929076) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 7527172396562072010796) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 999895880608301104) (lf 8523800631) (lf 8523800631))) (node (node (lf 927828394321723526) (lf 11543085084) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11437512784544503578662) (lf 900819987072614454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987481624) (lf 747674508655378444) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3178773)) (node (node (lf 48929945329673) (lf 105561572507676) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550622) (lf 8265060189303468556360) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134550210374361710628) (lf 792724797103849494) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3522881)) (node (node (lf 123708011454617) (lf 128655075131446) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453701) (lf 134704133767248) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444022773874507946) (lf 999887084515426336) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 1117009264881107028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 900822184887795764) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 855758700689211400) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 127555697705030) (lf 2056379) (lf 2056379))) (node (node (lf 10805715081) (lf 819749693805658140) (lf 10805715081) (lf 10805715081)) (node (lf 136901614297241) (lf 1116992771199811638) (lf 136901614297241) (lf 136901614297241)) (node (lf 794653) (lf 936825693676290060) (lf 794653) (lf 794653)) (lf 3326235)) (node (node (lf 32437673631771) (lf 112158642372636) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695649) (lf 954875277229064268) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798918) (lf 5906153494) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342667)) (node (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 6051198663690790535176) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 101166076330020) (lf 69826438324327) (lf 69826438324327)) (lf 954846692946640920)))) (node (node (node (node (lf 1106053) (lf 136348770959388) (lf 1106053) (lf 1106053)) (node (lf 30239724199971) (lf 126458870415456) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509478091) (lf 74772696449032) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 855775194571587622) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 125354526933016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 112156226453556) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 5682263784414951669772) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 111056580591686) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 126450682724380) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 954865384040333370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 747678907909849108) (lf 141302345490641) (lf 141302345490641)) (lf 3326251)) (node (node (lf 1946329101) (lf 136347898544156) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 1117015860944044122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274569) (lf 855768597501820954) (lf 7047274569) (lf 7047274569)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 737291) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 7822239236948668891180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323595) (lf 6493992579054663139336) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859795) (lf 855785096081817648) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 7822257240352062128152) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 837769592289312822) (lf 12282388643) (lf 12282388643)) (node (lf 134154714382484) (lf 76970511745036) (lf 134154714382484) (lf 134154714382484)) (lf 3293449)) (node (node (lf 10256632912558071889926) (lf 954865381221548060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216672815) (lf 1026926274868363328) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 909808494495481876) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 12819095707) (lf 13690830900) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1103509461987557396) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 792721501253402656) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 900819985864507399) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 918828888023990316) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 828759097586614280) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 999895880608448560) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 12885426204) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8633977046484216512566) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087579) (lf 828759097855049740) (lf 6376087579) (lf 6376087579)) (lf 3326229)) (node (node (lf 10330573015638421438472) (lf 1008916274136809500) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926223028272) (lf 8634031099575349706824) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 96761721258006) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)) (node (node (lf 8265006124671624741008) (lf 116560715481146) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933703852103) (lf 5903588682303826657288) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 747687702794911780) (lf 15906676941) (lf 15906676941)) (lf 9328361479))) (node (node (node (lf 110511187435657) (lf 10200776728) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 1116994970222805044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 7453367386077380771848) (lf 6510223433) (lf 6510223433)) (node (lf 2105581) (lf 122058139484248) (lf 2105581) (lf 2105581))) (node (node (lf 14027071633) (lf 918828887084204060) (lf 14027071633) (lf 14027071633)) (node (lf 1116998273120780440) (lf 1026920779055136822) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 936825694213242892) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 85231410240267290920763402) (lf 1053958868151468060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 954875279644983372) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 122052099637270) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)) (node (node (lf 55528894275619) (lf 126457528238156) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035269) (lf 7010429355525432049672) (lf 128107132035269) (lf 128107132035269)) (node (lf 110621361574202983892762670) (lf 90165859631140) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1116976279532273688)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 136354743648356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053955576194228362) (lf 693629114103578632) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2023669) (lf 91265371258918) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 954846689523826712) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 1117009263874179124) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 6272559594774731063308) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 122052099637318) (lf 3293443) (lf 3293443))) (node (node (lf 83418980732527781374738436) (lf 864791188308672540) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559227) (lf 1026922978078392378) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668560) (lf 792714902975676436) (lf 140752589668560) (lf 140752589668560)) (lf 3244337)) (node (node (lf 2214846487) (lf 112161729380396) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 136347898544218) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032777) (lf 84668301492250) (lf 8121032777) (lf 8121032777)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 15301927012) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 7084387488397454164012) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 738665111585325064) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 101166881636400) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 918817892907712536) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 7379562420672666271798) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2015454) (lf 693631313126834188) (lf 2015454) (lf 2015454)) (lf 3244301)) (node (node (lf 18143619768341) (lf 102263037575196) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251527134608588390430) (lf 105561572720704) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007331) (lf 84667093172246) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 35736342732825) (lf 15301640244) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172895966150788) (lf 1130500274499485732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900137643) (lf 101165807894560) (lf 130307900137643) (lf 130307900137643)) (lf 3506553))) (node (node (node (lf 188423) (lf 1116992772206690358) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1053936877918961708) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 792708307113869320) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 104465953390654) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957257) (lf 737308) (lf 5435957257) (lf 5435957257)) (node (lf 855785096552530086) (lf 8412634131997808754742) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232909905995) (lf 101164465569804) (lf 52232909905995) (lf 52232909905995)) (lf 3277079)) (node (node (lf 101715631349897) (lf 1117002666804314140) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389105) (lf 8486511190180933402696) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003056068993060733092) (lf 12348604438) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227975)) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 828739306377019400) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 828759099465662500) (lf 7449960551) (lf 7449960551)) (lf 105562176487435))) (node (node (node (lf 900803498022609030) (lf 864774695634042904) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719403) (lf 105559156588596) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 909801896486158344) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 882809986475393086) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 1053936877918584860) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1116992771602710582) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 792714901499068436) (lf 15101321423) (lf 15101321423)) (lf 3309861)) (node (node (lf 102265185853578) (lf 125351037190172) (lf 102265185853578) (lf 102265185853578)) (node (lf 13624713411) (lf 1008922871206723668) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 720660608680460314) (lf 135805726941351) (lf 135805726941351)) (lf 3178841)) (node (node (lf 10773132750418740527108) (lf 14227816532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127557309112516) (lf 7674512142180183867400) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407344877774) (lf 828759099599880230) (lf 131407344877774) (lf 131407344877774)) (lf 229387))))))
set_option maxRecDepth 524288 in
private def p26339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9404c5003923a0cbc49846d58f3e1b52363c05d0176017436346dd86aa0712363c2250d8e0b2436e475f81761b1c3d9875f1fc140063ad86ae8d43017404386a11fc91eae3d587510e9e0d6a7ffc42309113ff63238f809f5b3eb40e44fd986fa3f6279bc2871e6d3fee07c8ff88ed71f143b54ff9811a033a20fc08f083d1b0e05d86c30d8e1f0c3d986af0ebe01b400383c29fef02ec36186c70f861ecc357875f0786001c0374421811e10827fac067019d3fce1f284789fdf069c0418fee9fe30b347a14fef820a0b347b04fed806602627f5c6b30e213fa606e84591fa93f96228805d06fa3f927f3c05d1fcb0f6c1e24fe38aca17f27eecfdd01753f8602e83db07913f7e07480ce9fbb1b1c359806e8d9b1b3405d413580ba051409a4fdb81820a8a7ecc5b508253f5e35987749fab0f8434dc05d0d351b763d986dc9fa71b0c05d4fd18426086a3d7c7c70f5e18727e7c05d1f9d1c7e359871e9f9f00dc0354fcd828a036c1408f42867f066c0608683067e3f2e1a982a69e8701747b787870e12086400780051e853dbe02e86b70dc23dba7e4c05d028a04e23a0c79f0e813f1e7b386ea9ea3005405d8f510d2d1c563c387148eaf1ecc3ab4fc583ca09e23b2c7450ec93f0e1af82a68d4b1a9405d4fc183ca0822362c6c501753b5605d84791daa1b0a7dfcfa506b53d660f18f589f7b056c17e4fbb80ba034c04a806d1f731acc35f4fb7820a04ca119c30304653cc60338f309f6b021411947278f8e1c9a7d9c32b06ad3ec630b86889f5f1f3439bc7c70e6d3eb67b386f69f571e7c3894fa981ea0a9a7a2c08901d6099c7a24fa7839e14927d2c7b90e953e8e3c3869e9f43191c33047b98f761ee2365c6cb01751df63e3877c9f3f0ab41614f9d855a0c1a507c66d141e13a447345fb8aca17ea7cdc2ad05813e660db83509f2f16447634f9585660ccc1834f9388d218023e4c7cb0f923c82368c6d10f8a1ac239ac2ad060e1cd43e587b50cc13e4623786009f1f11a40674f8d81861802784c2ad1e113e2e11a80bb1ea21c3a386c7c30e191c163d987048d671ecc3594f7f80c23dfa7c4c05f02693e1e0a281c49ec3017c7b04f0985823c241834f858f961cd27c1c2c11f033c7c3304ef380923bca7bfc03500d51c9e39382c08d7b1f1435e4f73810a01840ef8f73046a3df63818f7b8f8a1c3a7afc0611ee51c060ce81870176025c352c6c30f861aea350c76501761a9436646958e021c2434a86a10d5e1d8c7af4f798d8e02ea34dc0bb0d861b1c34a869b0d5e1d7c7afcf5f00dd3dde3d9875e9eeb1c243c387629ee7077c10d4f7186fa0f2a36ec6dd02653dbe035800302653db60258ee29ed70a6c35e871d8f8a1c727b4c08f08ca033a7b2cf6501753d8e7b180ba9ecf1ecc36e4f658dba1ecc3634f638d9207a40994f6181761b1c34d86dd02751c8e35087229ebf001c1e24f3381123cca36cc7c30db13d2602f8f489ebb017c01b80db028a3d6e0358f3581763cd43574f5980ce0b5c1124f3f9e7e1c027abc1a502653d563e1870080f3019403c46e98f8a1ba23adc7c30eb53d4e05d86c70d361d7c1e14f518f8a1b127a7c36306993d3637981c69e9702ec79a86f29e9304147a3c0bb0d8e1a6c36e81349e8b014405146df8dbe1e7c3834f43826601ac7a0c6d91e7f1f0c3574f3d8dea3cee3e286d09ddf023c7774f398d421c223ccc7c70f31084e38480bb0d421b2a105c20b0036084a0bfc08b02fd3cde0ef82188e370a6c05d871b1e6b1f0c3614f33809e028a798c1e304491e9e03381e3044d1aa635487a69e5f191c3438f2d9d7e197a768c04d1da118863198621075612c2795c473088d060e04581829d83191c76046298c6618a425e4f298c860e9c2584f099e121cd2793c6430cd13c960f681ef0c793c8e31f85a50ccd1ab678886ad0f913c8632386889e0f3c1c39a4f1f8f6e3c763e387268d4f1ee4353874b06ad1ab635687b50cc53c6e14983569e33044c1614f178caa18fc34782ed0cd13c5632386629e27079c0174f118c9e1a22787c35905a23c363a387318f961cc2394c72906b21a9c3a54f0b8f923c263e587248f630aac16146e58f621872355c6ab0dc93c1e3e587b49e0b1a9c39982d09e071eec394448f8bae0ec42234485890a030c2474f018c9e0cbc1674eff803200ac1dc4efd9dee3bee04681e504893be677c8c8d07b2320a77cc3ed191e0f74640431b8cde0c8418d4ef78cde0c6a335c6530cd53bd6191868087db0fb41eb8c849de70194077815900f53bc63b081e98f3e1b7a0f3c1e703d218f2777c46b08413bb632986669dd711bc0674ee98c5618dc25d4ee781de01940af80789dcb02fc06481d49497292c1908b0a9dc701941fe807c9dc31464233848c9dbf0194078807c9dbb01941fd807c9db703d476cc36b054d3b5e23c875b1dab1f0c3b844bf897e18b425c4ed38a2e1a02765c08f06fe3b2a768c06501e60fe403e4ecf836a146423385029d9b019407983f900f53b2e21a846508353b260f582429d8f19842a68ec58f6e1e2e3e3878a8907176c340447d88fa120c0674ec38c8e161c2c5858d0bba3b0633086871d7f1ed475ec7cb0f913aee087817c9d7318dc31682250b0d3ade32586628937126424d802e9d6b0a5c3094eb385660ca4182422d83d608b2129c29704a5) (q (ReplayFast.packedGroup 6 0xb8a86cc23f0635435e29a85c6a1ab196c25d50d38a7200ba868c7b70cc5432e86582c2a19f0e2c2a550cd8a7214dc01750cb8c2e198a864c3210d01431e7d2835884ab0a5c12a50c5875612c2861c23f0b91430611f831486130ab418450bf810e02142dd50bd8f721e6a85dc7b90cc516ee29585ba9f330c447cc50b980c21d8c7bb8f391ef2002c10d4fdf81123f7a85bc053014942d620f842106fe1132859c055041d41de07b9076a1631af43ae50af86fa0f84856c3c518e740040374c5998e631641488c62a00b06d407b90048f87017c3e18ef1027542ae01d805f01aa42a43d686d90d7542a60c8809486770a0c1aa833aa14f00e406e83eb00dd429629d85c6a1470a0c1aa90a18d961d0c19d4c73850a0a0c639509f80720f541e2909da00201b2723ce491c9a0fa47234e4987aa0f7c724509b808e029284cc53b0c01418604a9061038d425e0788edd809a3b7284ac1ab059a04ca82ec5d120b9424e07c82a2a12300dc03750178a86405a847c0f503a142361668fab0dbe0862845c2c91e6d42261af9084a067125c258426d84da40ca843c1db1f9e3cfc10c508581f20a9a841c4550ed142061b28680a0ff3ee404b507d8ba617327a6c6d91e9941ee29a855aa0f30a2c7bc50778a32075283ac26d0d0141ce18181a702ed41c61a782b51ded0d161a280cea0df06ec803506d83763baa835c6030c0241a629d85cc9e53125c79450678a2a11e2832c3770785418e2ea827aa0c31af437a505f88de180a82ec5350b99416e36986bea0b314ec2c35057855a0c1282ac433012d3b8e0798ee2a0a701ac35790518db209da827c515038d41367c481e90d3909c6138826f0d01412e16482f4a093001c1e150478eaa108c1cb470b84361c2c3b283c6a08b1da47a650438952047a7f4cfe90d9d1b5636a869c85cf069408282e6a08304f40e8503f83be3d54386821904720b2417f83489fdb3fb4039503d8d6601ba81dc249014540e60258078a06f0ddc1e2503586c20bca819c443014d09de0d281051f1109ce13b867f04e540c63b88478a05f155c1de502d8db23d5a815c2ff06a60d22814c0ed0882029a813c715046940962ea8278a0471afc810cf671f11407e3a78358a0270e0c1c0863c9fe701ac7a08f569fdf01ac7f6c6af1fd31b647c44fe78e621c927ecc0ef02b23f4e02480789fa31c1c0f4813a9f9b05147ab4fbb8cb60ba2173cf6702750b7e16f862f05cd3dce7ba83c49ee3041409d47418e261d0419d46c780ce1b1a352c0810d493d760308fd08e6b192c39a470181aa1c0277cc0871fd11a8622c86a08d2b018c34a4eed833e3d72119c08504651f2e06f8ff28f8f021c7ec47c5851a3fba3e1c45b1ee11eee0408fba8cd718fc33547b38b1a3be23d6c19f202504d60cf81348f53067c7e647a188a63f9a3cfc0811fd91e761438f728f2f015410443ed87de0fb2037c05d00dd01ae02e806a80e30174038406d80ba01b2039c05d00e505de04181768433018410c40998102026204ec081013908d6042823482f3020c0bc417b810605ea1e3c063078d0f1603183c4812b020404a4411810e10421e1c06307850f2e03183ca8793018c1e4421d80c20872110c0610441086e030821a843f018410f413b80be04ea09bc05f026d04e602f81388267017c099440f810e103a04bc081012d026e040809a8473021411c4413810e104a11bc085046d1e5631f8eec8dcb1eec37247938f761e52399c7bb0e651e363dd878c8e331f1c38c46f18f8e1bc234cc7b30d311e063d987808dfb1ecc37e46d38f661b4a3b4c7c31fa51d463e187688e9f1d443a7473d8ea21cf2397c7510e5d1e3e3d4879c8f131ea43cb47878f521e3a30ec7cb0c391d163e58792892b1d1424a47858e8a1e223c1c7450f091dde3a287768eb31d143ac477b8f0e1e8237fc7870dfd1a8e3cf86a28ef31e7c3c146f98f3e1be234bc7c50d2d1d563e287548df71f1437d461d8f5a187224ac77b09291a8e3bc8494802b1a8c00a469f8d3e005234ec69d00291a6634c80148d2f1a5c00a501d8606069c144833a9e6f018479b4f57820a017c7ab5019833a4062793c6531e4d406e02c8edc9dc303dc770441b811e106a053c089014d1576320855c844b019c112441d811e10722e4c66d0b9108a60338228844f019c113422b80ce08aa123c08d048d090e0468242848b02341224ec9811a3b2218bc66f062d199e31f86668967190c25945cd8cda173203dc06500f501fe032807e814b022405240a38112028a2adc6410ab5158e32085628abf19042af45618c82158225bc643096d12c632184b0896b190c25a45cb8cda172a2e7c66d0b9d171e33685c680fb019403e46698c7e19a218ec66f06390c663378318862b19bc18a4ebb81163aea0bec08b02f9060604581809dbf012c76f4f6d81e63db2116c067045940660418101030a05da80bc541005d405622084889eff03747bf471d850603841aa829a8e1f1c743874fb78d220c8c2414fab834e01841668fb68e7f3d9c39f46ed9f561bb23a1c7870e851dbe3a2876e8dcf1f0c3734fa38102035c128803d01291c2600a8fa30e11404e07f813f0265404607582a6a01f0bac153500d811606e4803500b83c6083a766c04d1d991b26032804b00f902ee36480baa013012c773500781f2401623380ce8d4b) (ReplayFast.packedGroup 6 0x9343524437819602fc21b848897ef45947cf4bf58046005c1de85d707712fce6de83db1b752fc63db8f1d0f612fbe0338e1f23b238725f5cdf707de37d2439c87307de0fc475048739d360fcc74e483b907601945fd88731a620fbc699487380ca20ec5fd8d35079a416c69983e91a5a01945fd8d011a66052428c81631a1a008c00b90df077247842208d0717d632a241dd1ff10760f3443983d507be0f6c69d90df1a72019401180170a3234bc6818d0f02c60ee40a2844123c232bc6848beb830e1f92439c06517ea300c43991c90ca61a34600866707ae0f445f88bff17d62fe2439d1ff00ca300c4398bef079a46cc9014bef80ca48140b1487380ca2fd45f983d707ba0f445ff8c0517f22fc45f587f1099621ca5f5c065079a016c011801721be4814765902f07722fb45fe8bef084611048f0808708b22f443808bea97e701946004bf180ca019c5f880bf051a0a045fb8fc317e5481628c920398020f5c5ff52018ec23ddc0f48f7900123e228ffc505239147f6299855c8e0300f438051fb8c6e18ac25e51f98b6216bc2998560a3ef0f0410d42cb81061c02101c1db050200dc06d81450f5201ac16586af0d620b0c7aa86fb0406086c294854aa3eb0a347f851d5859247528f9c557216547c632b91cc8b133c7416345858b1218ac2c251b5a36a0fcc1ef8e6ea36b39ac1f08e78a0b70f348d9502f8046005c8174d7d8aae46d2662c19120b532fe65f8d7d0316331265fc191030a32fa8f7c6d9026535166a281411a1947b63238684a3d70b341468f64a3d30ec42d851e786563c828f2c37d081d478e0d28f48a3c3032400f817ca3bf032460dc35d069d2f565ea8bd70316306a5eac191030a2f528eec1fb0aa5416e04b905b023d42b600980052159476e357875b078542c68588096a13f0ddc84f51d980ce01941eb83ef1891475e39582c0a3ab03246ba91d3859a0d3c74351d18ca647328e7c06700ca31346a981451b5d473624b84bca39715b44204e57a10a395a84cc587213216228e4c4bf0196032428151c5a38a01948e3cc6d028e303a8e2c06518513f467e88220a387007c00b812aa19319bc86451c18bce1a128dfc32f1e2246f61ab91bb8e9e1f4a8dcc0ff1e8d201e05f82a68fd3201c3f451b780ce20d28dac0170042083a8d9c0cb017e12328d8c01b044946be35a876107b60f0c003806c8677068419d51ad85023d728d5c69504353c3e0d281a71e1d46a61238245234f0ad41908316a34b0ddc1e883c2a347076c8d0c28f043540f623c903d0ee9467e02380e700f546762288425081e0e543ab876ca33714ec2e7519984ba0a8a8cbc43d232b0dfc20d51939e4a08928c8c4e102f53dc60d28f70a31f017c0d686ca870f12741c3863ca31b0a1c110518b835604ea8c4c0e700f943de18f90f6909f01940e781628fd31f943f7811d0fd1201e427880702362042427c119022e213a013c067044e009c06751878f6e1e2c2a551858cde0c7c3405183892e196c31e4ef58d223bd28c0c52b0a9545fe0d98ff8a2df191c32f50e58a6645ba3c6cf030f1a4394161517d8bc21e6e295879b0b6d45ee017849b0966048c0e845318bbe14c42db5179873e0ebc0175177865e0d62834c08f011a41a28bac2930c2145ce6228e0707aa38228b8cdfd1c1616d470a48358a66161a417c83509e220ba8b7c5a30ab545b60138224a2d711fc29251699d7a1a1a685c5dd0d0d34166858d05030e328a8b3c2c322cb1cbc3e08662a2c71534395c7870e55458615581170585457e32b84bc90730ccc7604801900213a441c515d8a5615328adc03300d515ce2b9863c8e771e3c39d50af88b242ba8accd2b0316339a782cf050f9d455e019806d1f721e7a7f3c64b05660b0c7f382d0a2ab192c15983291e1d454e3298668a2a3338c0c38dbea29f194c3478668a29b062c663514b83d6089a8a4cf41026507ce0f881f30c79451e042827f0d9545161c08497077e168c1dc514381f2122a8a0c0f506d60a7a89fc08708b61da289ec28d035e3de289dc0d701c22f5a89cc149027144de075825b014d44d60db8311030544ce3268686a26303d4897c1b5019d44b612b912b83ca090a81cc0ef20711f263e487b4a25316642a98ec59d8a19822a8c52b0aa1449e2148425194d449630891238d521ef284ed09d0785448665781491929447e0a0814f1ab1447607b80e91959446e22983db18e731cc1e44ccb84fe0a0466551198b6a10420bbc1a5020a05da88bcfb90129445606e806aa087010c82151138ba61722368c3e909521b44036511181fe041464b46d18da2047a887c3790d2e1ac27a3c05f1e8d3fae7f58fb4a21b077c7da510b81fe062c0d290210dd605da884c059005d441e0ee824f1f69441614e83230bb6027c13c470f84fe0a6c3878fb4a20709fc0ee824b04694406230856707893d960cf8f65027143fe0db8311069143f61888242a1f703ac05350f99e061d2a87bc343056a0c52356c3330d59270e4e18599137d43d6294854ca1e71a3c340412f820e060a094c12f003204a2878c5e10d0d43be1d384b6a1db1a343ca50eb8b4e1e52874c4b10c6e156a3cdc54b0f1a1e6a873c053087a0dfc1dc50e58c32152a12ac081010a0952871c3ab096d4386155832f05a1437e24b84b2a1bb0ec42b050db8e723c0c7cf42e38cb6))) (q (ReplayFast.packedGroup 6 0xd94098808719e908461098203086e0f7c41d83cd17fe20642218211087e338c1288dee8423005c0108210888720ec1e680650762470c0b4843f8e021f8a21bc3cd0f190d9614083df0042108c21a8131198e33d48f984591dda3322098c28101ba0f7c02d80210066026435f86b30e0a01ac0a291f31b56076c5ed813104310a961e683d507be0fd423a836505490fd65fe8bc886cb0f7c1ea8629079a032c05f806700b6008434088231d2a35ac70d8e490a3210dc06e82811b8a1224748819f0846176c2e9844308b20914675851d1c610a961ef83e107aa0f6c31483cd1d562f3c74986810aaa300c5fa420390764724109847504060a941f78e691ada0524292815b0fcd0a966128e6a840720ec8e482130a2e11d431483cd0192019c28c843f1cd635bc70f8dc71796036c0a2819f04063a841f58e8d10461a041528e4d05021ea47f882c918363a0a152c02106ca0fd46fb803700ce387c05f806b0d5e1ac47aa86fb054a076c1248259040238d42c98767850e3d7a1fac2650f2d080e109843f1ade472441d85170a32371c0a280db23fe080c746803900d635bc28c8dc7033e051406d80671c3e032435a86f903920d4c8428e4d0f520d54164834f1d05080e2c6843f1ade472441d82130a2e14646e3819f028a036c0338e1f08e647fc010838b23e60fd46fb87671f9e1e2c78e86b50df207241a990850406393221fd1c91076084c28b8519079a01941f4843f236a39940b491c3180a1e3606580bf091110fe10983f307d2472441d85170a3211d431483cd087e37247478bcd0f1a208c3408bc723be3a125e3cd73033e051406d806723ea388a411c0cb017e2fea3c6cd7300ce388c00f801705921ea47288127017e403a21fc21307d2472441d85170a3211d431491ff079a032c05f8489087e370c5e3878d1c8e4214241c36509060a8a3c6cd69033e051406d8bc700ce386405f80cb091218a43d482c9059a39f43c6835306ba072434086f708861acc8ad8ce88f1b03241a7451d80662fe221fc0bf079a032c2448423239220ec10985170a3211d4314802117fa47cc21f84410d021e3428e47e3852e20923c6c3cd10761c0401091f304260fcc1f4801f002e04b409383b10f191f7e06e80671bae333c01b82510f3e3ee4035478d8b620bbc149881b104a20fc40f829710321e3419082730e72208c1178eb28e03007c00b8bd923d204b228ec6290d020324033801f002e14748c2835d06ca04bc0938e431c02355c6da8cd91b1a04f416680db00663fca28ec8071aae36d466c8de30292036c0198fcf0d621af43cf80970492093c0c38e2b064a0c3c6c6451788ea39b460c852288eb1a4423a851d0e02145c8428e4e8e03201c72583ef1c99147634883db07be147428b88071ca9147672b8ea888eb0f3406580bf00ce016c01080dd08ea0f6c1ea83e107be1c043ef8e951d5235dc75791f30a3a12246fd8dcf0846110401b819f17b633e23efc6910192146c28b8dcd1aea1ea416491d28e03389c28b8e2488eb019c38084751c42145c5f747019cd639b41f785171cd111d6140870101ba1a3434887df08ea412c3d447df87e605243ef87e183563fc23efc68d1092309c42347019ade35c41f785171ad911d674f851b1b8d084e8e4883b00ca008425f87010f661f6c3ef8c8317de32046098c8507c631d48f98c3903b63094348868d0a36201c6168c5b01c61f8423a82128fc301944038c5b1092211c3058ec08fbf1f6c03287b3097e00846178c8d19260f3c2298c7b23e630fc612806700ca31340ed8c170192016c348868d0a36201c6188c5f033e038c140821318e20d3c16482190e0a3de43f087e30c163cba109c281033e016c166835504321f7c1094c2f8fb601943d984bf00ce0f5c6258c15184a1a44346851b100e30bc62e81471092211c070805b0c8e3e843da8ebd0d0a1a2423083550fbe47aa613c7c91f4130962928c1982b6302e00f8017024d1f6e0328c6918da0f5c6354701a39212fc03380650a2e14643808c69188a31b40b491c507ba454c3fc87f70c8e3e8426387b50fde3af48f886850ada1fd2380c3cd019602fc244883b0e021f6a5edc28103b609445ed4bff817e005c0514bdb8d4a02641e086bf0e0a086a5ecc01f002e0bc40934bd786ca42123edc01f002e40cc096470190761c0400f8017004242cc1d8812c8e0347fc41d91c9097e108c21a8441087e0f345fe8bff0fb602fc38082a700ca2f5a380c83b239212fc211843508822ffc28c80c9003e005c093817d00ce019489d805b027a2f6c5ec8c4d186232245f38c3f18460a0404384590e012f6e0328c2d17c6307c0c387fc97b3019c03283dd1832313c6198c8b184a0a040cf808708b23d223edc5190a2e18a48c28bd90fb6008477a879697b301943148ed306ca2f5e6308c5b07ba317a3edc35305261f6c191827c8fb72f64032913b00b6008412187db17ae2f6c61a8c39181630fc6138c3b033e2f9422c8f4a986b00f47b5809897cb051c0cf81c897b7019c032828104fe31025ebc0652276019c02d8be317ae2f945e98ccb033e116438d4bd980ca00841248243186a2f641258bda9a033e043d84bff90760f345ff4c35849a094461a4bff97fe30161d88c03a3e247442d44bff803e005c0964bfd8046005c321864107792fee21f848897f3) (q (ReplayFast.packedGroup 6 0x40ec10047df8f2e0ec42d64797817e005c0524213817e005c10980a48deb1e3407f814101ba0324033805b0fbe21cc76586f507e6388c74c82811efe1abc36c90951d0a0d8483b87971d451bd60a080dd0192019c02d8e1f0dea3a5c1408f7f06c21abc83b87971d3d1f7e3c6814101ba00d41e687df17de3dfc35786b10db21af437d8d7d17d62e9c67783ef19e12e9e0ed8023002e2e9c1288423040215141dd47df8226008c00b87df1797437c1dc47df886a108c0a080dd006a01ac35786b10db21af46be87df05022e9c7708bca974f008404b8099031620ec124824d174e360487e8ddc9797016c6798ced0f2f06b489f478d81ba00d41e68017004235bc1f7814f07e635b40358d730d621af45dd8cb70f1a108c04c824904a21e5c6a54bbb817e005c22080a4975f094404a4ba79a9637cc07f90948c0b0c3404e88230c0921b614b835a9047416c408c519097d1f860e787e88deb03740338d6f1c3e3a0c14087e08c0b18141f783e91d15181674683e51d35146e1b58806842721cc2208212861b04c404e830d02263514032835d82c61f9a186c30d013a2044098430d861a0274098814b01b6032405f8067003e005c0c8818506ba38746b68cef1b3a067c051818304920bfc28d8f4504b637d47198fcf03b60a1c7f5451b803e03240c182ff1ada019c70e8e4b088a3dfc7f886af1d021c3489a910d1c650d76098809d07ca47841ae4445803e0a0414682871c8644d4715435d830a052c06d8629017e019c02d8017177632fc6c38d931a7e3664052819f087a11146cd87db010e11446c68f7f05023cd2186c0c90a36067c0ce81a11abe34fc6b2860506ba0c341a64605813a04c40a580650226181482d451b879a032c05f848d013a04c4411851b0de9218607f90208a37146c408c14b00ca044c40846f5813a04c40a5811300ca1bd4302c6051023058c3f246f5813a04c40a580db006a1bdc35986f50d7a0f3406580bf102221847ff809690c319f433f862900ce337c6678f7f17963362408c14b019202fc033801f032232fc66781831efe0c7c19088109047141404e81310296036c06480bf003e071c0e4819106a6146c65f81830c0a0c841868ce506aa204614f8cd88c0b04c404e851b03220f34302882319d20fa46784605975e18a476984be8a37061406480bf003e005c052844102fa36641f48d9e813b01940988c69013a320a192c19106490d0604281df0d2d0c9606a8096813b019460983cd0286204425084a918ea027403280c9003e2ffc430409d97ea01945d38629013a1a041b78ee5061f146c25f409d80ca304c07f80671892032c064801f06ce2fe47c486db0dc23dec3a18f39013a307c0c18bdb05fe0c3c6378c53051a0b341a081df047208842f785b30aca1814643409d80ca304c07f8f890db61af401180170772108c0338c49017e020c04e8be321ce11040518c7f1902098c135845118b62f340728f48813b00ec885818b013a0bfc124832490230194064801f102221860be8c1e90230194609814302262ff45f18ba70c5202fc00b80a501462ffc40885db097e437c436817310c20c84340836f0a363b92408d0df10212ffe0328c130286044c6168163030a1f925fec065182603fc8f08c1f034a3fa45fdc03b0316047a5edc0c9003e2f6a5fcc0651826032400f81ab034a31bc60f8bdb861a060a5ecc03b01aa33125ebc63709692f3e03386570b0d2f36140828718a12f2e1b6908497930b343d44bc78cae130241dc251013113ee27d87858f0a1b8a3edc80706db0db484047978aae0832380c1db043115be1af88068a3b179c2b745178bce0cbc899448387be0f446334131826211d627b84be8887198478f82c2887f0324348834e886f037414083f58ed23d1c357800300d50fae3ed836586ca0f7c1ed8e7486cb39ac152c3ef1cd1084603282030f6608441eb8c8e8427084c74683f31d1d084e1f483eb1d41080e1ef8202842301943d98c9284070f6c1f08eaa826320ec8e4821308ea080c1ed83df0262084473a8edb0a4908461e683d507be0fd423a862900ca007c00b82a510461a041088bd702d2049a152c3f5019602fc733908509061222098c21304060f7c1ed883b239211d40988c251ce904c641d91c90426080c15283df07aa019c10881311b8a399c6b58e1b1c92036c0a2819f0f520a047f882c923be39fa098c83b2392084c10183df054a08441f08067026246d46e88e291af2396406d8145033e1ea41408ff10592477c744413190764724109820307be0a941088067004204c46a38d591aa647cc1408d4d06ca2ffc65c825110310d961ef80671aa6076c06d80c900b6007c00b8321025e049c6a0813d010606747e786af1eaa47dc3b4413190764724109820307be08448ff83cd0192019c0118017004204c47018db723e6036c0a2819f1bce00dc0ed8fcf0d5e1ac435a870d0df61be40e381c906a60d941248321040204bc2a28d8f0776061c2208cda86cb019c7018bff064a336c17f81871b1e0c3c7168287220d04c641d91c90426080c1ef821123fe019c01080dd026236bc8e791f3033e376401b806b0d6a1be40e381c906a60d5470b836506420c345ff8d89030e334a1b2c0c900ce04bc1a48d8905923fca108c519183239da098c21304060f7c41d8437084610d410884410492) (ReplayFast.packedGroup 6 0x83a361c6c30002003484e4bd3801a0f0a5e6d0bd0cc52f16856821c977714d42e8855c975f02e41e44ba98c26448c3324ba781ba2d925d0c63b05c92dae1bb83c68e3b092c38e4b6788da170c2ff4b65a15a46aa5aac46f0376140a4f4c1df2319259602a812c919f139427984f112c921ce8ac8d9680b7016c8a68d7e902b166c40a45978b36165c2cf8ba090e3196429985808f6716544f4420384061eca437c0f1054d219677b82571df90fb61018c8f07da324a427ca8f16aa04744ac4203840621ca411c9e7102b167c50f48118b1e166c2cc8b6a8fe32d9c2ca8b648b4300cc2d047ed821e060a3f2c06501ce3baa3f0c04707fa46223efc1db051a08623eec0e7213508360f2820c825f06e409747d581b2115c35247978c7a404c3c6c53f005d1a163238f2d0d09103e1bc8425081d1bd62e184208c0b07ac12245a181a6445c035456f834a05147a68fcc8a3711ac28144c3919e238c0fd88d0890700d488a44778cae1602222c23f04e910fe31586230c6218dc792822687e71bec38143eb810604140d28f5087833ddc1e141d3809a0fec03d416183a63bd40e841318c9214a48c38660813315b48d04023879a04c404c802302c20f7c1ed8d752366008c04c813102c20f7c03283db1aea044c23a8d770a32058c6a3814b0fcd058603283cd182e0f5c1e88c15182205845e991c9097e019460b81130a32058c604814d03221f921c7c191175d0dc635f86fd04010dbe0c9811e86d3196417b436783b646b2198c11321bd0c3e35386648427067c10942119f6a1c548a341d5859243fa0a0cef107950276040808719a1008e09880990226019c01183df07aa0f6c0a091c9013a08447128e9303aa213c4038e5501ba0a046be8df923aa421a0eac023026205043f3409d8262008c0a0811300ca07541ae405b832206146604023a392026402d83d107ae019404e8c79042204c408983cd061e0cc403380651896032c011801721be0ef42d0860323963242198c11321be2054437811d10a90c3e1e6809900b60f441eb8065013a31e40338c4b042204c40a183dd0226032400f84c7097e437c27b87ef205e21c44278c3d184e21940be81db06624234610409d8262016c04c809d03ab20448e4409d82860f4407f8113079a01940b1830f1856067c7c486db0dc63d9c35e87650dee02740ea430f82c247840328bd50fc907561e883cd0196019c0328c4703aa1fd42b6860318f9075606580bf00ca15941e58489000e0df4211832518ee10e45f0409d87a20f34064806700ca008c00b80ad07821fd48f886570fde12f426184c70c6e071c3fb8587030a168475d83bd1839016e09880ff0132044c032830f03aa30c40b1819f00b6114c1e08459191a1fd47c48c8923e21b6c76587ef0d7a31ec1c780430fda0c9421c8be680b70c3c0328131022607540b187d51862019c626809d0132016c16482cd18e20d9c03281310226058c64684770fe210fc2924367833e019c0328c4d01fe422462f8281042703847a3405b8faa067c0328067189a03fc1e680bf00b61eb436d82131ec6038c06a80e1191a2f9c62f816118f60ddc021834118aa0d9612d82a28427019c0328c4d05020a3462f856f18e10756187809d013204c40328823191a0f3c2298c7b06d20d94109836703560754638436781fe019402d8f630102021c5f38c89087a1e5a109c06501ca0d9a0eac3cd00ca02644118c8d079e31ec0ea8131022606946118bdb04250d9606482c9013a04c407f830f00ca208c646809908a60d940338c4d059a0d3c63841d5813a02644118065191a04c407f830f08a607521b4c06700ca313414083679db6317a0eac0c9017e07541b2c06700ca313402d836b06c2317c638828101ca0b340d58f630faa0bac3ee430f80ca026409883cd019202fc09e813f18620c3c63d83cf191a0d9440881d686cb044c8d984b70fc10c3e1e6813102260274032813f18622ea4314836506de0d9c187868086cb0194098813d027e30c406480bf03a1084e109830fa1be2fd2109c065175218a41878680813b04c4032809d042605040a18c6c842702640328c0f07be358a04ec3eb00ca027404c8213090631b2109c3cd019602fc2468213084604c4032809d079a05845ef803b181e03fc4088c29033e408c19242138262044c1e68023002e2f2a0b0c0cb017e405204ec09d01ba034c04c83db07aa058471e8e391776335a0b0c09d01a602641ea83df079a032c05f81610912338c2208e6682c302641ed809d01a6338406d8bf3178a18a405f82a705460dc41b49074813b04c401a806b07d6027441186af0db21ac4098803501320f7c089806700ca016c0b087d506ca36fc6b18e0f1d961eb40cf80ff1ce611641be821286cb04c435786d901320f6c6de8d61061b067c127c0ff1f11084e1098696842f06b47c44213842e1da204ec09907aa0f7c7334099813a026418683cd06ca20448d94099861a02740988113079a008c00b851b0c0a084c88f8e4d07de0fcc7258e5117962eec66c80d3084602643588fcf1afa378a04cc0d31aae019c7008035003e1af404b80991afa062c6f18d8d049e11147159087226a0b347214213879a18141868131013a00d405f8023002e1e340a086f504262eec5f782811efe1abc3588f550df635f45f581db043615943ef83bd0a8a)))) (q (q (ReplayFast.packedGroup 6 0x15fc31e4df389ee148a454c32b11512d2629c82050ab92bfe57f8b48957b0ad455e4cf58cb637ca54accf51536139c54a4c87892e321a751c2ad1d353a861d2849909690fb632b83ec9d3f022c0468ef69d33023c74c4e9d865e0cac5194e9b86560c1a740c5350aba3a0402c855a980b00fc6024e9986fe00ba74bc5b504693a561c2841a8e531ca41604e939b1e0d546bf4e918c9e438257fcb2106522bfa747c32b06b13a3618188909d1704141094605810e11743024e658cb239f431e4b0b9cca2c2a559c32b15653a1632d83ec9d0314d42e68fc10ab939f615b8e7c9c9f019c7274e7f80a640a273ec2b9005d121e23384869cef008c413443780c210da585cb0b06662b22739d005097d39b632d849f057218f255ec65b05c91a1e63f8abd0d0d39a619488b88d87018c3614e6796060ccc5604e65865e2af61958abc9caf1ccc3e74e518212042c31e4e4f81920d3416f4bb3976647b2726c5d50cda3bd220ac449216a10547774d35892e34d2725c6470949391e2cc8e469c931784723c32f1d8112962528cf895332a642738aaa9c8709442d04e358a5616da719c4f717f135960fd8d649c6319642c14e2d865e0d5a715c5e1224a45ba670c4f719c138a68dd86869c4f19443468f2289031a348b5447b890211ec0674551874212c2162c1fb058a15426afcd5f0a991e3632b863d0a7a1e32712c599176635f23e4c6470f91388e14180e50e3538868eb85508dcb0aac32786e49c3f17842dc4dbb8b3236ea70ec0e50e1d386e31c8476842309fc1084cf38c9633ca3d1d1690f45320e1558c829c3307ec4d74e178a5616e2701c2ef0cd11eae3d586129c0343e41614dfb871640ca6fcc6a90e9937de2058f2a9beb0a5c4f04df3893a18f26f7c5e11aed3776205838b088d37668bc855a9baf178463f4dd185ae0c5218bc34f062d373e14b86109b9b0ebc2af4dc38a66157a6dec2eb05c500b600d802d077136ee14b86a69b6b193c3434daf8bc23b026cec2ab0c960b3a6cdc2bd06293666323864b0c922bea4dac59f1369364e045808d06310af615d82bd005d1136226844a9b1b047c79e81c69b0f0dfc20e4d818c8e459a6bec5e123d935c6248861b1ae135e68de86869aef44947d04d738bce16543074c6f8bae31ba6b8cf1909691e5e337802f05761e5a170d0f706860b826b7c1fb0b3235963238d649adb0ec42584d6b8c8e192c57e4d69876240ca6b2cfa11ac33b1c3db86190e4d357e30b91d6934b07ec4d24d53822e06fc6334d4d8cb214fc31e4b9783f626b24c5cd4d172e13a44c54d4d89c613bc4c24d3f8c6e18b469f4aa39a9a244c2748aa29a9b138c27789109a9707ec4d14d4589c6237a69fc2230b1534d6258838b19f134c61bf8d2d80ae0eea686c1130f61321e32b879696fb2df44b684ed13152df627a84ef16f9142607083668a0f0cbc28485110a0e0d648dd8f108a130cbc75b8c870f6a142475e8f1096ff2dfc27684ef12d1341e27a88e096ff2dec27a89888c7f18fc33782b50caa18f24b9cb7f09c613a44b94b7f96fe13bc4b846a78d4e198267ccec5230126760fd899c92fb13cc4be4cf589ca13c454b497d89ca13ac4be4cf385561ebc86848a78232229a678c61f0c461602667c17d199e0c62677c7b7022e16223a2c7450f6933b629486491f2d0ed62b1855d076a434a675c3271e3517d639582c68be717d42f9860581fe084a170c60505c133663248cd8839f073c2914ce983f62dc615582c092cf0c7c15a8343062d258e4b38b7112c613b44b94b7189de13d45b8496789e213ac279896696532ca427a8944858b1cac1624ce5852609d2633c32f18cd3386239851e99bf3c7c32f4cd98b221982668d01f0fa5333e0be907084f3028413c4ccb8cae18f2662c0c3084132fe7cf82c305562aea65bc17312b1312e6258662889b1084232844c992303341a74c8f8e72191c85d4c8b864630ea643c32f18693216015801d0255320e08d82c299033efc3314c7f8c9e0cbc3434c7d8cae162a63cc32b1f423c1c82b4c779ffa3e7a5e6c649179a14c263ac595189e2ece5d987ce98df0ea48724c678e521ec2629c5990c2131463cc87a50c1d313e32691c0989b047408d888a989716243db43ed893e18f2101c20307d9312624f90d4988f127c0884c41a1f20d6a61ec1b106e530ee31f90f28f931f243314c398e5e0b0a5f8cbf11d6d30d68638eb697730ed45dac2070ac12ece3dc8fa08d072ed45d98683177130ce2f39132985f017c7b24c2d8cae16ba615c1eb048d30962f388389843191c3258a6a8fb718a43ed4c1f81be40f2356c64f0d59307606a90608deb11b437a456f81b615ba098c59102610e3e070838e8a3b193428e4c1b81be46ba60cc37923393056030913c9823037c88d47c3835a1f0a350c0df0d411f9604487e4888b17542224bfb82022fea41dc03d10750d060308340981f06a48c84c098c86460a602c0d920a9300e01d90a884670a2411947c788b21f1a3ddc0330f75103e228840e8a3706e428d4bff837205f2192c03b06492ff62c790f497f30cbc7884bf583760d3a5f9c0ed01492fbe0da907684db03b413647ad80be1eb23cfc0d30f3d2fae2e890d68fdb06e43f6443f8aea10fa5f1c68d22a52f86023918897bf15b45b24bdb8106021418442e1856a0b825eac0290032) (q (ReplayFast.packedGroup 6 0x46c403e51df9e62326a86dd03d1fe30b5c6514fc7993e43fc64b4e9d9eda18246594e6981ca0a3c6c3c3db17bd350e21a8d869a0b067c64a4c29992a44847f84b4587be32ba58fc60b19692c262b6837708c20f2a0ffc1dd049607fc7da90db1f3905de7b88fc702ed15ce2bb8572958f2cfc55dc4e9129d288e5118d0494872bdc5a28329163d22f645e8ac706662c2245ec32f06562aea45ac8b5146a28fc1998a4c916b3a7451e8329148522a64548e69117922a645488b4960f36fc61481491a852bfe5858afe958b2b141998b0699fb05240a7815119f93e1e06d8f8686370c8418d4b339666253408e8a82914f229c4644239860608e28ecc3772201475e320900aa3ab3dec11951d3833e04e28abc0d322ad473e027812ca397015c09651c7a2961e9c13d4c4d85fa0b8a455cf471e9600441e1431b863606dc18a48a9915222aa453cc4d114e246a8e2c1f508892ae6195832f15712ace1978ab2a3872ba458b8329166926764d9899d13c5294652884f311e93bf6026807c9997125c6654d7b8bae3bf202dc05b1af547061d590e89dfb0ec477e5059a0b22fe28dec3ab206546ee18f8e9ea0d31754834519b811e02348cd4e01855a38020ebd0ed03ad46d632085d91de946ce7bb9060a35f326c2a48ca6a35b061c0e351ab863e0c621dac5d7076930e62eb855a97af0ec45eb8f6a8f23460467c87910c2e30e24a5c94f1866252a8d0c32104b63bdc0db80ce9c5717842cc86470cbe38ac3c387bca33b13bc275897496332c6427484e5126d2c6649c84f3162924ee49d8b1909de24e249dc4e909c624ea8c8c08d011e41725dac5d9076e2ed28c6c23f064211148c4c27b01d602927fec539040a3daa714c32b1c523a3a08ac2b1022a0b0a393c32b1ffa3a3a2a7c78b0e4e18642a7518781fe04da7c0c1db043928563258f8116e126964d28a148583186416051838eb61dfa8b7d00120c1125611f90f6802b0dec24a8014a2db1af419251698eb61d4a8b2ced720c1456622090b6a16303648308429216145360d5824e9e7b037c79e5147839614042914f238c963c8a89ec4ff097d44ee4bc811b1231187e30f86250979416e021905aa267196417451238baa447e29d85c897ff041c5ff4ce586523acc1ab822f19c91e1e1498786870b0e14210511b83f6357a2c5c63d0b163c9416d8224a22f07d476351158bb21572772cee5005d4436237913098270174609510b855e0b0a524ca4d18662922609c05f00c6304a38fc71f1f9d441e24b8eae9b1b03fc0cf8d8c9d8b011c76250f98c8e33e2879d0df00ae12c265ec33305660c12511d0f3144632f287ac5d70ac53cae0468f2aa1e7064465e50e7851a087a5efc46117bd43860d080e30d9941668dd91769e93147c07b85228c03180482c86029af732bc68481871a1d330e6538c9d195211840ed837707a23d2265eccc3030a32f2511c18b1af5287650e8a1f0b1e288a7f4cfe90c2528762cc859514390dc601e825106e220ea86ed16d019d1c8637c8720a1af471c0a881451ac5434e8698151028a3562869cc0d028e317a868c22b044e0b6479250c780660252861c4e711f543067288126a17b07cc12150bb88d6465269ec3df07c234f2859c1eb0af2089a38fc71f0535301e6038c23028a3502854c03300d9301e0a88147180d428e06080cd0911361e2328d86860f0acc1834cbb810a020c65d470f83ba092c3874fad833e3eb2850c19f213a3eb67d68132a13b04fc651509b83b6086a84ac7590d81419e025820f041217642ad504f81c6413a81ec1eb04493d7600680131eb93dfe1eb90669ac3174481e42d380be01841694d5f9ac218546af4d619ac21982777c2230411388e235841a897718ec31784ba8f1f06bc22a90a08e8311540d78e228603127c25e41e1860207843a08fb48f0f14ac3c3878f1efe1532628cc510b6d130677784c09d33016474c508d8d1a199a5d3c281174d3c163278f051e2142061bc80450d393d3e0d98f4e9fbb01747ee5077835a093a83ac45f234941c622991a482431b6c79d8120a0c311641be83c28da300d4368413b835a04ea82dc37707a212a41ca50558b861802825c0ed08ca10e4052903f803a106a81ec5350b913ff67fe8748a0770374037502f8a76306a785cf0b1f3d40a65fc9023a3763a3a810c3291f39407e23081db1e9140562e1841c9ffb1cdc7ce4feb823a1ec23f9c1310fe53fa6891866085cb019c31c862b05c93efe156861c9f733c741568d710c393e5e1598329059d3dfe70b81f5045e09d27b9c3212181306e2ea90c28e13076c38487de871f00ec1c7497d88a6306a186c13f061925ce4be89729773176c5dc4f6b8bae43723f2c1bb0fc9111619084449077035c41d4c0381aa300a5a4c5d91691380e32a868d1c053d960a19020867f0a4419f4f6380c247aa7afc05f1ec53c3e0ce8f0e9ea306848514f4d850e40fa7a5c05f24013d262b68f7301313cf61f2803900d9001638386b500d6001410d4135828a306c1ed81e9026a0044001909c988331047cf4f2f823a3e7a796c05707713cae07b8f8e9e47431c3304f1f855a3c6e08b91669c0338047474f199846365c6c491f51a813c1e1958d789dfb0224047844a9dcb39f474241118c5a18bc08842e785ce1baa762c0e7014d14de29b83a50ab53abe32d84bc9d53) (ReplayFast.packedGroup 6 0x328c0d881b50366325c8888cb1194a0cfc09d4273992a08e60ff8edd193107b6060801b03da07060e0807883db07b45e88c95037a05140b1823883db078c0f58c9f03da030464c81b10366325c18e8ca519460c0c76c8c9f19363284139824b13350cfe36d86e31ef61d9419f81d903c607ac64d8c9f04660924125914119410cfe11385650af232a4659845f07c20f220e5cc99036632940da8cb10362325c0e58225078e0b2465a8f5708c60a4437086c70e86037419f41cb993206cc65281b1192e07b40f58c9f063a0c0c44881cb1275276e8888f88838307fc0b2813d192a3dbc1648c9923a61b6c37086e90e8612fc6548f6f05b20b5416b82c903fe32640dc9111038207ac8a591a9078e159429d8cb5028216020e0c1b9192e329464f831d0606407483981c10a02276a7b7c1ff1932089481e81ed193e12fc0dd81b9194a325c18e83030312235276ec147195d050623080c11dba329c16481ff19323dbc65683fd02813dbe230837701c60f3c79283c5194a1d840db81bb03d2444409d8cb09d1b07fc64c8edd07fa32bc6538ca9195a474c77890708e470a8c65043c7844e15e46598ca9044a0b242b2819b195e0f7464a81390dc607a43b286b5078e2dac1e48007194e114c0388cad1da22f4238ecb6b194d08e65e8819b03c6326c01b8239194a06cc0db8c99192a444406d8fee847307ac64f81ed064e08e464c81b1192e0c74746423983d6327c1938bd103c6326c01b80db00d61adc391871d19423dbc659823919293bb6371876507910cfe19f8ca083df0b2481e8c9f0516021411281e3193607bc00d822b0bba066c0608eed00fa0f3465484611156038c65683fd08ed3bb65e88eed08c232a27b7c0cd018215e415182a70bfe452c19190629e4b066c1488461070b3d2c6178085068f003464f83cb0aca452a11cc347196a2f4406d8ca50336033402e8bad17563dbc1648f31193600dc1158225207a01ac2b2857f03b2327c35786b31e4a32a414491090e1a42bc22f8cab19620e140dc85b30472325a7b7cbd101b6066c7b78c9b006e48940354f6f97a2036c6528ca907c2489c0398cb10d5e06e436c8fcd192d09165e88ca506aa0a0c06d8f31193600dc38f82490496327c0f5822d048a32a42b285c3215e32aa1a3d03917a2036c7ea8c9703720d1c65884631ede0b247988c9b1dda48ae81e8085193d3dbe6528cb101b6066c7b78743067d489e06d819b01820f8422f86c305060a246508c9f22ff095c1514fd5868e066c5e880831952159c2308fd48d8f0414041819b0d8d0d1e06680c101922f44055828b05220a1464f8ca5194207ac8bf81b71932325464b8145068e326c01b8ff3225b0b2411243479e620d1c89652219002033a900c27f2442328286dc8012402329491390db193d48a60f5900f2079480614182912401489e13f828b2403328465a80f908d23fd25e2c3e10ad62f127f0c5651fc147fe81e8c9ea01f07fc078822723fe01e40b280f1201e01e28ffcc95009a329c2b281ff193232cc1648caf07ce051c65491d31de22daa8fbc45106f21042739c4530eea3ddc8d2414181e607fc64c819f1da201f4653801b06ee089c2b28141027107fe0ff8cb3100201948fb8e73195940e63048ca08e1732749008ca1195247fc0ff8cb3195e47dc6568ed1194e0ddc1ee856b050240e464d81db0e1507fe654922703fe3252913cca31db632827e8c1ab00be0b340058f791ec21c140078220801700240058fd0a447487c0e446fb8af232cc06180c1017a1bec5e880f3242630469028cac8df707740fa8ca90af232cc2b280d1018600dc1f0806f215e1abc3588cab0e1a304437d8ca10496440c10085b3235e18341bf8cad086a1072608c0f9195a00dc2b28c1119513cfe79f806ea44303e46569221244548967a08fc8a44732a407a8c9901e22f4407c8cad01a204d2910c4531951487e0a28c94a05709fc125871f20563ed290ec1ad1929486e5d68bab0052043490d863d1d0a195c114521b805215f47f88228a4331d6c7f8822d195215942bc83c907c232ca90bcca31eb2326a10dc01100263e2436f821a979701345e552158ec21d8c0f48f391f12003c10d521380ca03c4067521183420a0c3b4520f992e0bfc0c15109810a0a247bc4ffb85020a1c6508ffb193d404e8099108a41b1834659520ba3d6038c0318451010e482c65090b3236634147bc4fcb9f960722905d097224e038c2288caf1efe46cc3ba50b384fe0a041428c9f193a42cc65a5207878a15ac65951f38c1632828eac24b193d4026077911d17a247ac01b92029dcf07ac0f18273195a114c0318249240232640718ee70646402487fc35f194540260f58c9f010a07b40ec8029194a0c548f4828903061b148ea8c969dcf07ac0f1886f04e50fae64f8c9b194209cc12589a683ff47cc64e828101de018c76e8caf194e0ddc651815f20123b9c03f8c9b00620ff40ed8cad08a6039483883eb0eba1d8c64b8f7b0df63ce410c82c9059a32940ff836121fe327a8f9d207196a15e4113801b23e5481e9038ca123fe03bc03f83fd0c1632b2904c3fd00fd481e7d4836b86d6328a902c60d1941480e06f806ea403328c0778ed8a3ef1634077847323ee0ffc03f91ff82be328a8fbc04d23e73b9c65151eb87ae32ba8f4c1ab1929478623083c8a363))) (q (q (ReplayFast.packedGroup 6 0x2ec164841319450d261a48ca48af73f442bd8ca486171bec6508c95035a02c407e80bb06161bd47a38f610b1604f41668c99194a0d8c84746f580561bd22c5c6fb19420c2c64a81ad016203f47a38f61028a42741668bd10b16329237dcc95035a02c407e81ef0df62f440ff8c9910ca32d439f8c479dba3d1a39fc029010a021c64f8cab0e7e303e2e1824690cb07bc64a81ad195202c43e1c56d0ddd1cfe0888c97192a03f417f8311194a0b3409d873f06751bee0f78c95035a32a4058802b0dde15b465a86fb0deb02140438c9f0dea32aa37dcc95016206b407e91211e8d1bbe85c8f5d079504460b681110601127e6548c9501fa007c01280bb01a2072c0678cad08ce119465887c31955104e1af834e881f0c4464f4239992a08e48908bd086a30b241144349a112328a185c01f004a02ec06881cb0573033c2348cac848700a411340b181620c2c19f82b904862eb45d58291051232d464f85c11d090c2e05880290449090e0588029044a02c41218cb505220cfa121c0b101fa00a4121846908de11b46568ca9196232ac1858229059247ac64a813b1de24182185c243195211b4655837d08de32c42348cad016202e407e802b0032007c0128bad175615942bc8cb307b20f143ae86e906160bfc15e8c0f0166043c64b430b848615942368cab08de32c465480fd005202ec1238c9f051232941a8829d85921f0c64a42438162007c01280290176033c1218247193e0a2465282270df6485a121c025003e02c4015801900522eb45d582bd093e089c059c57d1d5102c664e8287193e0a3465280b1062200ac012801f00320af462340b1993a0a0465080bb004a02c41468ca5003e033c1438c9f051e32d40148bad1756091c12185c1053a39b41a440b1803e32746a68cad050232841468ca5051e32d405580fd017611bc65880b106a23d3c1a682c919320d4c1af850f21423252058c28f196a11b46558ca906fa11bc658801f1a9a32b41438c9f050232841468ca5017202cc05880fd0056006401282ff057a0c441858c9709c2303c37586ef1eee1dbc209840f0b66329c4328c9b03b61a6401b8bd1212e47ac9034d4d851e32d405d84691ff534fe2d58a1d19650ade15b8d3f1a991fb60d586b300be072c8848c9f0d5e1d6c00480110ed20a341418c9d19423c945e887ed22953c960f5914b207a15e48074ed98356051474b9225039607b40364e978356001c00180370266326c37187a70eca1fb62b287a119511dee8f48ca486831ac484483f7194a32a4653828d06ee24ec64f81df068203f449d8c9f21123294357870d0176424c1248fb50466483a3afc08f08d611cc05d92130801162e0788fc280ff03e405d806510023e3c65a9097194e3db464d807f193a076c654858b013101fe07c83fd00fe21bc8d882eb194517de06d815100d9162e7ba8b08866b0cd40d781a3194a32642bdd0ff1f510cd61ed81cb08c2018c14580850ed21abc19a857b0ada32743d38ed88af70214145846100c6072c3af433580c6072c36687651fc108de15182490bba10fc2298bad175611ac3e28cab1fca1d743b18f7b0ed61dec74b857b1e4a327c14585b50f8e1a842fb823705fe0cd40ba8ca5192e1fb42c54f2588d632ac7f287650d720f6c0e582571db3424464d4e97a296089c4f3cc9f03b222461458e968f8b15943e28c9d04560a9c1518323238e17642d582ed19451f162b2856d20be32d2385c0f308ce01941f3c0bb24410ed67a583c284e702ec1429213194107b61f78cae8397037c07181ec817702ec6544141879e419205dcc95195e02ec6568453028232740e58c990e1606c40d98bd1192e329406f87c4839702ec65683d708a6038c28a814703961b8c3bb878308f213c426640bb91222f440ff8c99195e02ec3718c950397051c0a08c9d23a6072c13940bb8eca0ed405d8cb311222f440a08c9d079a0fe46548ca70ad62daa1dac89117a2030403e801d00321b2405d8cb31da246bc65380c9018a428c1da89e707ce32ba05dc89117a207fc64c8141193a2eb45d589db19420a0407080ba93b70ff406680c1054642142468fb7214502ee4488bd107fa030405d87df827a01fa05dc141193a3b646588e8d0176020c0048c97036e325465289db059a1f7a76ccc950372325c0dd8ca5028232741668fab0fbf1b7c3ef4e8d88be32a23efcca5028232744488bd11eda1f7c64d40bb82823274030819b017607a464a889117a207fc64c8141193a276c88881b71ec632924edc19b1f11224665489db194a06dc64b80830366326406d81bb196232548888891028232740cd845f042e10dc8f181e919420a1c35a8c9f1f9e24ec64d49db992a44840a08c9d059a066c09c86e11e72050464e82cd033647d43ef8f3701ba326c64f8ca11277095c84948918366487c64c46c7886a12221e3c6af063b44840394273859a32920f7c0e101ba07b664c81ff17a1072e0cd81b713b632520e0c0dd1f9d050664a81ed196a05045e8831d224207bc0e54141995209cc0a08f6f059207fc64c81ed196a32540e0900f19420384792833f9fe232920e0c0c1003607020a0cf6f059207b465a8c95018232a40a08565044e006c746807c863b32540cd8bd12242072c06d8caf227207a435a807306070f7c65441ed992a07b411283c7059209cc5e881451932) (ReplayFast.packedGroup 6 0xf143b18f39048a32740798e9d194245fc3b38c9e848b09cc4218ca908c2006c6598243195a3b4465383d306ee0f143b280f300c607fc64c914b193e0a2c68286cd03de32843d38227048a2d24151427380361774400806500161614139804b03c600bc29e847684e7177400d85851966090c6568ed11b8609149149038848b006c6598243195a3b448d78c9b1952118465383d306ee0f143ae8f7b01e6200405d8c9f07d607747fa846519560a8c12488908487006c122407f8486060a00dcca900fe3284859801b195a072c0ff8c99192a32bc006c453033e051c1eb8273001a22aa139c14707ae0c7203fc80104e601fc65a4273803632b40ff8c9901760cec654920b195501fe84b8ca701e2200413987df1952006c6568caf07c6115c0e581ff193232540cf920b06ee0ed403f84be84e7425c00d8cad03fe32646548475241632c43af8caa80ff32ac23582728037006c03f8ca0803742cc0f7858d000a32d41fe8c9503fe326407987df0e1632c4231819f19523b8c00d804d1e96329c5848377193a0f2c2b2835107090cee2369212863b067c1da430b88a60f3c81b42e39952327414080630396113c3058cb508da11bc6558cb1010e0df48f582e2860732d42368cab08de32c48f5837d010e018c0e5844f03d6327c13f82e3a43a3d4a122c6071965087e05d821f1fe9090e17f833a843f08ac07a8c9901f232b410dcca305920b5c64a8ed91949043e64a81ab185102ae29a8560800b02ac6578cb31952159412180f317a2043c65084691946086c1718c9d050232640f78151060601cc0028ba70d5e1be405b8e8d1eaa0914658821f06a60d541648bf519490b8e2bc8602848732bc6598ca3021e32841218bd1043632640a8835d08d20f9a122c5110391090e38584be845b15e4013421b995e03dc0f78469045a091464f86af0e1a090c10d8c9c848b07fc5e883030639090e05d8f550ece3cdc2b28c95059a32941b085ff0b663d32116c1ff17a202ec795802319524484039900120c232ac5b385c30aca350c38e421b8176019c2bc8ff90f4e17fc64f8c9b0b66440a087ccb308d22eb45d580f90156043c109c489194603e4842836d0bb60a8a087c579193a01fc5e88565079a0fdc6578ca70072328c76d9089193232942fb828d0d5e0d047aa909b193502ae234860280e3448464a880103de32840e58cad017632a41f080ad015202ac0388cb1200e019c64e856b043648541e24071a242325465483e1015a01c408783c900ce15ac64e407187c21d843b281e90d72085c001807082770dac64c410f817603440e58cad10023e3c65a80cf19521194087837d195504463ad9060821f0f84880410d834644fa059c0f91f1d02c664c8bd1028a02c40598ca1069202b405c8067193a328c05f8bab059a421c64d82a304d21f6a058c8010176401c05840b3828a02b405b8067193a1ea45e48023059232940398bf50d6a0d4c37c92230a0a2d52058cc9917a232840a280ad016e113c0588c9d016632941aa810d0592043c2828fad039232bc30180030dee15e43598ca91a7a17da087c44f0176140a086cca506aa2f440a280ad017209147988cb3193615e438f822d23a902ce64c8bd1016232745aa844f017611ec82f857f195211646558e95097902c60a280ad016e02e43d48bc9059232945fa835316aa1414911905f0df21594002400b8176009400f802b1952044464b800b089e117c22c8453196232ac656841b08f6146a005c111192e325405880fd003e009405d800b1962043465a86f508de033c0598cad223a40340798c9919422f440a28212816702cc0878c98816732a40598c9d23d6009400f810d196a002c658910d194207fc5e88ba70aca417a087c10d196a1bd40058cb10276325405880fd033e311a086c00b196204ec0888c971952325405880fd0032007c01280bb021a32848068cad021e32640cf813517a2484c078846b00f232ac09e80871e8d043e0058cb1021a328464a80b3193a04ec0588ca90ada15ea086cca9016632742b6800b196204ec64a80b1003e0094377819f193207fc8028bd11cd232b2059c00b1962044464b810f021a325405880fd00522eb45d5813b048632d405986f504520b247b081ab24363292121c2e31952325407e802906162f441ed82430aca0f243b081e9044a0b248c5833e8617044464b810f0056006400f802500522eb45d58225044e39942ba900f23e50b8e0058cb10276325400f8025017632b480284671932033c0cf80f317a205146548c95016203f47a386c3010e0f546558ecb194d04ee00f8025017603440e580cf08ce32b2005c02900163274896800b193a0b8c64a81ad1952044464b810f021a02c407e8029175a2eac09d86e30eca0c2c7b08085010e003464f8cab07960c442b28c2b0452171416e863c861700a420942e380163274014830b05c6104e24f83478aca089a171cca5068e32a407e8c95061604ec3718765001632740d68111192e043405880291ec200341e5856505c608a21a3cca901fa3254185813b0dc61d947b3800b193a06b402f80b108263d8488483468827044464b810f175a2eac8688565093d0c2e0058c9d059213dc0888c97021e00a45e382288017325400582cd08263292005cca9061632d42b68c95035a02c407e849f00163d82209c6fb1942)) (q (ReplayFast.packedGroup 6 0x17400580bb195a447407c8c9919423f349078f50839732540d5801b17a2017401380d10ed21abc05f80bd00162eb45d58473018e03ec65182d505b204ec64d8175a01232a209dc1e32025031e013801b17a203d40634111992a32940d5802701a2006c5e8823923e9043e12b82a0804f009c654409980720f94901406f833e3262013c027016e043a013c027193a0264656811100de0a0400d8bd103de2d145b241118ada15ac0028cb4821f0264656806f004e3274140801b17a207bc64a810f0aca044465a80050b1a20041f0827308be32c409d8ca520da47ec5e7413b859a439c3838f5503d21abc8c58003207504460378027193a0a040f78110821f01bc0138c9d050207bc0878cb5022311843e1410f813232b40378027193a0a0400d8bd103de00142b583e11df232ac5b38c9f0ece3d541e3409980de009c64e828100362f440f780bb1cd20b8c1ed8453196a2d942b2810f193e02340678c9502221f6404c410f804e327400d8bd100de0a0422981ef07b62d942b28e69196a043c64a8111835a417c658410f804e3274042845300362f441ed806f050207bc04cc05d1fed009e03380bb004e32b47b48cab1952009c65680670176026465884672441026600d8bd1168a11640438027195a019c03781ef00362f4404c8005196a0a1490e869b1fba159401b87a719350266037801b17a202ec40080cf08d232d42b38285243a3be2013c06f0526009c9028cb2804f01bc01380718af22c7a013cca900de0a4c05d91f3044e0c0c013406f994201bc0388cb3175a2eac65480990222001465a82a704260fdc653837700362f441fb8ca7007232bc1e68461078a1d9435c810e82230264654806f017632b409d8cab02ea327c0468ff5193a08dc64a801b17a20444350828d043504460cf81ab022105d6654806f195a0a9c0ba8c9d039632520bac2a7045e32a4037801b17a232b409d8cab1fca1d743b5809900e232cc05d8067087e43741168ff50b9e43dc65a808b051616d43e38c970d4205d4431413b995a04ec15342378176201c7fc413b813202ec0478ff5193a32a4037813b196a32540e59055193d072e229801b17a2072c02e8ca306be32943bd82cd22121c144f4413b851e04ea10dd0ff194904ee00d8bd10396361a063c21b193102660378ca900362f445d68bab018e32b404c82a3054e11b46558fe50eca1ae40ff8037193609a409d40999952006c5e880c7195a2eb45d58cb5013232ac2358cb1066a327c8cc82a702770db46514099889e32a4037801b17a2031c65683db039642b434a8cb5013232740388cb3081608dc23840c780e201bc22780cb018e32cc00d8bd101762eb40029085200e119465a82a3196232ac191813b007200dc6538c9b07ee155c1348c3b0b6104ee1249085027632741218c9b1276327c2da879c8487468c1f9824282770df4842801b17a20f2c3ae87611ef607a412e82c9243a32547e4813a84bb089481e89e684870df41248bad2346076c80f870304020f347bd85450b622244645825d193d07fe1ed9202822307fc652406f854e01bc151410f8bee04ea037cca904860f34038810f193a044465681cb04921594659801b17a215b422987c5196a0a7464f8b6704ae32ac64d803722de01ba14eccb10396006c5e8805d010a0a1c0ef90ff194a06bc2fe86cb0b66409a121c071021e32740888cad04921594659801b17a216b42a28ca90ada0f6c65a821f1936095c30185fd08da417210fc1db006e480c10086ff0d6d04460028cb50ada32a2087c5650f4e452c115810f195a4214151832304f6176478b8d3e821f15940388cb32296327c0878cb51952006c5e883350f8a32c2087c2a3054e0c8c8e385d50bf901c600d8bd1100201c42b2810f193a087c3d38243193600dc654856707c232d4037846d0d5e0444655410f80e215ac65440b39f0200dc79f4071994602cc7e1801b17a2019c64e8071194a0a3408740b3816632d440080bb05720a7464e42b9857202cc400858d01763fd42278ca91c360c74656846508ce436c6558cb100362f4404383e1243a01c434d431d80362f441f0880100162eb45d581cb063a326c79881e30cb2404c653830b00721d9435c92028573200400d8bd10572327410f87a71936090c654831d80362f441f08037089e31ca15cc0b3196a200405d829d819e0a3c00d8bd1089e090c654827387c22d92121c01b00e22f42059c8010176033c05d8801016632b400d8bd108da32ac6548fe50eca1ae43b18f391eee021c2378cb1089e0fc40e58243193a480c00d8bd1000600dc64d829d1e61090e00d8bd1017630545e28073194a0b2490f834f03ff0d8c64c401b84e6159418e801b03fe328200dc31d048632d4400806501760ae400d920c84e7006c65982731952006c659833f193a15ac1218cb51002019405d81ff1942183415c41ff9952090c65a801b196620040ff8c9900ca02ec059833b054e32b40678cab06a6072c22983d908de0df465883c50346143c3b08f770df21dd40e48479027a449c0268078867f32a41218cb5003632cc40080650176089c18e80cf08d232b4773860d0e450c7600d8cb304e703c40798c10848b012c7e04243803632cc12185671951090e1218cad1da232bc12282731986326a139c243195a32a4230801b19663b4465383d306ee) (ReplayFast.packedGroup 6 0x26e22fecc8f1d4517d647184f31401173e4c484f317150f9e23183e686a30d4478a45c5823a22ea2d6c5ad126e046c43e45ad823a045c45b45918ca612f2146c28d051237f22c5cf0b23cd15fe0c28e8e8af70cac3e4457589e626422b0c8bd148514fe183830504ee1b7c3b3453d8246049401743d9833a0f62006c0e3001914460a391d289f7067c7e4449f8c86332a246c45923c911ee21291f688e303e41a041cf8d22073a0a0c45302810a7e07c829e889f034c854443f88da415221bc14320ed105e2e8907a8827020465d440f892e43ca1fac0ed22b10fce3218c8687d703fc7b243e789f6093a1f2c0e9216d0f8607480a487b7015478943d981aa46b21e9c24d218d0f26029837f087a0eea1e3c4650d8d0f162e18efa876b0f4c8ec43858c5a2e82189c5d708fe0ea422342798bb60c4c13c82bc86db17745d9436b8a663e442c04365a24a19821b1c5331ed50d863a78e2c86bf176c864435d892e12e21a8cfa51d1d0d26098838b19b21edc7dc87b4868f2e7c0b98996868311a4246433f8a7614fc123433b8c06171a19ac7a30c1d0c760428f8a860717d45fe42e39e1a0b3a055c5d101550b7601f8395212a025a16dc1fb0f163c74160854c85b3149c30a8d0b0b91055602f805d02a90b361779152826b114c09a42b9833e071a14ec14d209d0a3e0a6904284e7045c08d8944845715e41154269875243d212ec5910c923e0a12bcd2b1a46340c6008d0f1792345a007c45d001d091634891848487178470b423984ae091211bc45f0a1a0f0c8c184cc845b0ca41998b268437040436842198b721cec1824213820e06c40be41ef81d207b602780a483d7173413d846d232d002e2cb800a83ab175411f832104f5072e29985a31b9905d60df8117188104ee33c91468267191c509411189e62552087c02b003a049a07dc0fb12e2045c54d40fb8232046c48840c7811e11ac89740bba1ae2c1a05ac2ab1e3502c631690c4815f17746b0407f997a3e5411a86ed02f101ce2ea912304ea17748ba40718baa08fc2e6406f81da028a018c6430d01009e083817c8037038c841400f86f24462005c8110fe100260758364800b105c2e990a480030014164800f193a32540008027240247fa002cc9500362f440048c99028a000401380d1001600c465080fb050a09fc1418cb5193e3294654800507c201cc89a86af205a325a018c001192a009c0189201193d00c60378ca5001e327464a801b17a2002464c8145004e034400581eb226a325c7f98031006e326c12b820880df009c07c8cad001e327464a801b17a2002464c8145000202e405a80d105223a5c65a806b0d5e1fb48f7400f9946325400d8bd1001232640a2802701a2003c64d803700020a34652828119420d7c1438c9f001601bc1648ff300e101be0b182f2801f00041468ca5050232841af8287021e327a004c001004e03d46508283194a09fc64f8285196a0a0464e80b900362f4400492190d5d002601380f5194232a40008283194a0a0464e9009242d00060008ca9192a009c00d845308c2117c656911d196a02c46584001800232740048c9500362f44007813d028a328c64c82d72069003e64a80c700de031c05786af0eb61c3464a81a5192e00240008c9d00fe003c65080270016447405d82db05ba32a40888c9b026644d464f4133804e440c2d9860b1f1a32d2088c027223a02fc05e800b175a2eac0f1813b194e0d1c18540bb804e031c05786af0e1a32540d28c970012000464e807f001e3284068801b17a2002c05d9135193e485c0ee902a818f00240008c9d00fe325401380d100362f4402e8f5b000600dc7af8c9b05923cc203fc00b010a020c64f8071a26a325a000c01b17a244840048c95004e034400d8bd100fe0d4c00086b5018e1be464c819f1f0e13bc0e44001804e034400d8bd100d602bc0008070818f0d84651407f8012325405d807f00e206940d68c97196202bc3578f5517ea0b241a68f37081d02be0138c95033e326488e80d100362f440f6807280e301c46508c95003610dc5e8407f992a009c068801b17a2021404180af193e325c0ea8f4280e3002464a802701a2006c5e880f51932067c7a18ca305920d7c007808501063f1a007cc95004e03d464c819f01a2006c5e8805d07e9002601380d100362f4402e8c95194a06ac0388f790e0a3d9c0048c9d059a01fc007918a8013002400d8bd1018e00dc8ef40c78012325465281ab00362f4402e802701a201c43b486af1eb6487c64c8f310266326a03fc2cd043101c60048c95194a01c464e82cd104101c69158009992a32940d5802701a202fc00d8bd100160b240888c9d039602140438009193e32ac0f58071194e3a6464d80c7223a32640a2807e818f002c0428c9f03d6021c6558027017e3a6464d80090592325400d8473018e03ec09986af0db2462a099c175004d01fe0998f411f9d01c60e5800900020b2464a81ab004e034400d8bd100e2328407c80f5195a32641f28145229201b2038c1cb0106325c0428c9f00120b2464a81ab004e006c5e8800b017601c488e8c99028a04cc370874300fd01c6038875b0426452a038c01b17a21abc8538cb300e2452a0e5c2c9192a06ac01380d100362f4402e87691ef21abc7b381ef0396026465342139952159418541ef992a009c068801b17a2))))) (q (q (q (ReplayFast.packedGroup 6 0x71c0708cdb04b2099466a81dd199105d608981630cf205c63ee916b17c104be09e817104ee3d9c0f486f7025e05d40ae8be704c609bc62a81dd187d05d6000826304de34640ee8d12825f04bc0b881a5020a017c041813d02f20574687817501c2071a0bccbe7209609bc1fa8c89187e420463d4175810605b402d904b04de0fd469b8d13210234ba097c12f02ba00041358d22825f2f9c1358c5e8123146405c8029027a1414124812f0122061c0ce83d9183a1bdc01d80331ece09dc0b8cd0302ba305a048c519027a351c13b86db03d21ba435e8f3b0d6a02440ae8c310f3e113c21183cd028a37141ea8dc6828b3bfc8e540919a8e0694082809102da04f402d8d0f02f213945fd412f827a051205cc02906420c8c1ae851921be04bc05c815d1b2a40cc86f835d0a3202e40ae83f519c6437c0ae835d0a3204f428281459ac609dc7b386f707b236fa08cc333123d043e069915a817305a424b8591220e0bd2014c321064619e412481450232103c86f9033024e302c0878029004a041c05c8d4102e20fd412b8cc1032a35fa0b8c05f2066103c28f85251b46140427f917b1fbe0d3489880d101de33046cb8d8f18460a0c0d58033033636848ca84230d4a114c6cf40b98232437c2078127004a00a40878c0b092e05c40a28321064619e40ba82570a3e13dc28084ff226245ec1a680ef017216348f882290b2247342ee865b0d0a0bdc5858e5e8453437c20781270052125c2c891cd0cb60bdc1148e7518da39ac73d8e0f1cd238fa05cc3230492051408c90df181605d433c8171081e049c12b851f09fe14047ef8321069a069c014810f004a45ec0779131021240cc24b85050cfe1e5405c83f10b5a42d48ca84231e5235a419f800b18263a247558e5919f6324c758828300661f5219fc3210ce6127c19f912287e3457c30140b981a219cc33f840b01723e3483586030b82127a05cc0b919ee33ec3068cda817313f405c8c590b8a10a43cf86c10eee11e41f885ed1d61171674382831ca916b67298ea70c163a9227ec1a70b5a114427e41a7834e06946b344fd9aea323475681a508ba13f22d6c4fd191a317c3068c9289fb020c02e80331ef2066c7b38d751d0e39547b8832f0e35095e767835c82eb19e4819852507ea125c2c891cd0cb60bdc8a8416181f6230408e88a082330c8425f850106460d3419084bf0a0205fc27f812902e20514191867d0ce619e433f824902ea14940b080d101de03a407a887304ae04641958351022e17121a8c4e914fd046608c85ad1139095e6848d031a4634e46008001034e017c1418033033634dc12b86a508a634ca12bc42308664654697419b88521bb20bac32102fe04a4767805b011209ac0768175019d063e6bf8d411b42363c6d3813f0c0905d6094806500ce1fa412b4119822e04645384171828a141419083230ce619e41a881710e16148c0bb819b036612ec7748175022e0d740948ac71a1234ac6818d3b16320ca40b98f710f0a13f20bac8cb117205cc6cb88a918121394464417186a2051419083230cf214040bf818f0a4a1c8c0b8817509d2232a0bac1bf022e2cfc0b98d090252125c2588ecd180d05c63918679031e1494190850102fe0d440a283231afe020c0b9817102de2cfc46581171a1e3e7c094872d092e12c43558ecb07ea351c0ab8dcb198e034c39781750ec63d8416483290f391c8e190872302891e761a58dc08ec70a0c1a68dc08e5f11646e3418f864214041a88145064619f4339867f02c203a40c7872389d22c6a376c4510d49063e280834d02fe063c2fec4e9167d063e2fe81290dda00040c78d088bfb06f424b90df022617f46cb81730e7616445cf45fd865213a48838af086a30514139c4e9155505161908323028a246c483890904e624641a8856fa3a204a21a8c91121be1c8a139c67906a105de7a481d10a45051625f850106460c841a68321097e14040bf84f70cf20c8c3ce87630a0a1e8c2928273092e12c420790df1d9a044c6058127004a05147cf87250e5e3c7475e8f850f821d2478a81770b2225320bbc32b17f23a8c7478c710ade359a0a2c931028a37046bf81771a8d05162fe8c71028a359a2fec355200e434a139c12904e62c64094871d065617f4695875f029643b463887c381e64822139cdc11a1e2c6419582728f470c8425f850109ee19cc33e83230f3a19fc0de851902c203d43d18b190e3a3a3c19587471d0e391475e860b0d151e8e0de849721be044c2c891cd0cb61e8c17b891d12620cbc72f47a3855a38046c0894c82ef0cbc0bb479d930e24fc15684e512f6437c08982c30e5e1f048e686450ca6198c4cb4763910a21f4445879d23a21d8a3cec87f11120d461a8857b0ef706f46f94767910a1d8e27288828ebf261427289788bfb2c6432386630f6e3c747cf85fd0af6135c07d473f89d22e2239dc3590e921d2c78e87b921951c8e272890e8e3b251c27289448e1719f433986790cfe3d2429181b102c11c1e279889e8dff13cc55046fb8df644ec08c8117153d1bee4638889023a229237ac193031a1c9a377ca6d1f2a2992376c117114d1b7e0c483588da3479c7d78ea28d971b2c1958fb11d351b2e5998f9f15051b1e19483068d870cac194892e8d6f13bc50c46a191d613bc50d469b940a13cc473469589e623922ffc8d109e6) (q (ReplayFast.packedGroup 6 0x1a4014818f163209c47cf87251f0a3a8c4e581730451063e0c7825f04e329a4274890484bf129c37a8924845313944924177a20e097c0bb8679059a08a40348029064609c425f84f705ee3a3c0c984a711b90bde3a487471e3a1cdc75e91e70d961d7c16bc173170e0474554427386b23e947d0427184e2097c2748b89023a2aaa12fc25f04c909c64c384e512f5097e034822902ee12fc12f8679059a0cac138827309ee162c4da916b152909ce166826284e313dc613826391d213cc503425f845201a40bb84bf0cf20b3427b81bd03670cac70083590e8e3af4790829a82ef00a412f910702ee06cc445897b0992265a0d9c4f30e7d05de01480690452097c88381b30df605dc27b832b1e421f4c3a78e8f029a064c3b34177864619e40bb41b3845201a4191802904be441c33c826309ee05de2918177036612ec626426384e60a6c13184c904e2243a14dcaa909d22462139c58b04e6231c279888884e7162c70081bf0ebd09c619581bf09d22aa48118f2084bf474412f826484df09cc48d426584ca09ae27984e5130d09965c484e912f5097e014822904be01a2131c70710f1097e12f889309e621da12fc12921da097c4ff84e911b9097e12f84f311a1097e33c811b1c0206f40a881470a4a1f0c5f440b98a3e02e42914259837e33f45f642578b32208a114c321039b441c58c4175920e13a453940fd802e007c03280fc80d30734191832102ea474486f811300d2095c1148259128e139c4a18f291ad225042ce894884b313a427a8b2b1e5235a4591859d166d095e498823389d22c12114c2ad00d231dc55d8b3d0266110a0e6c32303830d4448441a7969237620bcc321163105d619181718e3a13cc2748b2c82b705e437b413b89d22b0a041c65d05e901a64a684e9167900a61908323005204ec04180690cb6019c25e834d0c763eea034c029027619e4034851f0a4a13fc0e68083220e19fc7ef80cf018e1124417412fa1be2c62041c0290cf201a429281bd0a3e13dc190813b02fe04f41918249069604bc5f1815b02be437c0b8808302ea34246008d031a7209dc0f4897d1a6505d60ba9059031f298c48e811d156905d653c893f023a2c5a041c4f702ea020c0c783291b2e3a1c6b38c7104ee07a44be8e8281070cac7478d971d0e359c63887490e8e020c08081a701be1cdc75e868b0d12115c30b8f4705160c120c7ca6b125e047457441759a1234ac08c832b065205cc578417182fe05d40b8818f15861394560418f8666365c7438d2b18e200d406f83330566414c782417596061394582412f8cf204ec1a58525037a147c27b817f025e063c4988ab114da292c58682ab0c9605d43e4418f831e065655b84e91239063e82c8a79164224fc1558c350c96459c0898194825f06f4097818f065230d46cb9029068d063e097818f033b2bc40cdc4e9125d065608e90df2385063e2bd832b125a2bbc0b98d96825f04bc5658ac9123e299432387c9055a05d68b38113023a437c733412f825e056c86f817106661ab45998d2a82e32cfc2728b34825f365472f8119066605cc59f40918232400a034c321005204ec0bf80691b2a024412c8321005204ec0bf826b082601a46c580f904ca0c8c1248171059204bc6a08cc11b0600f40ee813d0a0a35fc89e834d033e307406a8d970272016c14486db02ba30bc7bd86bd18463c6411a879f1fea10340478da082e30c84014813b02fe01a4048826b198209946c1803d01f204f428283230cf209241a58d97025e148c6bf84ff0342307406a805b02ba3c6403390dc825f0c8c05c40fd825a059a048c321005204ec0bf80690122350433c82c91b1e04f428283230cfa19cc1248d95025e03f40b88c2301ba1c7c6c1827104be05d46608d8b035604e436d86bd0f3e13d41e9417593a63c244d94171827a057c0ae8d7f1a12038407f8fac825f0a0c1408d9705ae362207ec321005204ec0bf8069012235041648679049203f4611815f02ba148c6bf8e931a1242ac6cb8cc120961f940c740fd864200a409d817f00d202446a082c91b1e04f419180dd01fa365c16b8d890f5235fc7a18bef035a369207ec321005204ec0bf8069064603f2048c029064204ec0bf80691b1e1414191834b1b2e365404880fd9d2602e65f784be81230924141813d012235fc0ad815f1a12350461184831e824532048c1a1017101a625f809100d2338c014851900d219e40b881688173038414d8721039101a60488519010602e4014813d025e01740ba8069198e343c825826304de09ac8e783f51b9636cc6d58db701fa37140ee8037221e0702034c50500520244097813d033a036c0348cb904ee1b847b381e91e721bdc35a81c9032a336c1328fcf19910656190832303820d546648ce704be3d641a58cd52116334a034c519005204bc034850109fe058c05c8089239e03b400f80ce82f33d9c13b417580d2044c0b141198d8604644a7412f81221464014813d0a0a04bc0ca817503d209dc0bc419580521464048813d0dee3d9c13b8679182e05c465c41758a0a00a428c8091025e04f40ba81799a8e06740c281c701c232e41358d5882eb1c4c08980910a321404014813d0a0a19e40d2816302ea05c40b6832106460924663805b038e038466d825919aa08cc1a68ce682eb0694089816d027a14140ba8cc700b6) (ReplayFast.packedGroup 6 0x20fc294801f1032005c0e884812391007e05f82a701061f9c41280650fc60b7c86987ab0e9211cc3c590cf0801005e73b882b104a02fc15382e5107e020c3f3858d0192019400f80170042206c10782ef108a11140c181d10ffa0294093811704b2016a177c0650bbe14c43d2860f08e610041c584270f350b960b3802305ca209c2d3884685cb059c4238e7700ca10141d48407017e032c876848a85bf2094032829721a621b20b3c0bb0cba0bf4041c1670176020c177884702f3210425f84f718ea21220b3ce77010619640b385a3236d059e41f80bb01060bbc42381670cb2019c2cc88491d863b042f0853b1089059e0418067064e44cc31d8eae82570aac0bc40838176020c095884723a220ca095c4f30ff903f6054806c817739dc17280bb025603f43fb87ef206647c48de838b0fe61fd207ec0fd220e0b7c07e834f00ca39dc0b48167022601948de9033239a47c425f838b0c8a2fbc203858d08860aac42d813110b90d3e73b91bd206647c4428838b0262214a16fc06502d2059c1728855037a044c41285cd10ea319c42f412b81760b94412812b0226019c0b387f7097e47ec27b87f906da1fd42ca8c27064e0cbc16f87ea82570b9405d84a1025603f43fb412b897e13dc8fd84a101fa019c00f801702561fe46948d1506da1fd42b6856b176502ee03280bb019202fc82042e580ce0d3c1c282e50c7e393a1a7ce771092207c412866b0b4a03241a780cb0c0602fc15383cd065e019c0328e371cc6396c6328e05052a0a645ef46058196019c32890988b9b019c55e8e4e8b8f177c307436d80ce2f3c63e858d06d91716294858f0a950c6611f90d906320ad45fa45878c7218bc31a863b2326161a0b3c06502cd170685e85cc8b73169c1d586670cee43a2209c4130c1d078e29c81e30ab916464d289bc84af095c40a89ea877b0ef41dc85d723f901f60f1804b0972089403e80bd23ae01942cd4397886600fc1e78377061645a41cb41398b2204e22dbceed1f110436287810c8b5b3bc4288459b8cb612f48fd86330c7615f22c5c49b096915f667a8ee4873312a4021839889731e9c2c581e3097215e42be906689733cc402587a703c612e4107458b83c6089c02581e300ca0fec400859b0b5a162c8bc857d23ae39b4319915e8b5b078c438820e8b37078c1fd80651d72457a2c8c4611dd9162e025900a8af7374c6e4856d1b61092e33087b70f320d9412585b88a631e2c3cc9181085614c2236c07108da306a29fc293238913f62768d0689c7077c1438234899f05247f644bb864208fc81244b98b4621c2241c46d202904660468eea821b1144071810d206102460488119127d11d62a085430a79104e21285b6881b0c7c18a43f19d6e3afc63f43e79c3227121eac4f509e2254a18bc34b057a0c5a1a8cef104ed052e01a80db029601aa1a6c08504fe3de21a3ccd118650cd62398334867f11b48ca42f78b3645f2171cd6d0c6e3daa16bc3a90b5d0a6e06b8f46832b0b8c1ac417394fe24240b98a6c805306542748029032a06762778a0a832b237c01484e311c105e6325844282ef337c7cf414d95662c42097c5a323f903ee195827281730ea405540699d96171a014c505005201a405c8195025e0ca40bb811321be05e40ce829b067e1cdc18380fb029a129c4b8414d86520cfc39b830702023c745b880410566129c0a684d720b1053633c81bd029a148c08f84f70d9e3c1436c830c8537044c86f81790536129c4bd429b8226437c0ce811d141106760ce81b38dfe246a0cec3290a0a0cfc39b830701f6129c48740fb8566192c7878173030a03ec714905907ce45520bcc11321be19e414d8179172604744cb41798df604f40bc872720b20b5c26b898482f30ca41598505037a148c27b8bf9237e3c143e680e1033e0c3439b8f67060e1bdc16b81c682ef0654034812f06520acc190802902ee02e40bc829b05861c9478e8ebd0e623e143a48eb3060e2f6c1a3864f1c021a1c5fc8e911f66118c14581471d1505e60ca8069025e19e401480b902f20bdc137819d037a11d40d9419d8c960ca4159852309ee479c0d98f05028e16540ce433f8cf21d243e683590ef6479a17bc64b06523c8c33081bd0f6e1ed429187371d7a13dc18391e7123605cc555419d85661f343e787370e660b3c29f82d082f3192c19482b31fce0b0c22187251e3a1cc47c287491b3a0d640a385950a7d04be0ca83210cf205dc05c8069025e06740bc818f092e12e427b832f1e42309c3e68f1d0b3e166417b91bd197e29d217bc7b114dd06765908a7718ce1ec40de87250a463af4719412f8642044c097419580d205dc1908029017206740ca42cd89d22ada0cec19d059a13dc13882f70b1624b42748aee85ef09c408990df067e047417b8ae7030a1b42166c6790a4606f4166811321be09c417b833f894e249217bc11d15c205cc39342cd9c0209c205cc1770172067405c8069059a271415988eb142605cc81087391e060b0c797811321be2822166c0b90642063e58d84e9127d02e61918679031e13dc05c425f95c613cc4944229939213cc469418f8ca6473419080690cba00a4282818f065e2fe43279059237e1f34070873704520acc7ca8f051e1e051c13b86e31ece1e0c37b84cf09e6071a114cbf90f9a3c744eb88d51fd626c20c7c32102ee))) (q (q (ReplayFast.packedGroup 6 0x20048de8497081e01e42588533074a0ce2010c0210097165434a8a028043075c2c686590a6605e408880770ba21564010804b080901de088817903ae14cc32c88010b1a01dc18081a680ef078c8724021822201dc01041118b3e04420bcc1d7100216348fe8dc30ce205e40e5839f063214cc32c86411002163423e822310690bb646789ef09ea23720bcc1d70b1a47f42eb859f02f100860eb802100f246f4010807d8b2a285c2758a0280f3167c3d9402183ae008417683408097012c03c807d1f1a160a176c5330cb220042c6883504460d14176849d06d631221a2c3e10abd0d061a081d70b1a14cc88a82071692190440084808683075c1a083450ab240cc1d143458b1a075c6e183410ba219641a2838106d643521a2c1d7068216346e186710a6619044008e6d075e0ef418c8344875f075c2c68dc3076e0e8e1a081d70bae258a1a0c1d70a6616348fe855b03c701640f1402183ae14cc400858d075e00842ec834118de069c2458871093a3e321a0c58d0a66445410385d90ab62d243208801090a0e8c18c862908f900862c681d7075e008463783410ba2122c7c68870875f11a44384341804214cc32c858d23fa156c1d78eef106900862c684850bae47f42998c3900b210d41048e8100423e341a0433580320edc24d858d0a6e1904400855b0c6e18c43158334893b190433685351cd9078e32c820903c620d224dc8010b1a158c2ae83b706d9124627a8b72881b13c45c544039a9626ea200d0f3005d0eb63218183070901261d68409009212da1f0c4b9080509ee014827a87ab0ecc25984b10742109a1d9c4990306109c1d984b6867318a41c2433587b612d20ebc5990cb647342fa40779002163425f850109fe033c0eb8077080d0c1e27684eb16e509e649084f51599074612b81d08423127420041d183a215ec4f6858b0f6e1ef43c587990d52084413c84f3092229546b289c0842327b40e8857b0a6201fc183864304f213d4277849b048a174c1088d65150d0c1e13c84f314a235945444279921635bc47a421191ea13d452740cb819614f44aa417982f20f545a541d193da162c3da8ebd0f7a1aa43db87990f1609242bd807f0a620c7c1a9866f05fe0c1c0e882110bb6059c4ae84f309de2d5c5b08691006108461088b5109ea25720e8c7bd0d52175429f81d104f217344ad824509de2d7a0e8c5d50cde07443488ef507c21732108c6470bc2389467c915d048643c471a8c530c1e11540ee833901ca1094433821084f308fc88285d5063e40bc83485dd0bf241ac629833508320a4c206827923550f8611f831f205e01cc2ee8c531d820a4c19384bb06e601441f0453f8f7a1aa43db878b0bce2ff429f8c528b9b188c23686031835124632385e11c4a33e48ae860f1c6a0114248430785fe215c42c830718a63b045d9860f050603943c7457b84ae27b45478ad30556191c221811321be213a298c07f0a6215ec2e685990bbf25642748b588b9b17344a084e9164517367d087c10e9e1ed43988ebd0f6e3c74325832f18fe2fe428b90f104e60d5c2ee84630b9a068c50a87b11b3a064c40685088b9b17342be8a2c827f04fc6c645cd952240bc4e045a59e3a135668690de860f17742f385e115aa40bc56b41058f6229ea032c4c900c901fe03f895f09d22d6a03fc25709aa0414298857b0666162c3db8737060e3c74159807f09d206341618a8a8af725842748b5c820b2da45698a8f066615ec39a407f86660acc325858b1072309c3db87b50bda1cdc75e8731197a3e5416882cf035204140ef8c27060e192c87884d7151635bc03f45a3845e0b622cdc11d0885059e2f081668af732dc5ac4111822215ec4a9458b8cc23e843258ad88afb0a5c716457b89e613a45a9422d8bf2033a0a6c14d157e05341168b00829b05341948ab315b10d262948649069115b614984448a7b139c4a84531924213a456744d5926613a458741d183a213d42778b4e83a3255c2768950819b030c06681d089372a3488d8a528923135460c4017802e162a08cc0170231120600b859a88fb005c2be4475802e11d21edc01707b5109e00b853c862f005c18b41a7802e069a13cc01704f1031e00b80c68803005c3c643f3802e46821c2c0171cc90db600b90cc86d3005c795434f802e366a1a2c01707e50cd600b83448633005c73e42bd802e0af2177c0170f2d0bb600b917885cb005c89842df802e3fe2153c0171fbd096600b906c841f005c83740cf802e033a0ebc01708f900be00b802e8307005c24d417989e613c44a8411189ca04420b3c6a90f0e1842065c4f509d22d32064c321063102fe3d28dce8177005c80b40af90da37e46e7405b845e02ba011c5d50d0100861118e30802f472400b80210d1e2f8c876865305da12fc25e802309ee1244413805b1036207c420884921d620fc62785290dca1f3a041c3770729019e1558113088500864238849004205e2032c11b17ed007e846862d0965005e00f8023002e21040b3884700b716944134021897e47ec27b836c803f007c04180bb0c0a019c2c280cb06d2180200fc841002f0b9441f8021002e007c2b280cb0c06163c04180c9017e019c0eb857a804302fc15380170106209403287e71cee212486984070c9a179c2c783550669007e0b38846802f059c4238e770b1a0b9404180c9017e) (ReplayFast.packedGroup 6 0x7061a090df022601240e0452589ea139c4a344fd9bae25ea196cdd7162d0b4e32586610f6a1cc415582d30f821d3c3de86a90f6e1c6412a886d1b9e0a5c75a80e30bca178c19686a689ab2f8484b827c89772434273891080ef012425d80770aea01dc5c7440d8c9619843e0874f0f7a1aa4476880510da373c14b853f1d6905e61908e9f02f2109a1d9c3290d8e0614791433991ae26cc7f589de857735ec7fe83b31ad909e651588f31fd6291211dc1671669075e54089491fd62cba0e0c64b0cc21edc78e87b1038105e615d823b1dee0c6c01341318bae47e487a410589aa04140bc88b30996132456b8ae5206647c48de838b15f204c457a4179820a05e40eb88c509e6221a0bcc10509aa01242648179166225dc0df8f23065e2e420bcc4d509960414325804902f219843e0874f04f225742068b6c84f340cc1c5864b009219843e0874f23e246f42928131131e10345d14179820a2c948f89033168e46f41c5817883af0414033c64b0092125c2598067138105e60988b42820b04140eb8339020a075c0bc8d69115a13d443d4179820a075c02488b1092e437c25881791135075e082822909aa132c08281d71ad246f413c41d789aa132c082804920660e2c0eb8ad321f22b620ebd03307163ca48f88d9919f2075a1bdccf90f22191c535417982260e2c3c841058092192c082855d09fa19843da8ebd06f613cc0bc888a89fb157443f810509f9157602484d5020a157c26a84c913be0416082855d1ad214f22aec1050c96012433087b70f163c7424b90df0962044c1c587b10ab914f629e84f509d222fa29ec88509ce2202082c64b09aa0124265857b020a19843db87b51e3a3af486f81130f6246f429e41058af61354265864b0092437c8de81130cc21edc78e81048af7192c024857b0cc21ed475e87b71e3a1e2c81990df0716044c8c087b1155e47c463f85ef155915ee02481038c9619843db8f1d0f1640cc86f838b022646043d88a80802b192c33087b71e3a1ec450a80410f6a1cc415582d30f3214ac85f8cf903ee040c27987af022a13a400a455f8992192c33087c10e9e157c48781bf22ee2a822afc4c90c9619843da87310f6e3c74155844322c2050c748897a86f705e44644103808219843db87990a5642fc67c81f70f5e040c1bd86d5208515768c088a28ab7192c29cc5390cc114f66eb8a9289ab13544e784d5113213544e080490c96197c3db8f1d09aa320c29e8a0489ab135446984e9139515664e684ef11a514de43681930f61135626a80490c96197c3db8537111d13f627988ba89ab012426a864b0cbe1edc78e84fd0bfd14fe1ab80e30bca178c196c32d2089135626a8077138a14f632580490a791356024864b0cbe1edc78e84d48a7b197c29cc5a50f6d135626a89b28a6f3c742d284fd10ee3fac44944fda2c2320c46e44bb8c96197c3db878b22ba46043cc87b50e621cdc78e8ce909fa12ea1ded033071646041de45339ad212d2298c7410c1d14964c988cd081a2e9227eceb70f6a192c155840489b72cbc5228ce914f912ee02290bf0a56192c15587b103ee33cc169837b02061a7c34e87150d46136426d8e350b761b1c1458fb48973299c571911b146d12d60d3892309ce249a251c19310d90f4e06983d28513038c144413581b604d20f5c1eb0b91127602e8f5a8937018438443f381120fca05ac64b0169086e0a7821a89230384908401b8346006a23ec5d523190a262298f7e83c30a240f0438d8ba23a021a7cd93069d03161c6852d0a9502364848077123500960468025018a333a23bc4e9152d10360df917688133e840b387bc880b14ac67c84a30c390fc64c884e917350f862748a60877b24a42748aea86d723c42748a4086c30a5c1b04267852e3eca104c04903c60e7c1a08e490689074651b84f311dd01f619990f080ef17841f8404b84ce43ea024c0770cba012c1de858d0096074403b807d00920f842cc838104120daa1f0c3a707fd0ef68de8a1c86d7190c87185330c4202c48604209a382438c1d5867708120564292404b809601dc1048c6f05d909a63488fa6841316642fa41d184120744112d1bd00ed082603b81d10b323ca45bf41d180ee0dac4b1407d83a201dc1de83a90b1a30e429c82690bae01f410481d100ee0ef423f8224877b074403b91bd05d90ede1d788db09ce237a1d7c4f5074713a44f8439f873e25dc278896a873f13cc27a8b7483a301dc0e88f290b320e0647184f513e9075e56f84f51251074603b82ed08fe074203ec077070201f42c685d92382075a1c0c5950b320e0424b915f131a13a45cc438180ee01f40ebc47f05d901f603b80210b1a0e040eb91bd00f90e06010865d1f26287432b858d08ee33c42c286370c62464a1b5c1d1044b31bc03e41d18b3207420ebcb49044a075a19ac6270b0d088e1118334860f0c1c2068b7a866b12444ba417382e61bba104c33504110d161a2897b09e225ba1a2c4f309ea2dda1a0cb2909e613c44a14339915e13cc43d431989fa27cc27788da844713cc278896883c7078c56d84f51249078e27984f11245075e32b883483a346742e7411193f213d4473407991ca13d44fb407780f2167c2c68111004219740e880770195072e2ed803080ef14cc03b41a789ea13a456e4179865e43c203bc3b11871008601081d70c82)) (q (ReplayFast.packedGroup 6 0x437c1c081130aa6152c261861909ea110c4db40ab830228244d78a2113fa27444e2839301561cac8ee4181844606046b28a948303267c27889a0828b191c25b8113028905364d78a212236271203cc02d00f1033616d827280f30e0403c8ced075e130a065c8ed09ea28ba055c9af144233a44e24069819a13fc290846900d100b6016910705d900de325853e805b0bb418c91bd09d600b406581cf09ee02ac01b89c1184219843da8ebd1afa2712055d0df0cba02ac5dd84af22be16ba065d1bd0195051633087b71e3a141a065c1450196132c29e4145a37a00b432081450bb218a477a414589d6197417c8e79005a19040a282450aaa40ca0a2c14d09d619943db873704be082408882310289053627586650f6e1cdc016865d177616bc05583a5029a358482e85f90835053632085d1048a08bc0a2c4e5096a32f4104412f89ea234201bc55b096900b62a2865d002a14d40558bbb0ba20d84124802d08460ec41d482f5045600a426a812f028a0d2c0a68deb1c0a31940ed803704021bf435f879f19ba0fd472e83ef043d051600a8361005a02ac2e880290a6a2ee41d8919109d6190409781eb09b608bc0c08211055219943db81450e6e0c1458c4181802a2eec32e82d70155051600a8535015617441b0812f005a0ec4210412f864208fc0f5402d86c2092400a85d1177602ac29a91910c82151432e840d0696123c11e82f5045600b409783f707f60a9420284c5083e0c5425f402d85ea10341a58249005a051477f814d057e16bc108804d00a606046938cdd1b2231940c5814f0b4108f61b08029002a02ac2e88bbb0a6a464432e8bb5074a09d411e802f075614da247c01501560d8420685350ba200a40f5822f09d619943db8737091d14de320866d0a6a437c6168e50881b11f402981d486c310341b0836303ad0d8627584b91f421f0425a81e306c2097a25cc9fd09ea23aa206c4eb081a366433087c10e9e12e423b4507896a1ec4139448f891e12d225cc26502e215f4114440d802a2eec055865d09710a966328e051cba37ac152821e829b10340a644fda2963742275c58d17760122272c8eb09d2284a26dc23d03d5131e79b831b9efa138a049c8e913f6024c4d64051863605f2025c051009512ee25d898509ce25b225dc4f509d22de225cc3ab0b5d075e0eb84e9095713cc4ff44178b1a105c02444a5847a09d20ffc03703fd123e1048eb303c5111e2e38df7179901be03784468383183c23981c088ef11dc27984e914b111de47c84e511f5107e20f8ab915890c5627f833a836f0c540db8ef6883f2c745a0832915e50e1e1c3866d083d09d68c48274884302442798404881b2bfc2638405a386399c195832f15690ef6346866886f715e42e4436d883241f2108c66d0a760fb4108802e8677465419d412181fe048412743398cda14ec24f432d82ca467a115d03d045635820a4ce0f02923542169c2d30ad215ac73842d39c12159c70a40bb8b92172c04780ba854b0a9463583d718d10a961ef82a484f31d14330401797ae35ec1d885d71d42113402880171ffa028c06180ed0842123a139c4bb09ea11da12fc25f04d713d4861425f91ee13a452b4209841208ee27a84e71271082658984e91269078e2928b2b09d2250a0ebc8df09ca23720e0c78b0f3246046ee8e3482f323842748a0a82073a8c2bf8f9e802b0054081892b09d22bb2081c0150452005429980150092040c57b8fa10f6e1e2c1de825e820b1784628410380920054081810502f212e42798905223623ba0bcc5db005205e4279892f1c9638aa0bcc40915d10416024801503c6040e86f903302260e2c1bd408d9af62f5c7b58123024a0db2033c3331865005600a89c10556192c024844300ce239c08e8a0480ef0634363402597ae0ec47fe8207002d00560828103004a00540e08d6900ee04f4282864b009219843da8ebd0f6e1c640468dd709e6240c16982550819023632580490cc21f043a787b51d7a1edc78e8dd709fa296c29b8aa080ef070400a810300ee00940828103009204f427584f311fa0b4c48940779ad2192c02486610f6a3af46eb8209171900560828103009205e403b864b009219843da8ebd1bae13f400a8aa0804b01240818025038235a432586610f6a3af40468dd704d5023632586610f6a3af46eb8a08804b00940818049011a192c33087c10e9e1ed475e87b70e6e05e419684fd0d8e062411d41798c9619843db8f1d092e12cc819811307161ec467c8aa509d22452012c025011b040c02480778c9619843da8ebd09e601dc6eb899080ef192c33087b5080a1294155808c804b07042ed80290c96040c02486610f7a041409e802503ae005454e81671541005632580490cc21f043a787b71e3a04f43d88077032600548bb8b8e804b00a424b84b321e640cc01283a1057a05e211dc35922ee470a104c50709de25ea0ebc64b0cc21f043a787b50e623af43db8f1d1026243c4bd87b1065e38b41398c7f0be63a42081c1c10092082411d864b020619843db8f1d04f2136c0eb84f319d22422104c1c10092082411dcd690c9619843db8f1d067108260e080490bb600a432586610f6e1ef478e810303ae33e410484a509e612ac5f8808c841308ec59741c18382082432580490cc21ed475e87b71e3a437c08987b11bae2a6229fc2ab0b35) (ReplayFast.packedGroup 6 0x38b463f8517052e177448b902f11d9018601b827100c204bc018803704e2446c030813b002a3e843db87c11e3a1d3c03980771abe064c0fa856d06b501de16182c7055207d4082407389d228e2030c03122360054066891f11de24bc404823f1f42357c10487c103ea1d3c0b340378062005401b824900c201cc325812b0cc21edc3e087370e9e01dc03e83b3031e064c8bb407d8c9619843db87b50e6204ac11985fd0e6e3c748b082ab0c9616cc1998cbd1f2a367416884e302de218438840778062192c33087c10e9e1ed43988ebd0f6e1cdc50a81f5019a00542e9809100ee01f40148ce480fb24fc405818c80ef192c33087b51d7a253c4988179129501ce03080370062005403b87a50f6e3e8466c892f15f613cc0148d5f15d207d419c90df00e607c408482be80ef01f408182cd00ee04be2748af080ef01dc7d041038e6e00c4048891d125e249c61384d71f3901f60188acb123e3e843db87c109d23c7439b874f00f9018601b8249006200542d98c210cc21edc3da87c10e6e3af4398874f04e204bc0ba8eb30d8e0ca47cb82b31e1e0d641ab806103be0a1c070831d0312246c2f58c7e806f00c400a80cd006e19843db87b50f823c7439b8ebd0e621d3c0b9911b116a040c095818b06b2064c0cdc9031006063628b822a8317293451f8a4902f314ec0c54103947a23bc51a8103146505ce01880370cc21f043a787b70e6e05cc097818d02f21b1c19486de831b00c40488dbb11d905e6514857d14f105ce5328a6b14c6099c513416783aa041405082bc80fb01f4561412f82e62a1203ecaf1156e040c49340378c8e192c03e8c2080631664018812f006e192c0bc4037825e00dc0188167031a14ac67c838b0cc21edc78e8d710f5e0aac0bccaf309de24ba097c0cd006e190c0b380310d2205e41af826f031e04bc325819b0265059e018803702ce270457e8d6b0a71059e0188179006e073c350403782ce00c401b417982f206320d9c3e112050636018826e82f300c403e8e191429059e01881b280fb446c51e40319f4200c403e83230f7a03342ed8166806300c40bc86b7006205e403e8323019a1a442798a0f039628120bcc03111cd01f60bc80311f421ef435487b70f321e2c1a9807d05fe0634295915d0bc237bc70f860f01ca1c3a0c6c18d006226aa0c6c031031901f67d087b51d7a1edc32384e9031a297c2958cf90716078c03e81d11f72289a0f1cfa10f6e1e2c8ae852b0f7a1aa43cc8a290bc237bc70f81f71c3a183a0c6cfa10f6e1e2c6b289c10a56457432385e1049505e60188fa10f6e1e2c2a284c322ba270488d88fe829b039476a4031806204460bc84ef1a8900c601881cf03ad00c606681110a7600c40a684e9031a062c539911b06d50636534911b14710536066814d031623c46b7890683173e843db8737107232f42ee822f222504467d087b7019a1a4439b8f1d00620444274818b03c61ec488d818d1f2a0daa0f1caa71f421ed475e87bd0d52087a0c5ca69223628ec0e88349146500c634885d30cda0c7c01882110bfd04460a685450316446c088418b922e3094483414d91de35bc482411191de23b42618a14819b166413980cb803a07d46af40778f6e1f0478e87370e9e040a00ec14d019627f417680cb00ee008400e83a30c8e34d44b5401d80ee0084088801d0199044603b802101960bb40888fa10f821d3c3db87371e3a01440f1827302062752088c07700423e843da8ebd0f6e1e2c323805112862434088801d0baa24d4135818b0a950446111890c820b3dcc6758444819701dc065802109ea139c139911b020a08ec00e88fa820b01dc0108d5f2236139c27a842b0862151c47d801d022204144c3412f8cc233e429582008197032c03b802100a204bc2738dfb047704440998cf8825f00841a084f509e20e7c1a28937065636ba065c27300ee00840978d5f03ee032c12485b309ea139c278823d04760d244c3898118f20cac1178ec10bba448a13ac53b070909ae63c832b0b4508f61a28937101e204c3238c79065603ec353827f046a309c76080e11ef6118c0d186c4819701dc0658021223609aa065c12f047a2714323832b1b76032a11ec4f5120d04be028852480ef166409789c70c9601444ee88db002a19843db8737136e446c680899f003a01dc4ea412f8b3204bc17684f50ab6234a115ca150556391c7488e2d065e2fe478085eb035a14247914223a23623da10fcd7319c2313a108d11b08ed03367d087b7019a097a104c54106d9051624c8550816302c42dc40ab8cda170203cc0eb07e501460288599005a014403c80490042163432e8a1d028a0c1a03cc0510b3201e40288049039e02aa100c7b70f6a062e1c58fb880a3062c25c403793a223ac01b8a08803b08fc23e8019003a080431c805121b1062e0c58318840301c4236841a83d708fc039418b80f209241a9802d05da190c726838103163e843da8ebd0f7a1aa432389f9105a20a48788def1c4a1784298418b9f421ef435487b70f32191c088852b031633e20e7c6431c99062e2f0841280f301e40a6818b039e008488d89ae839f2a640c5c14d00f209cc0108d65133e3594135418186620b1a0a6c02d070102ae016822280f300b403c80ab0b3216340248223028b0cd419c40ab805a02ac0a686471f4205143db838b0f16)))) (q (q (ReplayFast.packedGroup 6 0x381c6fe837f04fe10742d980130e2a463c6a84013849a09fc031823500260f0406b81ad1aa1006e002808100c603b4706845503e2034406181a30136006c7bc86c50ee202647bd8479188a108c214843301e2382c7038dff009a183470983fb01ed026e00280ed1c1a11540f8810d188a03c46ff828304fe38146fe810f0eea1dcc7bb86bd01364184705409b81da383406885c3031620ec6ea81e51df6303c1248311030e026a0c5c4230866120c1bf8e06821f07c40768e0d01a2030c5e084790c1a108c2148e130422382a086c0ed1c1a11540f880d1018602643ba8479084610a42198e0b232a381a04cc03303e21acc103400580c603b4706845503e2034470a810f1bfe03d46d680991c160df42148479021a1dd43b981ff0ed6001204cce15021e37fc07880f500c602640768e0d08aa07c406880c30bd2062c70381ff0eea11e4211919483ff07c47bb91e0813331140198dad010203b470681f100361abc10340079c1238440038e0b01ce31140768e0d1c2207c40ff80991c0d07fe22a8039084a307a04cce0b06fa03a46d681a301d637fc03180ed1c1a11540f880d1013237f41e0834c8133014c70580e701da383404c81ff04c23bec1068557071907fe62281ff1ba902661be80ed1c1a11540f891da800f03a46d681a301d637fc03180ed1c1a11540f880d1000e1abc35c86b30eb61ddc1a6820908f2182c6fe83750846120c70a400781d236b40d180eb1bfe018c0768e0d08aa07c406880c31782026423c860d0c16108c7098e15042237f41a680071eee0822108c48316ce15dc1c3400781d236b40738c4503e2001c103420983e203b47068455078502660748dad00c603b4706845503e21dd43b88f7701322f4c00d409981d637fc0738c4501da3834061828504fe38546fe85c3013210741ba85fb0f4102660738c4501da383421e8098830f061c6c242078bee383a04cc0991c0d0806622803301da383422a81f10852307a0f8c0ed1c1a383c1eb8e0883a3080468a410f81da182c70640f786fe120c20e83bb1bfa16cc2ab91031ba903b607680f3199a31140e8810f01e6311407b81df81f2383a088d1351b0903e61ef8e0881ef03dc6d6817d0d6a1be435886bd0d5e1b9c0e880f3188a03dc6d680ed199a03e46ff80d1022234540c8838f180607141e98dd504920d546fe912b03ca381417f90fd20323612088c6b10d7a044470a80f3188a03b4666803301ee36b407c8dff01a203040ef8201012a3e8c1e9824903e108060c380271b0907c66ea83c51bf9077e705916f1c1107460798c4501ee36b40a88e0e8223383c07980ed199a03dc6d681111c0e311401983e90bee1abc07c8dff050a03cc622805d01da333404080f71b5a03440ef81d083c70c446fe41df88c238220e8c76902fb067c6a8411181f237fc14280f3188a03b46668033010203dc6d68e0f02a23544088845d1d96382a088c19f01a2127205fc58f017d024e11885e1060a086439e86150fa643c2042c1f509d501464ca84e9173900ae57f80310ac100660238bf308fe2f82004c08520f100162f88410800343dc12082b50002089c1a18fba80030ad41a18dbd21ee0ad48dd849512ce0d0c18f8f17000a0064015867b0c8619d432090a503a2082c2fc822d00a2002400083728013002407c8448805719b424a853b00320014015820b00a2174c12282b5093e25ca015c495056a0d0c5f5838d0af244ca00cc0190d223c5c4c540198a76196487b80190b1a00ac8c285bd0b0100ae78b8495000a00642c6838d138600ac10586430252190c37d8bb080572e5c50f4019863e0d0c4b3849503a2001429d865921ee090415a91bb1e2e19b40be80271d760ba400c802b0c7a0eb433d86fb214a15e45db4005a1ee0ad48dd849512ce0d0c18f8f170cda16fc21f81df0546044434081d106e619040678213018e082c002805101250446348811083bf43dc2df853b0cb20ad44b3866d0182077c33a8ebb0c79077e18f86810c4a457a049c6410416190c37d8bb10d060f9c50f4001825219ec1b482a70892007437d8093000107467ed8c3c8397193c1678e571e2102fe16d80be838300846b2417382e6278a0d9c321047e333a0cdc207040a00ba0c7c2810e0106360fd82ad1c41062e2198ed70615035e06b834c8313114421287ca815f179c057418397ae00b20bcce0908be38420bac0211d8105ce14b89a682df12c41d2842682cf18dc5da8182827719541de412f8cbe1ef43548446811b0234016411d8a763b241bd410393222abc08e8b8e819b28742d58de881430a8412b85b11bd102464e081fb135501e603c888c810714ec20c83a1071101be037844a80fb21dc274889480f307ec4474077a2d2020a039c66d04e9008e336802280c317840e04005845a001201bc20b00a100c62cc8031002a033401b806100e6446c03b8a1503ea01e40d94077819a00c400a803700c201cc32580310cc2446c3e0874f002a033450a812b03ea01e403b84e9032645dc5234079864208fc22281d50412022405082bd069e324403c4077a236192c33087c10e9e1ed43988ebd033623ca039c64b0cc21f043a787b51d7a01cc137864b0cc21f043a787b51d7a174c03b823f09d229fc716832f05260b6488b844480ef192c33087c10e9e13a453f8e2d052e28c2039c9091236) (q (ReplayFast.packedGroup 6 0x4c061800d1a2a00ec00280970846035c08f86d70f0642ec708850b0999035e706801300220dfc04b8423009a12841dc83fb1c26181c19f8e14812f383470484530022383c00980c301b2003468a803b0006025c360877708f20a242858dad018e3842009ce0f002238340068d15007600140018e0b0852004c62280d7079a3bf206bc00d1a2a00ec7068e0b21623822009c3ef01ad00467068e0700220f8c70740119c1a381c002800d1a2a383c60286bf0da6036425490430022004a077cc451baa00147218dfe81d30f5c70740c3879a0dfc00180c301d20f1c70640e988e60f340068bcb01d1030e1e68003086a3bf407440c19aa202f60068d15061a1b6c35e842f0649026e0068d150136311406d821b1d96381a04dc1bd001a05946a88d15020200147668e0720864144367407781c21b7202bc00d1a2a00140da81b91aa236b46c28185057100fe79e8fd7031100360068e08807b06e4067401b807217da006c01b001a40ca00dcd51007e000c00d8ccd1e66176c0068e07007a00145e08bc3097e140401480271da6361404d8e0c803700f42828005003638346a88057097d00fe00181ed199a006c706803d0a0a00146a8803f02f2015e28c8dad00ae2ffc6c2405782b60f6201fce0f001a381c1e8803d0a0a0014832876103d21de413b84d31b0a007408389648037383c0068e0707a200f42828453007e03647398478801b00347068e091c1e3b4462283df001a38347688c4507ea333402b8005089e1abc35a86d90ef2006c250812d020e01da00dce0f007a141400284cc801b382470780050006114c1eb800d0eea1dc435980f11c16006c666844f188a3f4c0ac8d511b5a067c05e401b887a07b2006ce090036030c70783d708a611cc02b803d0a0a00140068c4501be03bc23c8ccd0846113c79683bf0d6a101c3bc8557003a134a006ce091c1e0f5c2298473007a141400280031fa605646a882691b5a00340cf80e3017a1bcc5f282950181030e70783d708a6000c1bf8c851c1603c43ba80f5188a3bf40ac839b1b5a42dc061828881eb00f428280df01de030c23c40f19c1e0f5c8d9401b9c12383c1eb8453007a141400180f106fe051470590b7199a036400d40f18942382470783d708a600f42828005099a1dfc3c0875b0eea418470584bf08d6388c8cb8423199a036423c40ef87ea383400181ed1c1e00f428280df07de03aa076ced1188903ae211843d01de11e2074ce0d188a0fbc70740e7833e0ae405e86f281af113c069907e818710a466640c190de37fa05ec75b0db20f0c0088f8881370d440a0403f8006108c21981ed199900f64b98e09092e383c01e8e0d07ae00fc6a884bf097a13dc32d809b188a3bcc6d68515001a2a345b18ad1066e0aac0e5409b800a25f409a81e91b5a09dc1098d84807f00f404d8e091e520f347078e0d0942001400181ed199a00fc703839d07f631144be80330ef2382c266850b1c46384203bcd8504ee354201fc141007e10cc03b409b807a19ac24b8e1307fe0eac8af8a1c807b40cc01e800301361194245409b81360fe462283cd007a000c7048e0f0942382c05e8e1108ce122a05ec37d000a08dc0198dad03de333204ed18309a1026e242803d9c1240cc21a8e0b08b2110404e8ccd013636b40318e0f084612840018d51017a0f74709803d07be074c622403d9b5a35440cf80d5000a000c09181692036425c6ea8dff007a20ec12886bf0d761a947b3849104fe09dc70281111bf902f61be8005046e4184708876108ce140c0f481b904ee361204dce0f000a40cc22083a7086a33347058ef3188a00ce1ef837d08b2476c2274005813600146d680331fb2345204cc129024e042c25840339c1e050c6a8401b88524592003c0070ea5004e21982dc800b039c7074003800618bc31d84bc800703b4706800308a63822001c013199a006c70380531c1e035c62280e91b5a03b4706851501d637fc00281f101a22f045e180030bee1ae4305860d0eee3854709847920be108c8a285728007000c0098ccd01d236b406b8c451c1e07c40688d51033e133a00dce0f01ae31140098ccd01d236b40a8801a8027035c62281490026381c04c80bd018600140198dad05ca37fc06b8c4503e203b4706844f22ae1abc1248251049a1d446ea8dfd0c163bec70a85b30b8611ec7054013813202f40618005006636b41728dff01ae31140f880c122ae0924128824d1baa37f402c820d0aae004a077c4511c15030606b809b8292311204cc423000a03b470684291c1610cc85d8e068067035c62280331c1e00140f880ed1c1a17dc35886bd0182381c04d80988183035c6228e0f006607c42fb86b10d7a03b470680c10866301419281d081cf051c6a840d79c12039c6668e0f000a03b470680d71c0e03bc04dc4230852026a077c0ed1c1a114c0778dad1c1e07c414487750ee63ddc35e904901ce333407780991b59035e0778dad01ce33340768e0d086639cc144409ba176382a04cc0d101820c940e880968037039c6228e0903e2034401c806d0d5e03b470680078eb60502002c0ed1c1a38440038004802703b4706860d1c25001e2858e0e800b38447048007199a006c6d680ef000a0804705400581de3114019800501da383422a81f1183e03d46ff808101da383422a81f101a2030c21184330316) (ReplayFast.packedGroup 6 0x1d940f486b901fa093a008c0111c1a108c70480091b5a000c0098ccd003231141fc84bf0a32121a00cc0071c1600140198e0e80270164008c423000e382c0048dad0852109466683e51c0d002600980111c1a038c0038e0b0012116c0d18087001a345400291b91aa1004e6a880110012383428780e30346001400180131bfe00647b386f71f950066006830d1a29004e0068d1501fe00240088e0d0a1e038c0d18005052a072437b8f67042d00466a880071c160044703800d1a2a00241868019188a02f46668be1001a345407f80071c16116c00283cd0026382200cc1e90d6a00340a58d148023003468a8d51061a07a435a8ed102963112007c08b0006033c2348e1505220a2c0f18e048013001c705800908b23822004ce0f001203e462280071c16012c0608ccc8013003c70a80091c0a06847078e11000e382c043800d1a2a000c00c8c45006a036c2fb805d0d621ad4141828d0d7a1be46ff81190022015c0dc8ccd0a2a361412d8e0d030a086c73f8e068033003c70a80091c0a383c70881bd000e382c0068d1500062f045e18019003600ec141828d1bfe046411c81b91baa36140b28101030a00f44ed8ecd1c26381c2a48379051e0e643ac86d6807b003468a8e11001e385400180091c0a006400d803b051a04640dc8d85030a354470780051c1a14540738e08803338442378e0f037a003468a800501c603540708e0d199a37fc02387e104da384c7a281651da200646ea8563233e381c8a1854921de12a4461403b9c22003c70a846f001238140d08e0f000e382c043800d1a2a000c36287690d7a1bcc0088ccd011200ec0c2803d1b0900ee0d080071c16021c36286bd0ed21bcc0088ccd1ef21d5c002904500ee413c2828dff1c1a11c43f083f91c2600fc70340118342003468a8005032200446018077038a09246ff8353053d003e0048e050342383c0038e0b010e003468a8291001e381c0298ccd00760354008804d01da017602e805e809b003468a8053199a03540048e050522068470780071c16021c0268c4500ba3de41f58d50809b0f34006800f1c0e06f4001804d02ca01ea029ce0f037a014c07c80811889017e79a85f680a7003c70380091c0a0a447078e0900c6014c02cc3f51c19014e0038e0b010e000c071851521c21ddc07590b6801f003c00dc05f1aa1003e0038e0b010e383c0048e0503420a440078c45001a345400d804b199a0354216916d0d89012e1e68be08037001c70580871c1e002470281a10522003c622801b01c603540708e0d199a37fc3f08e13007e1d4c3ad83b51c1100fe0038e0b06f2003468a84a900860e641ca85490846012c6ea401b800e382c04381a10522003c6228379001a345425480431ef21d5c1ca8423085a1f74666400f80ba0fa406d8f35003500267078e11000e382c0068d15000606ec01f846705be37f40298e07008612a41bc800f188a01741f480db00361ac43598755072a10b4666808904b238540be8008801f003468a8e0f00a6381c2548e11000e382c0028003001e38543f28259199a022c2168bd902023612007c00d1a2a014c70380431c2206ec001803f08ce0b7c6fe81bd000e382c145800f041e022c0448d85144633343eb842d0595003e0038e0b1bfa16d470380031bfe01641fe8f6d1baa440c38b876f1ffe003a02ccdff0c12384a029c03f01da383c07c80db001a345401a8e110376000c01f846705be37f470785f70d621af41fa8ccd032202541e98249212637fa01fce0f1c22001c705800d1a2a00140018e0d0022038c28a8ccd0112096470a8059188a00d401f83ef0bee381c35786b90c16014c38687771bfe03ac0539137009609246fe8dd503ba224202cce0f1c1a001c705800d1a2a382402c8e07084a026c04b40599c1a000c7088011199a022412c8e150c0e384c1fd8058812f109482d405980220162040c00d079a0cb202ccbe1199900460068d1503220042009c2170dc61d9483240078102333402c8047000e3844707800d1a2a001400180a5087210f47068e0707c6142c25484cd001a3454009877e80b3001c7088081199a383c6228059012e03747068dff0872012c70483df001a345400283f5003a381c254809d20e9001e05b8081199a10f470384391c1a108c707800d1a2a001c70440b788d640fc0408ccd00060292003c00720b5026e3ab87750511025e62280df00b10206707800d1a2a00ec0408dad01aa064406180111c22025c6c28ecb1c0e12a46a8813f0a0a146a04bc0811b5a003468a81910022026c70740818102025c7088003018d02060408e071d96034a040ce091c1e02046a8800d1a2a035c0698ee11c21020670783cd01a63b2c1fe8e071c2635447048377001a3454254806300760204002800301fe035c70881b501b246945b580b705a6093c090904d02321b6c37182af1bfa1d543c181dd0732097426840d9895200ec3ae87610eaa1de41ca84ed0999035e21b8ef120e9034e0068d15032e0042061c00d1a2a383c00280d5034606442868011038e3b2c37b8e071eee41d47044097988a034c02cce0f001a34546228035000a01ac35780138db210dc6a84011801a345400880ff1aa1004600280110026030c04b8c450f76092406b805901b237fc1268fc11bf9036600182a281af092400182a301dd025e70680111c1e))) (q (q (ReplayFast.packedGroup 6 0x12fc2808027062e032403f8203002e00ac1ea80871dbe016a015c2fb00563982011c01b0046022404f84bf09fe140406740178c5611d400b40238c52006c2ed80290c861124769835c8037441c17a90df010a441c8198d2d1a620e0c01184bb002a00c403885df0696158472d801b1cbe0f5c0498e5c8047441c014864300462df2049c0f3227a1222045c1e70a86016a043cfc504f9008e00a86930045021679483b68107125c8798081824e01ee32d830080ef453c178856f21be075a03ac8d109d226ea039ce51057a0afa00bd1cd0251004615d8145002e0ec42eb8125002101be78187b916e20214330406d866636d2035c1f50226060a016c2e30059017e2cc860e80bb000417040259af6009202dc5d509b5016616a84fc80af236427489e480ab3e843de86a90bce3b0463a80471ae613bc0d7845505060532029c5290bce1f343e787d10f161e4c35485c50a3a0f3c307404f84a6016c6e7404d8666024a025c643092e020c03940478bce16546bb40459ed600b2021c423003900fe1d58416807b059c6b6403b800200c201cc3ab21c6015404c4035856a0ba2019cfa10f6e3c7416382728037397c72d83df18c900660a28400802702e40164011889a028c662806e801f192413c8570801b0cac0ba4007865e35e2002c2a10416001c00680050022004c88d80191bbe0bf4150820b0022004c003800d000a446c00c80a1019a003c00d9128801f446c00c800e8037191c4e2400f827a377c17a8bbf177a00cc30a854d0f161e9462986130bba003c61b8075103a006a019c13d1bbe0bd45df8bbd1d8e0d947f4852b0bba003c4e0919b186e01d400dc2b70901006614b89b28027001c00680050022357c4cc4011800a100c27484c2801f159422b80df213e378a002c007001a082c1508173000a003c2d585b10aca0044009813d00320bd4164801b1b523ef40af8d111a9230dc07f8035079a461c0f486b500da02a405685b71bc5006e003800d002205cc4ce835b0e961ee47d083f0803305cc10582a11bbe26741ad87490e963c743dc8fa10cc2185c00d81130031006e68d820b003a43bc081401384160bf46ef899d112e0d6c3a4874b1e3a1ee47d086610c2e004c62b814f00330b0c5574013879a0fec3e180188023003c2d8800502e6001c150801105fa225c26481511402315c1fd90328023003c2d885ab000a05cc006800704160a84008801b006630dc01c8d49079a004c2fb4039807237841fb8de51bc604d46a44033933a00cc4d381f9137d00ce0de81630066034407180d501b6070c62e8bdd0b22013c23f80a680670f342b28033007630346318c5b0af2144462186e10dc6076c79c8765175e088201dc5650bee02cc35786d9007615e42888d5c807714446a74033879a04f42b28033181a067c09c8c5a80670f342fb86af0db20f3401984fb1aad00ce3ad856523c1006e0de82c905ea05ac089812b137d004600785b1079a16ac2b2817304160a841fd83fd00320bd416480108033377c71c8e3d1c7601141cb830b06ee335c3ae90471d89004600785b107f600140b982a102ba004467f8d55095212dc50040118542003c2d8817302ba0ff41fd85ab0aca001410580110f5a1b8c3b280191bc237941858de280331eb436d8f3b01fe04f400280410031004668e8d1f1a4216b4185400f800a05cc00680070542390417e82f5001e004200cc4a706dd003e1648e41041637a44d389bf03f20064630815d1a4a356c3d6819f1ece1bdc007864714410066164813d01b601ac6ad80138d5e1b6427d4011854200340b98e4105ea0b2417e813d041637a44ce835b1b721d347de815f0d5234946ad8c61008203fc09b81e90d6a269c03580df1d69003e7f48193053900160b982a1000a0bf471f400582e6001c006800f133a0a8400285b11cb100161e6813d0cca1f043a7835b061e06843de86a90f6e1c645d486110a26115c148801104aa20f407180048023038c425884d000b0014366400f82e6082c1508de6801b001c01082f5054216640b985990416377c261800989d22832003c8e909d22842002d0450eee13d423c4003802600446a880071c16382400d906100321b6c3b5848d000638442708d85001236b40d881ad001a345407f80071c161164043800502fe383c06b83d707ba381c7068e13212e0fd40078dff05363332001ce09000e382c1be84591aa2004400d83cb00321b6c3b584110b663f8c70480071c160df422c8d510022006c1e580190db61dac208848d0dc21d0c83083cd0026000c70a91710be217bc3648dd5006613746c2403380c6001c7058087001a345407f837d00821a5c0ec80091b5a06d422c876b082216cc0198e05035600ec5f780e91c1900ee1a9833d05fe05fa019c311048d00660038e0b1c123544008801b20c20f341be84590026003468a80ff00c6021c0028003230e085c13b914d059238446c28e050d923754020801908221db434c81dd1f3237f200cc0030116096400380188037003468a80ff000e382c1be8459000a000c3ae87610ed607a42089187042e09dc8a682c91c223614702808b04b200667cc91708027354470480071c16003468a8005188a00d400c801320c100660ef8c448023003468a8d51000e382c7048459000a108c0088e07085a33343ee8c4522e6010c83280138ec2) (ReplayFast.packedGroup 6 0x1fc3db82db00e9009e0fb800c802b176c00a40258c3e02aa011c61f07b5007e30f8e508037187c17740158c3e3bd2009c61f03e500460e7800a801b3e843e0874f0f6a3af43db87371d4631e407d91e71f6600340d4828b01c2118c18e400780222844003803f1c06272c0228a13065e26ec01f868d00260d5c8df87490e9a13dc78e86a90a3e1ec423981130c26163400f81d6802726ec50980450c9e0cbc155803f0d1a0a64009851718fe2fe42f584f70a4606f40ca83590e521d2c0388733035a3a42009c04514260cbc4dd87cd0fa63c743a787b106b2064c46f4007800e01f2008c1d7002200fc32e802500160094002c545000900460998025000e004c53f8aa5111e02340fa82250cc21edc3de87190d52005400882bb009e28c200ac273002704cc0038013110a25fc04681f5044a19843db8f1d0301004e0098015007a005400e820509ea001c45f8869005d00560128d69003a07d400a807f0f6e1f0478e874f058e13d412f84a3165500566b4822500d6069a009d107011d001e09e802900ae001c00d80131e5200740fa8039011e25fc5528cef00fd004e04589bb005a006c0148007007e04cc02b801512fe25c41898c6f0992102c4c08c4b179a07d40098982802b108c4dd801b008a001c0148a1300ae13cc0378d5315c221ac6378021002a2e0a00dc02900ae006c0118f290bfd008e139801b800e00c4010802900ae006c79480ca8037001c0188a130382006c47d807f0f821d3c3de86a90f6e3c740108045026625c40168065119e0b1c1618b190bb607d4154810500c2260a00dc007006200a403f87b71e3a015c2798117058e07d400e8f2913fd001e013801b009a001c012801b14fe045c0198a470052015c01f80271c4e2ce40fd83028037011c01a8023000e06fc019803f004e009432a908d0806006c2c6835b0e921e2c78e854d058226ea011c0291426001c0df8033004e015c01f8505004643b2023c007037e00a402b803f004e389c5098d53065e0122011c58d0b4e008c0578a5c806b001c014805709e62b8479481a6800f00cc01388fb0052284c02b803f1c4e26043268025128e24442f38297017e001c4bf89270b4e011a019c02711be009401f802900ae389c509803314fe2a9c0df864d0bce0d1c7148327065e29cc53483210caa04ec02c8034809b00a402b8025166e02c40b84033822e284c0198045037e38044ec4045804a2782019c03f0d1a00cc1d740278976261401480571e52009a021c44520220752014c029142201344dd811700da04cc265805b008a06fc625873b1902198c05a8f1f1e3607d43db87bf055e0ac402186f10d56054c1b881ab00ee0662022c133004a2cdc2cf8c4b03ea00741b180450762175c59c8535025e2cea02dc4cb026601344dd8117004a00c42ce807f02ee1edc3de87bf0f161bc478e82db0b121aa43558115221607d40fe8043003a016c0df8b05148e0c842ed8a130812003c59d81eb1671016e0aa815702a60204062805a81031afc375879f033206940bd406d8bfe04f40268161004a01b41c580810266132c5098d811e2a02d478f8c4b0c320abc3db87c103ea1e2c378874f008613cc4ef8ae1162a06fc1ad835900420c9c2a58371033205b443691a714b10206014826280ef0b9c0bd406d8052098c09e804d02c2009409984cb1426360478a8f1f18960aa43db87bd0f8207d43a7801d00da167427982db13be2c5452c81bf020a176c190835b170a021c3c3406d899604f40268161026600a462581f5079a01b2037c4f3170101b600e84f302622e02026c029079a24444c281330996198c3db877d009a00b44b88c4b22ce07d4045861b095a0e2c1c8813112fd013601489850266132c33187b71e3a244409e90df081e044c04087b1124d00a646f803f09561a3409e804d010600a2026d0df095501261a38aa6807f067446f40338c3e0d7a012c025220e075a016c117023625c2012c077142200b40478033004a0c6413984b5039e01240354025804a0ec40428113082e2a8c0958558806702144b9402d8c3e023c5098647005a25cc01985ff0452022c15585d700de091439c87cf1632013465e806d045e17746b0808709e6260a019c477005b023c509802d0126015a016c03f21c63ca4089802d03ea00ca049c08f0a66167c047806b1ad209ca047c0311419022e4678b6f09ea25c2004c00911c500f67fe8d7b0079022614b8f0680d72854035812a802f005c0184069863627a2023c6552119003e2f3858f0a520b2403f800f18ea011c67681750f7a063c3c486a90e0a14746b9845301ca01a2043c5e11709021631491b480ff441c0108fa104c901560eb8d69076d005600a805480e7005424d4071802a0d9a034c0151829016e00a8698805f059c0b784b2805707ec8b18b7080533c9c03b82f2804f13cc5c340239732389c5ca401b9bea268a00bd10712e500563ff84e9106d001632e80048017190c014903321be103c00585d91ad20e9400a866d0a6a005c084812307da01a419d4017a32217640cd84a5005d005600591071ad2005425d400b8036176c819808500460f2421a800b082a12fa005c023011e006c0a2840f21be40cc8838029092e190c336800b0cae14ec19c808b00e5002e819801b004610d404283c9011e05142ed840f21be441c01485a90016)) (q (ReplayFast.packedGroup 5 0x4744015802f21be103c24b90330cae044c1c5802d0002009c794814500ae001c2748021001a002c33782bd0036127c19c807b0012149c00180050f62193c15587250c3a136417b400b805e00a4013800709d200b40009033071600ac00780130022000c00a800b003a06340044015805200bc0158027000e13a400780130022000c016800120660e2c86f811300120ab4162801d0c520052008c657092e174c29d80110049004e0178029004e001c274800d0042051401586572066125c20790df09823b2c21d843d0cda012c29d801f0046001400c864f024e004c13480bb04f6005c2ee8089003900b601790330762009a015c027005e35a40178f2900ae00c401680010a52164c00384e9003a441c004802b000900c60178029006219bc0138015001500c6013800709d2003c00384e9005e00347948057005a00c42cb800100a6019c8838004806335a401740018002287a017c00104c500b60008050805300044c54027800212ea010c001102d00760008900802f00044a6400f800224f2006c001132d00260008918800b00044964003944a000602a80090062441c0188001003a07d401080011abe2a52000c031220e003c0188545000a2f54001800106420ad401d823f036e06ca001c031000a07d4001807f0f6e3c747cd81cc800b00a400080170086005c2d98003000a015c018807f0f6e00840008249001a0e44279854f11d6235c3fd802711a900364ef89d7000600c403f87b71e3a008400082491f3607dc5048831001900a68838030802f00043368015002d003e018807f0f7a1aa43db80210002176c34d806104c9001679481d6800700c488385fe80030014018807f0f6a3af43db87990f160084164835300520004295915d07ce191c2f08e25048643c471a81af03c2187426f80068003001c0188021000200a46af84e911d900060488029000a00c42a2800305d601e4000899b00fe1edc78e89991f3e045c2614003800a00c4014807f0f6e1cdc78e87b500060f9c0488647001e00044cd89a9005e26640168f9e805f00140188003012200047648545006e174c1f3802900fe1ed475e87bd0d52008488f811d0bba38bc003805f18a647b473781dd09f209fc072845500c60c72001c545000a00c401b820b005201fc3db878b004219742a68df10a4e16ac32c805d005e000c7648579222626aa017c0310a8a1974010820b1be216ac03f87b70f16153429785270aa62ff401487bd0d520b2410a8069005e376c381876b18fa177421f805f08f637b2017c07f0f6e1e2c5fe82c9043900b602082c90006131c1849057020201cc2968fbf0926001a014c0310042) (ReplayFast.packedGroup 0 0x3ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26339 : (runProg 6 (evenMask 217) (s26339,get4 s26339 0) p26339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h75 h78 h84 h87 h90 h99 h107 h108 h109 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s26339 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R Z5151 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6744 u108 108),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z7581 u99 99),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4740 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5346 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z6864 u99 99),Z2071,Z2071⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7777 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4935 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1458,Z5509,Z1458,Z1458⟩,⟨(R u107 Z2434 107),(R (R Z7046 u75 75) u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3498⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5031 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5762 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u99 99),(R Z7313 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4131 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z5182 u20 20) u84 84) u127 127),Z943,Z943⟩,⟨(R Z1923 u109 109),Z6774,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2950 121),(R Z7615 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z292,(R (R Z4791 u90 90) u109 109),Z292,Z292⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5381 u90 90) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2136,Z6890,Z2136,Z2136⟩,⟨Z3326,(R (R Z7828 u99 99) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z464,(R Z4954 u78 78),Z464,Z464⟩,⟨(R u126 Z1535 126),(R Z5586 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7123,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3548⟩,⟨⟨(R u7 Z713 7),(R (R Z5063 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨Z2694,(R Z7384 u108 108),Z2694,Z2694⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4170 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R Z5227 u109 109),Z1067,Z1067⟩,⟨Z1963,Z6806,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7695 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4860 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5433,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 (R (R Z2241 u75 75) u99 99) 107),(R Z6928 u108 108),(R u107 (R (R Z2241 u75 75) u99 99) 107),(R u107 (R (R Z2241 u75 75) u99 99) 107)⟩,Z3380⟩,⟨⟨Z548,(R Z4979 u78 78),Z548,Z548⟩,⟨Z1579,(R Z5637 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2550 121),(R (R Z7184 u75 75) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3610⟩,⟨⟨Z774,(R (R (R Z5084 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨Z1771,(R Z6410 u28 28),Z1771,Z1771⟩,⟨Z2758,(R Z7457 u108 108),Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5291 u109 109) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7739 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,(R Z5465 u109 109),Z1389,Z1389⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,Z3428⟩,⟨⟨(R Z593 u75 75),(R (R Z5001 u78 78) u127 127),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1638,Z5689,Z1638,Z1638⟩,⟨Z2611,(R (R Z7252 u28 28) u75 75),Z2611,Z2611⟩,Z3647⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z6723,Z1828,Z1828⟩,⟨(R u56 Z2827 56),Z7514,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),(R Z6749 u75 75),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2885 56),(R (R Z7590 u28 28) u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4749 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5353 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),(R Z6870 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7792 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4939 u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5515,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z7064 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3505⟩,⟨⟨(R u46 Z656 46),(R Z5036 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1706 u99 99),(R (R Z5767 u109 109) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2664 u99 99),(R Z7328 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4145 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5194 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,(R Z6783 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2954 121),(R Z7628 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4799,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5395 u90 90) u109 109),Z1235,Z1235⟩,⟨Z2151,(R Z6894 u99 99),Z2151,Z2151⟩,⟨Z3335,(R Z7843 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4960 u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1554,Z5598,Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),(R (R Z5068 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z6014 u108 108),Z1750,Z1750⟩,⟨(R Z2713 u120 120),Z7400,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5242,Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z6811 u99 99),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3020 57),(R Z7708 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4867 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2258,(R Z6955 u108 108),Z2258,Z2258⟩,Z3386⟩,⟨⟨Z555,(R Z4985 u78 78),Z555,Z555⟩,⟨(R Z1600 u87 87),(R Z5652 u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2576,(R Z7204 u75 75),Z2576,Z2576⟩,Z3615⟩,⟨⟨Z783,(R (R Z5092 u20 20) u84 84),Z783,Z783⟩,⟨(R Z1790 u43 43),(R Z6614 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2767,(R Z7472 u99 99),Z2767,Z2767⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4524 u109 109),Z141,Z141⟩,⟨Z1115,(R (R Z5319 u90 90) u109 109),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R (R Z6841 u28 28) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u108 108),(R (R Z7749 u28 28) u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1393 u75 75),(R Z5472 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7009 u99 99),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3443⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z5006 u78 78),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1646,(R Z5697 u127 127),Z1646,Z1646⟩,⟨Z2620,(R (R Z7265 u75 75) u99 99),Z2620,Z2620⟩,Z3661⟩,⟨⟨(R u65 Z847 65),(R (R Z5133 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z6731 u75 75),Z1833,Z1833⟩,⟨(R u56 Z2832 56),Z7520,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4082 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,(R Z6756 u75 75),Z1894,Z1894⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7594 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4754 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5358 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6877,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z7804 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4944 u78 78) u90 90) u109 109),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1487,(R Z5531 u127 127),Z1487,Z1487⟩,⟨(R u46 Z2467 46),Z7084,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3521⟩,⟨⟨Z663,(R (R Z5046 u78 78) u127 127),Z663,Z663⟩,⟨Z1726,(R Z5785 u127 127),Z1726,Z1726⟩,⟨Z2668,(R Z7353 u28 28),Z2668,Z2668⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R (R Z4149 u20 20) u84 84),Z35,Z35⟩,⟨Z1032,(R (R Z5200 u90 90) u109 109),Z1032,Z1032⟩,⟨(R u46 Z1935 46),(R Z6789 u108 108),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2958 121),(R Z7663 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4807,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),Z5418,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6898,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3352,(R Z7851 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z499,(R Z4966 u78 78),Z499,Z499⟩,⟨Z1562,Z5613,Z1562,Z1562⟩,⟨(R u57 Z2518 57),(R Z7153 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R (R Z2718 u84 84) u120 120),Z7421,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4290 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7716 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z334,Z334⟩,⟨(R Z1364 u28 28),Z5447,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2266 u43 43),Z6965,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3413⟩,⟨⟨Z564,(R Z4991 u78 78),Z564,Z564⟩,⟨(R (R Z1605 u87 87) u127 127),Z5659,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7217 u28 28) u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1820,Z6713,Z1820,Z1820⟩,⟨(R u126 Z2803 126),(R Z7484 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3884⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4586 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1121,(R Z5330 u90 90),Z1121,Z1121⟩,⟨(R Z2024 u99 99),(R Z6852 u108 108),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3197 126),(R (R Z7753 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4923 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1439,(R (R Z5487 u109 109) u127 127),Z1439,Z1439⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z7018 u99 99) u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3452⟩,⟨⟨Z605,(R (R Z5013 u78 78) u109 109),Z605,Z605⟩,⟨Z1652,Z5710,Z1652,Z1652⟩,⟨Z2635,(R (R Z7275 u75 75) u99 99),Z2635,Z2635⟩,Z3689⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z6735,Z1837,Z1837⟩,⟨Z2838,(R Z7529 u28 28),Z2838,Z2838⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4122 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R (R Z5174 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,(R Z6762 u75 75),Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z7605 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R Z4764 u20 20) u84 84),Z270,Z270⟩,⟨(R u56 Z1202 56),(R (R Z5372 u90 90) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z7821 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z453,(R (R Z4950 u78 78) u90 90),Z453,Z453⟩,⟨Z1497,(R Z5559 u109 109),Z1497,Z1497⟩,⟨Z2489,(R Z7114 u108 108),Z2489,Z2489⟩,Z3528⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1736,(R Z5823 u109 109),Z1736,Z1736⟩,⟨(R u56 Z2677 56),(R Z7370 u99 99),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z5214 u109 109),Z1049,Z1049⟩,⟨Z1954,(R Z6799 u99 99),Z1954,Z1954⟩,⟨(R u121 Z2962 121),(R Z7689 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4825 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u108 108),(R (R Z6913 u75 75) u108 108),(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u108 108),(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u108 108)⟩,Z3359⟩,⟨⟨(R Z518 u43 43),(R (R Z4971 u78 78) u109 109),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1572,(R Z5627 u109 109),Z1572,Z1572⟩,⟨(R u121 Z2542 121),(R Z7163 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z6166,Z1760,Z1760⟩,⟨(R (R Z2741 u54 54) u61 61),Z7442,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4323,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z5269 u109 109),Z1104,Z1104⟩,⟨(R u7 Z1990 7),Z6830,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7728 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R Z5453 u127 127),Z1376,Z1376⟩,⟨(R u46 Z2300 46),(R Z6985 u99 99),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3422⟩,⟨⟨Z583,(R Z4996 u78 78),Z583,Z583⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5681 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R (R Z7244 u75 75) u108 108),Z2605,Z2605⟩,Z3641⟩,⟨⟨Z811,(R (R (R Z5107 u20 20) u84 84) u109 109),Z811,Z811⟩,⟨Z1824,Z6717,Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z7497 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4735 u78 78) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1126,(R (R Z5339 u90 90) u127 127),Z1126,Z1126⟩,⟨Z2052,Z6858,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4927 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5499,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2417,(R Z7031 u108 108),Z2417,Z2417⟩,Z3472⟩,⟨⟨Z621,(R Z5019 u78 78),Z621,Z621⟩,⟨(R u1 Z1666 1),(R Z5730 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R (R Z7288 u75 75) u108 108),Z2646,Z2646⟩,Z3703⟩,⟨⟨Z881,(R (R Z5144 u20 20) u84 84),Z881,Z881⟩,⟨Z1857,Z6740,Z1857,Z1857⟩,⟨Z2863,(R Z7557 u108 108),Z2863,Z2863⟩,(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4055 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),(R (R Z5152 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1867 u99 99),Z6745,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7584 u108 108),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4741 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5350 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R (R Z6865 u99 99) u108 108),Z2074,Z2074⟩,⟨Z3231,(R (R Z7778 u99 99) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4936 u78 78) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1461,Z5511,Z1461,Z1461⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z7049 u75 75) u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3500⟩,⟨⟨(R Z651 u109 109),(R (R Z5032 u78 78) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1695 65),(R Z5763 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,(R Z7316 u108 108),Z2661,Z2661⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4134 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5185 u20 20) u84 84),Z958,Z958⟩,⟨Z1924,(R Z6775 u108 108),Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z7616 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4793 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5390 u90 90) u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2141 46),(R Z6891 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3327,(R Z7830 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z470,(R Z4955 u78 78),Z470,Z470⟩,⟨(R u126 Z1541 126),(R Z5590 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7124 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3550⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z5859 u127 127),Z1744,Z1744⟩,⟨Z2695,(R Z7388 u108 108),Z2695,Z2695⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4171 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u87 87),(R Z5234 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1966,Z6807,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7698 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5435 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2253,(R Z6936 u28 28),Z2253,Z2253⟩,Z3382⟩,⟨⟨Z550,(R Z4980 u78 78),Z550,Z550⟩,⟨Z1580,Z5639,Z1580,Z1580⟩,⟨(R u121 Z2551 121),(R (R Z7192 u28 28) u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3611⟩,⟨⟨Z778,(R (R (R Z5086 u20 20) u84 84) u90 90),Z778,Z778⟩,⟨(R Z1787 u43 43),(R Z6412 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2761,(R Z7461 u99 99),Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4408,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R Z5313 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z6838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7740 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u75 75),Z5467,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3430⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5002 u78 78),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1640,(R Z5692 u127 127),Z1640,Z1640⟩,⟨Z2612,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2612,Z2612⟩,Z3649⟩,⟨⟨(R u65 Z840 65),(R (R Z5121 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z6724 u99 99),Z1829,Z1829⟩,⟨(R u56 Z2828 56),(R Z7515 u99 99),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4067 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z6750 u75 75),Z1871,Z1871⟩,⟨(R u56 Z2888 56),(R Z7591 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4750 u78 78) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5355 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z6872,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7798 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,Z5519,Z1475,Z1475⟩,⟨Z2459,(R Z7072 u28 28),Z2459,Z2459⟩,Z3506⟩,⟨⟨Z657,(R Z5040 u78 78),Z657,Z657⟩,⟨Z1712,Z5768,Z1712,Z1712⟩,⟨(R Z2665 u99 99),(R Z7339 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4146 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5195 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u46 Z1929 46),Z6785,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2955 121),(R Z7636 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4800,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),Z6895,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3337,(R Z7844 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u90 90),(R Z4962 u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1557,(R Z5600 u109 109),Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z7141 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R (R Z5069 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z6030,Z1752,Z1752⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7407 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4229,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨(R Z1975 u110 110),Z6813,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),(R Z7713 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4882 u109 109) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R Z5442 u127 127),Z1355,Z1355⟩,⟨Z2262,Z6959,Z2262,Z2262⟩,Z3388⟩,⟨⟨Z557,(R Z4986 u78 78),Z557,Z557⟩,⟨(R (R Z1601 u87 87) u127 127),Z5653,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7208 u75 75) u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3616⟩,⟨⟨Z791,(R (R (R Z5094 u20 20) u84 84) u109 109),Z791,Z791⟩,⟨(R Z1791 u43 43),(R (R Z6638 u99 99) u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2769,(R Z7475 u108 108),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4557 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1116,(R (R Z5326 u90 90) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z6843 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u108 108),(R (R (R Z7750 u28 28) u99 99) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1426,(R Z5482 u109 109),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7012 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3445⟩,⟨⟨(R Z598 u108 108),(R Z5008 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1649,Z5700,Z1649,Z1649⟩,⟨Z2623,(R (R Z7268 u75 75) u108 108),Z2623,Z2623⟩,Z3663⟩,⟨⟨(R u65 Z849 65),(R (R Z5136 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6732,Z1834,Z1834⟩,⟨(R u56 Z2833 56),(R Z7522 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4083 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R (R Z6757 u75 75) u99 99),Z1897,Z1897⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7595 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4758 u20 20) u84 84),Z267,Z267⟩,⟨Z1182,(R (R Z5362 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z6879 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7808 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z440,(R (R Z4945 u78 78) u90 90),Z440,Z440⟩,⟨Z1490,(R Z5534 u109 109),Z1490,Z1490⟩,⟨(R u46 Z2469 46),(R Z7091 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3522⟩,⟨⟨(R u46 Z665 46),(R Z5047 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1729,(R Z5788 u127 127),Z1729,Z1729⟩,⟨Z2669,(R (R Z7355 u28 28) u99 99),Z2669,Z2669⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4150 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5208,Z1044,Z1044⟩,⟨Z1937,Z6791,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z7668 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),Z5419,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6899,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3353⟩,⟨⟨Z514,(R Z4967 u78 78),Z514,Z514⟩,⟨Z1566,Z5615,Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R (R Z7154 u99 99) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z6134,Z1756,Z1756⟩,⟨Z2719,(R Z7430 u108 108),Z2719,Z2719⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5251,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6822 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7719 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),Z5448,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2267 u43 43),(R Z6967 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3415⟩,⟨⟨(R Z569 u28 28),(R Z4992 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1606,(R Z5664 u109 109),Z1606,Z1606⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7223 u75 75) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R Z806 u78 78),(R (R Z5102 u20 20) u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1821,(R Z6714 u75 75),Z1821,Z1821⟩,⟨(R u126 Z2806 126),Z7488,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3886⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4666,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1123,(R (R Z5332 u90 90) u109 109),Z1123,Z1123⟩,⟨Z2030,Z6855,Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R (R Z7755 u28 28) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4924 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5493 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7019 u99 99),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3469⟩,⟨⟨Z609,(R Z5014 u78 78),Z609,Z609⟩,⟨Z1656,Z5711,Z1656,Z1656⟩,⟨Z2640,(R (R Z7276 u75 75) u99 99),Z2640,Z2640⟩,Z3690⟩,⟨⟨(R u65 Z856 65),(R (R Z5141 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,Z6737,Z1838,Z1838⟩,⟨Z2839,(R Z7532 u99 99),Z2839,Z2839⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u109 109),Z6764,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2947 57),(R Z7608 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z271,(R Z4784 u90 90),Z271,Z271⟩,⟨(R Z1203 u20 20),(R (R Z5374 u90 90) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R (R Z7823 u99 99) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z456,(R (R (R Z4951 u78 78) u90 90) u127 127),Z456,Z456⟩,⟨Z1498,(R (R Z5565 u109 109) u127 127),Z1498,Z1498⟩,⟨Z2490,(R Z7118 u28 28),Z2490,Z2490⟩,Z3545⟩,⟨⟨Z705,(R (R Z5059 u20 20) u84 84),Z705,Z705⟩,⟨Z1739,(R (R Z5827 u109 109) u127 127),Z1739,Z1739⟩,⟨(R u56 Z2678 56),(R Z7377 u99 99),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4162 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z5217,Z1054,Z1054⟩,⟨Z1956,Z6800,Z1956,Z1956⟩,⟨(R u121 Z2963 121),(R (R Z7690 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4828,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6920,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3372⟩,⟨⟨(R Z519 u43 43),(R Z4972 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1574,(R Z5628 u109 109),Z1574,Z1574⟩,⟨(R u121 Z2544 121),(R Z7167 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3594⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R Z6266 u99 99),Z1761,Z1761⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7446 u28 28) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4346,Z88,Z88⟩,⟨Z1105,(R Z5276 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6832 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7734 u28 28) u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨(R u46 Z2302 46),(R Z6988 u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3424⟩,⟨⟨Z584,(R Z4997 u78 78),Z584,Z584⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5685 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2607,(R Z7246 u75 75),Z2607,Z2607⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R (R Z5108 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z6719,Z1825,Z1825⟩,⟨(R u126 Z2818 126),(R Z7502 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3907⟩⟩,⟨⟨⟨Z189,(R Z4736 u78 78),Z189,Z189⟩,⟨Z1127,(R Z5340 u90 90),Z1127,Z1127⟩,⟨Z2058,(R Z6859 u108 108),Z2058,Z2058⟩,⟨(R u126 Z3204 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z386,(R (R Z4929 u78 78) u109 109),Z386,Z386⟩,⟨(R Z1445 u84 84),(R Z5502 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2423 u43 43),(R Z7032 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3489⟩,⟨⟨Z625,(R (R Z5020 u78 78) u127 127),Z625,Z625⟩,⟨(R u1 Z1668 1),Z5732,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2648,(R Z7297 u28 28),Z2648,Z2648⟩,Z3706⟩,⟨⟨Z882,(R (R Z5146 u20 20) u84 84),Z882,Z882⟩,⟨Z1860,(R Z6741 u99 99),Z1860,Z1860⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7561 u108 108),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R (R Z4049 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4057 u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5153 u20 20) u84 84),Z897,Z897⟩,⟨(R (R Z1868 u99 99) u108 108),Z6746,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7588 u28 28),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4743 u78 78) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5351 u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R Z6867 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7780 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4937 u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5513 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,(R Z7058 u28 28),Z2454,Z2454⟩,Z3501⟩,⟨⟨Z653,(R (R Z5034 u78 78) u109 109),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5764 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u99 99),(R Z7322 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5188 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1925,Z6777,Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z7623 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4797 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5391 u90 90) u109 109),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u46 Z2147 46),Z6892,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3328,(R Z7833 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z481,(R Z4956 u78 78),Z481,Z481⟩,⟨(R (R Z1547 u78 78) u90 90),Z5594,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7126,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3563⟩,⟨⟨(R u7 Z716 7),(R (R Z5066 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5865 u127 127),Z1746,Z1746⟩,⟨Z2700,(R Z7392 u108 108),Z2700,Z2700⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4174 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u87 87),Z5237,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1969,(R Z6808 u28 28),Z1969,Z1969⟩,⟨Z3018,(R Z7701 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4864,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5436,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,(R Z6939 u99 99),Z2254,Z2254⟩,Z3384⟩,⟨⟨Z551,(R Z4981 u78 78),Z551,Z551⟩,⟨Z1582,(R Z5642 u127 127),Z1582,Z1582⟩,⟨Z2560,(R (R Z7195 u75 75) u99 99),Z2560,Z2560⟩,Z3613⟩,⟨⟨Z779,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z779,Z779⟩,⟨Z1788,(R Z6550 u28 28),Z1788,Z1788⟩,⟨Z2764,(R Z7464 u108 108),Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4430,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R Z5314 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z6839 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7741 u28 28) u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u75 75),Z5469,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7002 u99 99),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3437⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5004 u78 78) u109 109),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1643,Z5693,Z1643,Z1643⟩,⟨Z2613,(R (R Z7258 u75 75) u99 99),Z2613,Z2613⟩,Z3651⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6725,Z1831,Z1831⟩,⟨(R u56 Z2829 56),Z7517,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4075 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,(R Z6753 u75 75),Z1874,Z1874⟩,⟨(R u56 Z2897 56),(R Z7592 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4751 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5356 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),(R Z6874 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R (R Z7799 u99 99) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4941 u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5520 u127 127),Z1476,Z1476⟩,⟨Z2461,(R Z7075 u99 99),Z2461,Z2461⟩,Z3517⟩,⟨⟨(R u46 Z659 46),(R Z5042 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1715,(R Z5773 u127 127),Z1715,Z1715⟩,⟨Z2666,(R Z7346 u99 99),Z2666,Z2666⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4147 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u87 87),(R Z5196 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1931,(R Z6786 u99 99),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7639 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4802,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5403 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2160 u58 58),Z6896,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,(R Z7845 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4964 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1559,(R Z5609 u109 109),Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R Z7145 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R (R Z5071 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,Z6032,Z1753,Z1753⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7413 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4231,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z5246 u127 127),Z1079,Z1079⟩,⟨(R Z1976 u110 110),(R Z6814 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3029 57),(R (R Z7714 u99 99) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4894,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨(R Z2264 u43 43),(R Z6961 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3390⟩,⟨⟨Z559,(R Z4989 u78 78),Z559,Z559⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5655 u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7211 u75 75) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3617⟩,⟨⟨Z802,(R (R Z5095 u20 20) u84 84),Z802,Z802⟩,⟨Z1818,(R Z6646 u99 99),Z1818,Z1818⟩,⟨Z2770,(R Z7479 u108 108),Z2770,Z2770⟩,Z3882⟩⟩,⟨⟨⟨Z163,(R Z4558 u109 109),Z163,Z163⟩,⟨Z1118,(R Z5327 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7751 u28 28) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4921 u78 78) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,(R Z5484 u109 109),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7016 u99 99),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3446⟩,⟨⟨Z599,(R Z5010 u78 78),Z599,Z599⟩,⟨Z1650,(R Z5704 u127 127),Z1650,Z1650⟩,⟨Z2632,(R (R Z7273 u75 75) u99 99),Z2632,Z2632⟩,Z3665⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,Z6733,Z1835,Z1835⟩,⟨(R u56 Z2834 56),(R Z7525 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4114 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5172 u20 20) u84 84),Z917,Z917⟩,⟨Z1898,(R Z6759 u75 75),Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z7596 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R (R (R Z4760 u20 20) u84 84) u109 109),Z268,Z268⟩,⟨(R u56 Z1191 56),(R Z5363 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2105 u43 43),(R Z6884 u75 75),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3318,(R Z7812 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z446,(R (R Z4946 u78 78) u90 90),Z446,Z446⟩,⟨Z1495,(R Z5543 u109 109),Z1495,Z1495⟩,⟨Z2472,(R Z7097 u28 28),Z2472,Z2472⟩,Z3524⟩,⟨⟨(R u46 Z667 46),(R Z5049 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1734,(R Z5817 u109 109),Z1734,Z1734⟩,⟨(R u56 Z2671 56),(R (R Z7358 u28 28) u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4152 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨Z1951,Z6794,Z1951,Z1951⟩,⟨(R u121 Z2960 121),(R (R Z7669 u99 99) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4812 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5421,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u110 110),Z6900,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3355⟩,⟨⟨(R Z515 u43 43),(R Z4968 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1569,(R Z5616 u127 127),Z1569,Z1569⟩,⟨(R u121 Z2538 121),(R Z7155 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z6158,Z1757,Z1757⟩,⟨Z2735,(R Z7437 u99 99),Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5254,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6825 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z7723 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z5449,Z1369,Z1369⟩,⟨(R u46 Z2297 46),(R Z6978 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3417⟩,⟨⟨(R Z571 u28 28),(R (R Z4994 u78 78) u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1614,Z5666,Z1614,Z1614⟩,⟨Z2598,(R Z7240 u75 75),Z2598,Z2598⟩,Z3633⟩,⟨⟨(R Z808 u78 78),(R (R Z5104 u20 20) u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1822,Z6715,Z1822,Z1822⟩,⟨(R u126 Z2807 126),(R Z7491 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3895⟩⟩,⟨⟨⟨Z182,(R Z4730 u127 127),Z182,Z182⟩,⟨Z1124,(R Z5334 u90 90),Z1124,Z1124⟩,⟨(R u56 Z2036 56),(R Z6856 u99 99),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3200 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4925 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5495,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7023 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3470⟩,⟨⟨Z615,(R Z5015 u78 78),Z615,Z615⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨Z2643,(R (R Z7283 u75 75) u108 108),Z2643,Z2643⟩,Z3691⟩,⟨⟨Z864,(R (R Z5142 u20 20) u84 84),Z864,Z864⟩,⟨Z1839,(R Z6738 u28 28),Z1839,Z1839⟩,⟨Z2840,(R Z7547 u99 99),Z2840,Z2840⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z5178 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1920,Z6771,Z1920,Z1920⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7613 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z272,(R Z4785 u90 90),Z272,Z272⟩,⟨Z1222,(R Z5376 u90 90),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6888,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,(R Z7825 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z459,(R Z4952 u78 78),Z459,Z459⟩,⟨Z1499,(R Z5571 u127 127),Z1499,Z1499⟩,⟨Z2500,Z7120,Z2500,Z2500⟩,Z3546⟩,⟨⟨(R u7 Z707 7),(R (R Z5060 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R Z5830 u109 109),Z1740,Z1740⟩,⟨Z2680,(R Z7378 u99 99),Z2680,Z2680⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4165 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5221 u127 127),Z1056,Z1056⟩,⟨Z1957,Z6801,Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z7692 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4837 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108),(R Z6922 u28 28),(R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108),(R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108)⟩,Z3373⟩,⟨⟨Z546,(R Z4977 u78 78),Z546,Z546⟩,⟨Z1577,(R Z5630 u109 109),Z1577,Z1577⟩,⟨(R u121 Z2547 121),(R Z7168 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩,⟨⟨Z758,(R (R (R Z5081 u20 20) u84 84) u90 90),Z758,Z758⟩,⟨Z1762,Z6358,Z1762,Z1762⟩,⟨Z2749,(R Z7448 u28 28),Z2749,Z2749⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4350,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z5286 u109 109),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z6834,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7736 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1385,(R Z5456 u109 109),Z1385,Z1385⟩,⟨(R u46 Z2304 46),(R Z6992 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3425⟩,⟨⟨Z586,(R Z4998 u78 78),Z586,Z586⟩,⟨Z1633,(R (R Z5686 u109 109) u127 127),Z1633,Z1633⟩,⟨Z2608,(R Z7247 u75 75),Z2608,Z2608⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R Z5116 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,Z6720,Z1826,Z1826⟩,⟨Z2825,(R Z7505 u99 99),Z2825,Z2825⟩,Z3915⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4737 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1128,(R Z5342 u90 90),Z1128,Z1128⟩,⟨Z2061,Z6862,Z2061,Z2061⟩,⟨(R u126 Z3206 126),(R Z7769 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4930 u78 78),Z387,Z387⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5505 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2424 u43 43),(R Z7038 u75 75),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3491⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5029 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7300 u99 99),Z2652,Z2652⟩,Z3708⟩,⟨⟨Z884,(R (R (R Z5147 u20 20) u84 84) u127 127),Z884,Z884⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),(R Z7568 u28 28),(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,(R (R (R Z4050 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4058 u78 78) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R Z5155 u20 20) u84 84),Z909,Z909⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6748 u75 75),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u56 Z2884 56),(R Z7589 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4747 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5352 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,(R Z6868 u99 99),Z2078,Z2078⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7787 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4938 u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5514,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),(R Z7061 u99 99),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3503⟩,⟨⟨Z654,(R (R (R Z5035 u78 78) u109 109) u127 127),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5766 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u99 99),(R Z7325 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4142 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5193 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u46 Z1926 46),Z6779,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2953 121),(R Z7627 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R (R Z4798 u90 90) u127 127),Z296,Z296⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5392 u90 90) u109 109),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2149 46),Z6893,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3333,(R Z7839 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4958 u78 78) u109 109),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,(R Z5597 u127 127),Z1553,Z1553⟩,⟨Z2507,(R Z7128 u28 28),Z2507,Z2507⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R (R Z5067 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R Z6002 u99 99),Z1749,Z1749⟩,⟨Z2706,(R Z7394 u108 108),Z2706,Z2706⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4182 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u87 87),(R Z5239 u109 109),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1971 u110 110),Z6810,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3019 57),(R Z7705 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5437,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z6942 u108 108),Z2256,Z2256⟩,Z3385⟩,⟨⟨Z553,(R (R Z4983 u78 78) u109 109),Z553,Z553⟩,⟨Z1591,Z5643,Z1591,Z1591⟩,⟨Z2570,(R (R Z7198 u75 75) u108 108),Z2570,Z2570⟩,Z3614⟩,⟨⟨Z780,(R (R Z5091 u20 20) u84 84),Z780,Z780⟩,⟨(R Z1789 u43 43),(R Z6602 u99 99),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2766,(R (R Z7470 u99 99) u108 108),Z2766,Z2766⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5317 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z6840 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3118 u108 108),(R (R Z7744 u28 28) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u75 75),Z5471,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7005 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3441⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5005 u78 78),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1644,Z5696,Z1644,Z1644⟩,⟨Z2619,(R (R Z7261 u75 75) u108 108),Z2619,Z2619⟩,Z3653⟩,⟨⟨(R u65 Z845 65),(R (R Z5132 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R Z6727 u108 108),Z1832,Z1832⟩,⟨(R u56 Z2830 56),(R Z7518 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4081 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5168 u20 20) u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R Z6754 u28 28) u75 75),Z1893,Z1893⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z7593 u28 28) u108 108),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5357 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),Z6876,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3303 126),(R Z7801 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4942 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z5524 u109 109),Z1481,Z1481⟩,⟨Z2463,(R Z7078 u108 108),Z2463,Z2463⟩,Z3519⟩,⟨⟨(R u46 Z661 46),(R Z5043 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1723,(R Z5778 u127 127),Z1723,Z1723⟩,⟨(R u56 Z2667 56),(R Z7349 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4148 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5197 u90 90),Z1023,Z1023⟩,⟨(R u46 Z1933 46),Z6788,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2957 121),(R Z7650 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4803,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),(R (R Z5407 u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z6897 u108 108),Z2171,Z2171⟩,⟨Z3351,(R Z7849 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4965 u78 78) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1560,Z5611,Z1560,Z1560⟩,⟨(R u57 Z2516 57),(R Z7148 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z6074 u99 99),Z1754,Z1754⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7419 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4274 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z1977,Z6816,Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R Z7715 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4904 u20 20) u78 78) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1363 u28 28),(R Z5446 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2265 u43 43),(R Z6964 u99 99),(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3412⟩,⟨⟨Z561,(R (R Z4990 u78 78) u127 127),Z561,Z561⟩,⟨(R (R Z1604 u87 87) u127 127),Z5656,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2584 u58 58),(R Z7216 u75 75),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3619⟩,⟨⟨Z803,(R (R Z5098 u20 20) u84 84),Z803,Z803⟩,⟨Z1819,(R Z6674 u108 108),Z1819,Z1819⟩,⟨Z2771,(R Z7483 u108 108),Z2771,Z2771⟩,Z3883⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4582,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1119,(R Z5328 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z6849 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7752 u28 28) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4922 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1430,(R Z5486 u109 109),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7017 u99 99),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3449⟩,⟨⟨Z602,(R (R Z5011 u78 78) u127 127),Z602,Z602⟩,⟨Z1651,(R Z5709 u109 109),Z1651,Z1651⟩,⟨Z2634,(R (R (R Z7274 u75 75) u99 99) u108 108),Z2634,Z2634⟩,Z3670⟩,⟨⟨(R u65 Z853 65),(R (R Z5138 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6734,Z1836,Z1836⟩,⟨Z2836,(R (R Z7527 u28 28) u108 108),Z2836,Z2836⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,(R (R Z5173 u20 20) u84 84),Z928,Z928⟩,⟨Z1900,(R (R Z6760 u75 75) u108 108),Z1900,Z1900⟩,⟨(R u57 Z2941 57),(R Z7601 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R Z4762 u20 20) u84 84),Z269,Z269⟩,⟨(R u56 Z1197 56),(R (R Z5365 u90 90) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6885,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3319,(R (R Z7819 u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z452,(R (R Z4947 u78 78) u90 90),Z452,Z452⟩,⟨Z1496,(R Z5550 u127 127),Z1496,Z1496⟩,⟨Z2488,(R Z7103 u108 108),Z2488,Z2488⟩,Z3525⟩,⟨⟨(R u46 Z670 46),(R (R Z5056 u78 78) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1735,(R Z5821 u109 109),Z1735,Z1735⟩,⟨(R u56 Z2672 56),(R Z7366 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,Z5212,Z1047,Z1047⟩,⟨Z1953,Z6795,Z1953,Z1953⟩,⟨(R u121 Z2961 121),(R Z7688 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4816,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5423 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6910 u75 75) u99 99),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3357⟩,⟨⟨(R Z517 u43 43),(R Z4969 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1571,(R Z5626 u109 109),Z1571,Z1571⟩,⟨(R u121 Z2541 121),(R Z7159 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z6162,Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7440 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4321,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5260 u109 109),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z6829 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7727 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5450,Z1372,Z1372⟩,⟨(R u46 Z2299 46),(R Z6982 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3420⟩,⟨⟨(R Z572 u28 28),(R Z4995 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5668,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R (R Z7241 u75 75) u99 99),Z2602,Z2602⟩,Z3635⟩,⟨⟨Z809,(R (R Z5105 u20 20) u84 84),Z809,Z809⟩,⟨Z1823,Z6716,Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R Z7494 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨Z185,(R (R (R Z4733 u20 20) u78 78) u84 84),Z185,Z185⟩,⟨Z1125,(R Z5338 u90 90),Z1125,Z1125⟩,⟨(R u56 Z2047 56),Z6857,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3201 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4926 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1443 u90 90),(R Z5498 u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,(R Z7027 u108 108),Z2401,Z2401⟩,Z3471⟩,⟨⟨Z620,(R Z5017 u78 78),Z620,Z620⟩,⟨(R u1 Z1663 1),(R Z5716 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R (R Z7287 u75 75) u108 108),Z2644,Z2644⟩,Z3696⟩,⟨⟨Z873,(R (R Z5143 u20 20) u84 84),Z873,Z873⟩,⟨Z1856,Z6739,Z1856,Z1856⟩,⟨Z2851,(R (R Z7548 u99 99) u108 108),Z2851,Z2851⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z5181 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u109 109),(R Z6772 u99 99),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2949 121),(R (R Z7614 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,(R Z4789 u90 90),Z289,Z289⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5380 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6889,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3325,(R (R Z7827 u99 99) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z462,(R Z4953 u78 78),Z462,Z462⟩,⟨(R u126 Z1530 126),(R Z5576 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7121 u99 99),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3547⟩,⟨⟨(R u7 Z710 7),(R (R Z5062 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R (R Z5837 u109 109) u127 127),Z1741,Z1741⟩,⟨(R u56 Z2683 56),(R (R Z7379 u99 99) u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4166 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,Z5222,Z1058,Z1058⟩,⟨Z1962,(R Z6802 u108 108),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4851 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),Z5431,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108),(R Z6925 u99 99),(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108),(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108)⟩,Z3375⟩,⟨⟨Z547,(R (R Z4978 u78 78) u127 127),Z547,Z547⟩,⟨Z1578,(R (R Z5631 u109 109) u127 127),Z1578,Z1578⟩,⟨(R u121 Z2548 121),(R (R Z7181 u75 75) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨Z770,(R (R (R Z5082 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨Z1763,Z6360,Z1763,Z1763⟩,⟨Z2755,(R (R Z7449 u28 28) u108 108),Z2755,Z2755⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4362,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z5288 u109 109),Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R Z6835 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7737 u28 28) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u75 75),Z5458,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2306,(R (R Z6994 u28 28) u99 99),Z2306,Z2306⟩,Z3427⟩,⟨⟨Z589,(R Z5000 u78 78),Z589,Z589⟩,⟨Z1637,Z5688,Z1637,Z1637⟩,⟨Z2610,(R (R (R Z7250 u28 28) u75 75) u99 99),Z2610,Z2610⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R (R Z5117 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z6721 u28 28),Z1827,Z1827⟩,⟨(R u56 Z2826 56),(R Z7512 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3923⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4738 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5344 u90 90) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,(R Z6863 u99 99),Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R Z7772 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4933 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5508 u127 127),Z1447,Z1447⟩,⟨(R u107 Z2432 107),(R Z7042 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3495⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5030 u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5761 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z7303 u108 108),Z2657,Z2657⟩,Z3725⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6743,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z7578 u28 28),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R (R (R Z4051 u20 20) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26339 ok26339)
