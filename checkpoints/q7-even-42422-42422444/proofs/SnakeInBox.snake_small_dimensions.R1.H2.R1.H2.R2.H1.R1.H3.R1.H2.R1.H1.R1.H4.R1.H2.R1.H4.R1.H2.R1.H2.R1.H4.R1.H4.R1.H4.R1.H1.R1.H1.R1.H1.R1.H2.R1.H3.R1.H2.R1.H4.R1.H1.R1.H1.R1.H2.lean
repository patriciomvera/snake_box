import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s19738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008926169741606964) (lf 90117) (lf 90117)) (node (lf 12550824099) (lf 101166210138134) (lf 12550824099) (lf 12550824099)) (lf 1843297) (lf 83571944243224)) (node (node (lf 1187975) (lf 101164465094664) (lf 1187975) (lf 1187975)) (node (lf 140200551833775) (lf 7231916400593078714404) (lf 140200551833775) (lf 140200551833775)) (lf 8523800679) (lf 9060679782)) (node (node (lf 119859250946194) (lf 891809487940616200) (lf 119859250946194) (lf 119859250946194)) (lf 40136939708425) (lf 3178773) (lf 105565330604086)) (node (node (lf 100066766635142) (lf 792714901499068436) (lf 100066766635142) (lf 100066766635142)) (lf 14698569875) (lf 3244369) (lf 1144014369366392872))) (node (node (node (lf 1335431) (lf 918834387595395126) (lf 1335431) (lf 1335431)) (node (lf 135802505339063) (lf 891817184522125334) (lf 135802505339063) (lf 135802505339063)) (lf 123709890896033) (lf 14228185172)) (node (node (lf 14027202705) (lf 999880487445102600) (lf 14027202705) (lf 14027202705)) (node (lf 106115691389105) (lf 936849888703545382) (lf 106115691389105) (lf 106115691389105)) (lf 1711434936395595868) (lf 6863008534118911098904)) (node (node (lf 12819095707) (lf 999906875724562440) (lf 12819095707) (lf 12819095707)) (lf 44535388872717) (lf 3326241) (lf 139650460008506)) (node (node (lf 26941055082509) (lf 7305649324896429572116) (lf 26941055082509) (lf 26941055082509)) (lf 2023623) (lf 3490145) (lf 1144034160575987752))) (node (node (node (lf 10000375941) (lf 1144019866924679232) (lf 10000375941) (lf 10000375941)) (node (lf 1414197357163462682) (lf 7305793443383040573466) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 7315497005) (lf 119855827861544)) (node (node (lf 10182981044251920580612) (lf 101165404733448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4765294659) (lf 8191237171017337569328) (lf 4765294659) (lf 4765294659)) (lf 17249067201) (lf 12885426216)) (node (node (lf 1008911880453079192) (lf 747674506507763724) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6375989319) (lf 3391797) (lf 123158993305676)) (node (node (lf 3288719399) (lf 7305766418486741418004) (lf 3288719399) (lf 3288719399)) (lf 14967070875) (lf 3473785) (lf 954857685848326188))) (node (node (node (lf 9740205143286557491204) (lf 123153356210272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35738356244527) (lf 855785095008075808) (lf 35738356244527) (lf 35738356244527)) (lf 1007667) (lf 9060532276)) (node (node (lf 18143619751945) (lf 747687700647411720) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 7674737351848366751806) (lf 117111747289283) (lf 117111747289283)) (lf 3211529) (lf 123156845821996)) (node (node (lf 10773096719422698307588) (lf 828753600296828940) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 15101206733) (lf 3440961) (lf 17046683750)) (node (node (lf 1369121227842879528) (lf 738678302235164694) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1826911) (lf 3506559) (lf 1008911876090232884)))) (node (node (node (node (lf 155659) (lf 139646433280052) (lf 155659) (lf 155659)) (node (lf 1387172460461703204) (lf 999890383049900054) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1585320401457348688) (lf 1105960)) (node (node (lf 1302663) (lf 999876089398525960) (lf 1302663) (lf 1302663)) (node (lf 9371810785588751548574) (lf 891813892295540772) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 17114783927) (lf 102264782405656)) (node (node (lf 2214846487) (lf 107764488110088) (lf 2214846487) (lf 2214846487)) (lf 1477224663142154248) (lf 3227927) (lf 123157516910646)) (node (node (lf 22542605918217) (lf 936830091722407956) (lf 22542605918217) (lf 22542605918217)) (lf 12544308434414017740820) (lf 3391829) (lf 1144016568389681192))) (node (node (node (lf 1597603) (lf 9371900852629469298742) (lf 1597603) (lf 1597603)) (node (lf 1107989974287311014) (lf 999906875724562454) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 141302345375905) (lf 15033491552)) (node (node (lf 1812111379) (lf 90162369576968) (lf 1812111379) (lf 1812111379)) (node (lf 106115557171361) (lf 7305793449980110340134) (lf 106115557171361) (lf 106115557171361)) (lf 17181671612) (lf 7084387477402337886232)) (node (node (lf 1318945) (lf 108859033698312) (lf 1318945) (lf 1318945)) (lf 14832771277) (lf 3227941) (lf 119859653066816)) (node (node (lf 1351139265060642852) (lf 7305658332095684329492) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 1843353) (lf 3195245) (lf 819749693805723692))) (node (node (node (lf 13221666949) (lf 954868680964603968) (lf 13221666949) (lf 13221666949)) (node (lf 12685107355) (lf 6125057710773940551712) (lf 12685107355) (lf 12685107355)) (lf 1648378493358686254) (lf 819749693805658123)) (node (node (lf 116558434312338) (lf 999883785980035080) (lf 116558434312338) (lf 116558434312338)) (node (lf 1614019) (lf 936853188446388286) (lf 1614019) (lf 1614019)) (lf 3162371) (lf 14630469672)) (node (node (lf 2617548835) (lf 936825693675896844) (lf 2617548835) (lf 2617548835)) (lf 14027448519) (lf 3522869) (lf 119860995244116)) (node (node (lf 7449468967) (lf 882786898207604756) (lf 7449468967) (lf 7449468967)) (lf 6241869909) (lf 3219847) (lf 864791188308672564))) (node (node (node (lf 221195) (lf 747687706351681572) (lf 221195) (lf 221195)) (node (lf 69823350956063) (lf 999900283084193824) (lf 69823350956063) (lf 69823350956063)) (lf 111830139851395718072385586) (lf 1008906381149601846)) (node (node (lf 12416458905) (lf 999889283538255880) (lf 12416458905) (lf 12416458905)) (lf 117111747289221) (lf 3326217) (lf 12214255668)) (node (node (lf 1368103) (lf 7231916387398939181068) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 3195205) (lf 1144008871808172072)) (node (node (lf 11879686289) (lf 855771894291628054) (lf 11879686289) (lf 11879686289)) (lf 12913153249393756454942) (lf 9060024331) (lf 112155286896692)))) (node (node (node (node (lf 548883) (lf 8264979114614571089974) (lf 548883) (lf 548883)) (node (lf 30239992635415) (lf 936845484885409814) (lf 30239992635415) (lf 30239992635415)) (lf 15101321437) (lf 1105972)) (node (node (lf 1695903) (lf 720657306387382280) (lf 1695903) (lf 1695903)) (node (lf 1581121) (lf 7674737337554715590692) (lf 1581121) (lf 1581121)) (lf 206716307161204) (lf 119856968712216)) (node (node (lf 4228112411) (lf 12348932104) (lf 4228112411) (lf 4228112411)) (lf 1794253) (lf 3162395) (lf 105565599039546)) (node (node (lf 1333088032240467976) (lf 7674539170375017906196) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14832804037) (lf 3391835) (lf 954875276826345512))) (node (node (node (lf 1409359877) (lf 1144014369366933558) (lf 1409359877) (lf 1409359877)) (node (lf 105565532897432) (lf 6125039693076896153626) (lf 105565532897432) (lf 105565532897432)) (lf 1613989) (lf 1106040)) (node (node (lf 12013707411) (lf 104457765568520) (lf 12013707411) (lf 12013707411)) (node (lf 141300197695649) (lf 7674737338654227218470) (lf 141300197695649) (lf 141300197695649)) (lf 14093884496544902529086) (lf 83569729404952)) (node (node (lf 1297071879269629976) (lf 5903624713299868942348) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 121510062301381) (lf 3457321) (lf 139650862661696)) (node (node (lf 12684992677) (lf 7231916391796985692180) (lf 12684992677) (lf 12684992677)) (lf 12765696389844770185298) (lf 3482023) (lf 1008900880973856812))) (node (node (node (lf 188423) (lf 1144019866925072448) (lf 188423) (lf 188423)) (node (lf 12550824091) (lf 6494001599448057430048) (lf 12550824091) (lf 12550824091)) (lf 2105553) (lf 94567060668460)) (node (node (lf 84022336846697872777953286) (lf 792721498568917000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1728707) (lf 936856486981271620) (lf 1728707) (lf 1728707)) (lf 3252619) (lf 11543150636)) (node (node (lf 12013838499) (lf 693631315811188748) (lf 12013838499) (lf 12013838499)) (lf 1712209) (lf 3522871) (lf 139652204838996)) (node (node (lf 12819243183) (lf 8191291198819703324692) (lf 12819243183) (lf 12819243183)) (lf 6241820749) (lf 3441021) (lf 1144014369366392884))) (node (node (node (lf 94567664820356) (lf 936856482887630916) (lf 94567664820356) (lf 94567664820356)) (node (lf 106115691405495) (lf 8191237162221244547104) (lf 106115691405495) (lf 106115691405495)) (lf 16510501042) (lf 981886979388424203)) (node (node (lf 10404224882845061103626) (lf 882796790993436680) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 56629748359235) (lf 3260685) (lf 13690830900)) (node (node (lf 56628540153895) (lf 891813890684928012) (lf 56628540153895) (lf 56628540153895)) (lf 6107586579) (lf 3260743) (lf 112155286732840)) (node (node (lf 3691421747) (lf 999887084514967574) (lf 3691421747) (lf 3691421747)) (lf 140202833862875) (lf 119855827861515) (lf 1008918473160097844)))) (node (node (node (node (lf 1204357) (lf 8265006136212335362102) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 108863999754262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321377) (lf 12885426187)) (node (node (lf 11879456909) (lf 855765297221763080) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047604256) (lf 7674638259462424887334) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1007675) (lf 83566373699608)) (node (node (lf 6375858207) (lf 999903577189629960) (lf 6375858207) (lf 6375858207)) (lf 119860593524930) (lf 3178785) (lf 119859250413626)) (node (node (lf 1532079) (lf 7305631310497920057364) (lf 1532079) (lf 1532079)) (lf 1827027) (lf 3318163) (lf 116555078336552))) (node (node (node (lf 2483134469) (lf 1144016568389795898) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 747682207921127450) (lf 1531963) (lf 1531963)) (lf 65427854647335) (lf 100064618266664)) (node (node (lf 1220629) (lf 122052099096584) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595480224) (lf 891813893100847152) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1153061708849987774) (lf 11543085096)) (node (node (lf 106113677861009) (lf 7305577262904345001996) (lf 106113677861009) (lf 106113677861009)) (lf 990906280989720716) (lf 3211569) (lf 15033172040)) (node (node (lf 103915728511117) (lf 855785094202769428) (lf 103915728511117) (lf 103915728511117)) (lf 14967087323) (lf 3375481) (lf 9371765739143089799212))) (node (node (node (lf 1630343) (lf 9371927890719907987540) (lf 1630343) (lf 1630343)) (node (lf 12953559213) (lf 7674593220167616217120) (lf 12953559213) (lf 12953559213)) (lf 1007735) (lf 112155286732811)) (node (node (lf 1253401) (lf 891800691847462920) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 108864000081990) (lf 46734412161093) (lf 46734412161093)) (lf 3514795) (lf 11543314476)) (node (node (lf 24741763391523) (lf 7674566187574735667212) (lf 24741763391523) (lf 24741763391523)) (lf 1513254010252525640) (lf 3522875) (lf 15033221216)) (node (node (lf 1450033) (lf 882790193923571734) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3359103) (lf 102262634922036))) (node (node (node (lf 385035) (lf 720652908340805640) (lf 385035) (lf 385035)) (node (lf 140200686117023) (lf 828753601907441700) (lf 140200686117023) (lf 140200686117023)) (lf 2023543) (lf 116557293224020)) (node (node (lf 120409073868947) (lf 91266847391752) (lf 120409073868947) (lf 120409073868947)) (lf 12027736546106405347334) (lf 3244303) (lf 835636)) (node (node (lf 88858040197222780681601030) (lf 7674728317161321299980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1794259) (lf 3490121) (lf 837769590141796392)) (node (node (lf 3959873587) (lf 891802890870751254) (lf 3959873587) (lf 3959873587)) (lf 14967070879) (lf 83571943735320) (lf 1008922871206674484))))) (node (node (node (node (node (lf 155653) (lf 123153356161076) (lf 155653) (lf 155653)) (node (lf 12550824083) (lf 882796790993436694) (lf 12550824083) (lf 12550824083)) (lf 53332690051105) (lf 83571944390680)) (node (node (lf 1302673) (lf 882782497342062600) (lf 1302673) (lf 1302673)) (node (lf 140200551833759) (lf 7305703376888051138596) (lf 140200551833759) (lf 140200551833759)) (lf 8523800631) (lf 10200875032)) (node (node (lf 981886983952621714) (lf 936845484885409800) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535120453641) (lf 3195157) (lf 112162400469046)) (node (node (lf 100067236438150) (lf 101165002047508) (lf 100067236438150) (lf 100067236438150)) (lf 1744981) (lf 3293521) (lf 864793387331960872))) (node (node (node (lf 1597575) (lf 9371864823832450269238) (lf 1597575) (lf 1597575)) (node (lf 855785096552530086) (lf 999903577189629974) (lf 855785096552530086) (lf 855785096552530086)) (lf 17248821457) (lf 14227767307)) (node (node (lf 936845490254913676) (lf 81371242594312) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106115691389089) (lf 999900283486847014) (lf 106115691389089) (lf 106115691389089)) (lf 2105565) (lf 7084369463003828371480)) (node (node (lf 14966579355) (lf 107759522054152) (lf 14966579355) (lf 14966579355)) (lf 12249124504285802504260) (lf 3359011) (lf 12885491776)) (node (node (lf 59926672416805) (lf 7674584206371291693076) (lf 59926672416805) (lf 59926672416805)) (lf 135254830104774) (lf 3514795) (lf 123153356161064))) (node (node (node (lf 11074117765) (lf 7822338327135587500096) (lf 11074117765) (lf 11074117765)) (node (lf 12819341499) (lf 7674728324857902694426) (lf 12819341499) (lf 12819341499)) (lf 200118431744044) (lf 119852807553035)) (node (node (lf 83418980840614172431630340) (lf 882790193923571720) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5570617411) (lf 7674737344151785357360) (lf 5570617411) (lf 5570617411)) (lf 2105569) (lf 589864)) (node (node (lf 1008911880453079184) (lf 101164465176588) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 7449731143) (lf 3424565) (lf 13691043916)) (node (node (lf 4228259887) (lf 7305793440084505690132) (lf 4228259887) (lf 4228259887)) (lf 999920078253867162) (lf 3506553) (lf 954857687056285740))) (node (node (node (lf 9740205152082650513412) (lf 1144037459111116896) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 69823350956091) (lf 882806692772347936) (lf 69823350956091) (lf 69823350956091)) (lf 811091) (lf 9060679732)) (node (node (lf 101715631349909) (lf 101166075904008) (lf 101715631349909) (lf 101715631349909)) (node (lf 13758931139) (lf 8191291225207982391364) (lf 13758931139) (lf 13758931139)) (lf 3227913) (lf 11543560236)) (node (node (lf 11611185315) (lf 7231871351402665394188) (lf 11611185315) (lf 11611185315)) (lf 14027432081) (lf 3506497) (lf 17046683768)) (node (node (lf 1369129474381430824) (lf 747685501624123414) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 69825498701915) (lf 3539327) (lf 105559961894964)))) (node (node (node (node (lf 286731) (lf 139646433427508) (lf 286731) (lf 286731)) (node (lf 1387172460461703188) (lf 101166881308694) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1585320401457348640) (lf 11543085063)) (node (node (lf 1433735) (lf 76973196017672) (lf 1433735) (lf 1433735)) (node (lf 9371810785588751483038) (lf 936849888569327652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2023607) (lf 105563317338136)) (node (node (lf 4228128799) (lf 108863999754248) (lf 4228128799) (lf 4228128799)) (lf 1477224663142137864) (lf 3277079) (lf 12214648886)) (node (node (lf 26940786663433) (lf 999880487445118996) (lf 26940786663433) (lf 26940786663433)) (lf 12544308438262509764628) (lf 3490133) (lf 954868679756480552))) (node (node (node (lf 873787397950718084) (lf 1008906380142968886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1107989974220161190) (lf 107759522054166) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9445746397716005126304) (lf 1106022)) (node (node (lf 3422724115) (lf 91262015422472) (lf 3422724115) (lf 3422724115)) (node (lf 106115557105825) (lf 7674728331454972461094) (lf 106115557105825) (lf 106115557105825)) (lf 2089087) (lf 837753098406936600)) (node (node (lf 35736342749209) (lf 114356591919112) (lf 35736342749209) (lf 35736342749209)) (lf 14027432077) (lf 3162407) (lf 123158187999296)) (node (node (lf 1351139264859242508) (lf 7674593213570546450452) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 15101239449) (lf 3162479) (lf 94562832252972))) (node (node (node (lf 13221798021) (lf 9371900858127027437632) (lf 13221798021) (lf 13221798021)) (node (lf 12819325107) (lf 828752502127362080) (lf 12819325107) (lf 12819325107)) (lf 1648386740299874350) (lf 837764092583575563)) (node (node (lf 954846693886673028) (lf 84669777526792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161584323) (lf 999903583229689918) (lf 14161584323) (lf 14161584323)) (lf 3187075) (lf 15033172008)) (node (node (lf 10699552943005363372067) (lf 76973196099596) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 14966989007) (lf 3359031) (lf 123159530176596)) (node (node (lf 7449600047) (lf 7674737328758622568468) (lf 7449600047) (lf 7449600047)) (lf 6241869901) (lf 3375485) (lf 100060390408244))) (node (node (node (lf 1206988890263601156) (lf 882796794684669990) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 69823216705591) (lf 7305766425083811184672) (lf 69823216705591) (lf 69823216705591)) (lf 2023635) (lf 100064618659894)) (node (node (lf 101165808427156) (lf 792724797103849480) (lf 101165808427156) (lf 101165808427156)) (lf 13758931077) (lf 3178765) (lf 12482723892)) (node (node (lf 30239321546787) (lf 7305703363693911605260) (lf 30239321546787) (lf 30239321546787)) (lf 6107603027) (lf 3342661) (lf 100059182432296)) (node (node (lf 12953460881) (lf 882793492458504214) (lf 12953460881) (lf 12953460881)) (lf 12913288357932668928030) (lf 100064618266635) (lf 123151745351732)))) (node (node (node (node (lf 548899) (lf 837769594302578742) (lf 548899) (lf 548899)) (node (lf 34638307581975) (lf 999895880608120854) (lf 34638307581975) (lf 34638307581975)) (lf 123710025212113) (lf 425995)) (node (node (lf 1695919) (lf 747678904554258440) (lf 1695919) (lf 1695919)) (node (lf 35738356162593) (lf 828759099599880230) (lf 35738356162593) (lf 35738356162593)) (lf 25233924212) (lf 10201382936)) (node (node (lf 6375596059) (lf 882809985133166600) (lf 6375596059) (lf 6375596059)) (lf 1695939) (lf 3195163) (lf 12482838586)) (node (node (lf 1333091880732491784) (lf 6493974571253223391252) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14832803989) (lf 3440987) (lf 981896874993221672))) (node (node (node (lf 2483101701) (lf 864793387868880954) (lf 2483101701) (lf 2483101701)) (node (lf 12416630936) (lf 7305631313796454940698) (lf 12416630936) (lf 12416630936)) (lf 1605796) (lf 983051)) (node (node (lf 14161191059) (lf 107756703105032) (lf 14161191059) (lf 14161191059)) (node (lf 141300197630113) (lf 8191246172719034187814) (lf 141300197630113) (lf 141300197630113)) (lf 14093884496544902398014) (lf 83570937364504)) (node (node (lf 1297089471455674392) (lf 6493920523659648335884) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 114912724033677) (lf 3391789) (lf 13690830920)) (node (node (lf 11611185293) (lf 7305703368091958116372) (lf 11611185293) (lf 11611185293)) (lf 104576584825608357357961242) (lf 3359091) (lf 94564845518892))) (node (node (node (lf 319495) (lf 954875276826345544) (lf 319495) (lf 319495)) (node (lf 855787295844221082) (lf 828753601639006240) (lf 855787295844221082) (lf 855787295844221082)) (lf 2105521) (lf 100059182432267)) (node (node (lf 10256524826167014998022) (lf 101165807435784) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1613893) (lf 107764488454212) (lf 1613893) (lf 1613893)) (lf 3260675) (lf 100067101294636)) (node (node (lf 1368227) (lf 6125039685380314759180) (lf 1368227) (lf 1368227)) (lf 53331750412361) (lf 3359035) (lf 123159932829786)) (node (node (lf 1433767) (lf 936830093736149012) (lf 1433767) (lf 1433767)) (lf 15101305051) (lf 3473789) (lf 102259413696564))) (node (node (node (lf 112159850864772) (lf 666609712007053320) (lf 112159850864772) (lf 112159850864772)) (node (lf 140200686117051) (lf 882793495277371424) (lf 140200686117051) (lf 140200686117051)) (lf 991349) (lf 1008911878707740736)) (node (node (lf 10404368998033136959498) (lf 891803990382395400) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 56630151028807) (lf 3326221) (lf 14227767348)) (node (node (lf 30239724199971) (lf 936849886958714892) (lf 30239724199971) (lf 30239724199971)) (lf 1745107) (lf 3293511) (lf 116553870114856)) (node (node (lf 3959857203) (lf 747687700647411734) (lf 3959857203) (lf 3959857203)) (lf 17114603743) (lf 123154362793995) (lf 112157031759924)))) (node (node (node (node (lf 1335429) (lf 864791192066850870) (lf 1335429) (lf 1335429)) (node (lf 11437512780695877238806) (lf 114361557975062) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 141302345490641) (lf 1105992)) (node (node (lf 14026940557) (lf 882786895388639240) (lf 14026940557) (lf 14026940557)) (node (lf 175926222913568) (lf 855785095410728998) (lf 175926222913568) (lf 175926222913568)) (lf 1007725) (lf 83567715876888)) (node (node (lf 10805829787) (lf 104460987121672) (lf 10805829787) (lf 10805829787)) (lf 1679437) (lf 3211553) (lf 123157785346106)) (node (node (lf 1532067) (lf 7674566191972782178324) (lf 1532067) (lf 1532067)) (lf 1728711) (lf 3342687) (lf 116556286296104))) (node (node (node (lf 4630618117) (lf 9371954898024021098554) (lf 4630618117) (lf 4630618117)) (node (lf 1414197357364863026) (lf 828759098794573850) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 13208400242012121219142) (lf 112159246352424)) (node (node (lf 46732801122323) (lf 7382155272) (lf 46732801122323) (lf 46732801122323)) (node (lf 9445602264933327044768) (lf 101166881816624) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140754602934462) (lf 426024)) (node (node (lf 123708011454617) (lf 7674512144379207122956) (lf 123708011454617) (lf 123708011454617)) (lf 5436465223) (lf 3244337) (lf 983112)) (node (node (lf 103915460010125) (lf 882806691967041556) (lf 103915460010125) (lf 103915460010125)) (lf 14832853203) (lf 3408249) (lf 7822284272944942678060))) (node (node (node (lf 40134925950981) (lf 1144030862041350228) (lf 40134925950981) (lf 40134925950981)) (node (lf 105565801365676) (lf 828759099197227040) (lf 105565801365676) (lf 105565801365676)) (lf 974931) (lf 116553870114827)) (node (node (lf 18143619768341) (lf 936836688792256520) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926090784102505085681668) (lf 114361558220880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3547567) (lf 112161729380396)) (node (node (lf 29139809902627) (lf 6493992581253686394892) (lf 29139809902627) (lf 29139809902627)) (lf 1513262256791076940) (lf 3350935) (lf 15033368672)) (node (node (lf 26941189365801) (lf 891797393312530454) (lf 26941189365801) (lf 26941189365801)) (lf 15101305037) (lf 3383707) (lf 105557948629044))) (node (node (node (lf 385055) (lf 738667307118723080) (lf 385055) (lf 385055)) (node (lf 105015911309487) (lf 7305658340891777351716) (lf 105015911309487) (lf 105015911309487)) (lf 8523817079) (lf 119855827959898)) (node (node (lf 102265185853586) (lf 101166881308680) (lf 102265185853586) (lf 102265185853586)) (lf 12027736546106338197510) (lf 3260687) (lf 983092)) (node (node (lf 88859811084653856798556166) (lf 720657306387398676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728707) (lf 3391821) (lf 864791188308672552)) (node (node (lf 12550856883) (lf 936838887815544854) (lf 12550856883) (lf 12550856883)) (lf 17114587343) (lf 918817895927611416) (lf 116555078336564))))) (node (node (node (node (node (lf 286725) (lf 1144037459110920244) (lf 286725) (lf 286725)) (node (lf 837769598262853778) (lf 891803990382395414) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332689952801) (lf 1143997877296545816)) (node (node (lf 1433745) (lf 891789696731021320) (lf 1433745) (lf 1433745)) (node (lf 7084410014100092207262) (lf 7674638258362913259556) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7986798647) (lf 94568200896536)) (node (node (lf 1302559) (lf 96764405612552) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 3162391) (lf 116560447045686)) (node (node (lf 819750800901554310) (lf 882786895388655636) (lf 819750800901554310) (lf 819750800901554310)) (lf 12544308438262509879364) (lf 3342673) (lf 918836583665713192))) (node (node (node (lf 1335443) (lf 954863183406465078) (lf 1335443) (lf 1335443)) (node (lf 1107989974287311026) (lf 891820483057057814) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 15101206689) (lf 14630469639)) (node (node (lf 1204243) (lf 84664140349448) (lf 1204243) (lf 1204243)) (node (lf 106115691323553) (lf 101166210727974) (lf 106115691323553) (lf 106115691323553)) (lf 2105533) (lf 819738699897421848)) (node (node (lf 14966841503) (lf 936857579513495560) (lf 14966841503) (lf 14966841503)) (lf 100344827939109294114897932) (lf 3178789) (lf 112163071557696)) (node (node (lf 59926672416781) (lf 828753600833699860) (lf 59926672416781) (lf 59926672416781)) (lf 1843413) (lf 3539297) (lf 8053899304))) (node (node (node (lf 13221601413) (lf 8265060184905422045248) (lf 13221601413) (lf 13221601413)) (node (lf 105016045559963) (lf 8191237158922709663770) (lf 105016045559963) (lf 105016045559963)) (lf 69826438291535) (lf 123154362794024)) (node (node (lf 83572884127876) (lf 891797393312530440) (lf 83572884127876) (lf 83572884127876)) (node (lf 6644359235) (lf 882809992917844030) (lf 6644359235) (lf 6644359235)) (lf 2105537) (lf 13690830888)) (node (node (lf 8265006124671624741008) (lf 882782497342144524) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7449862223) (lf 3473717) (lf 13691191372)) (node (node (lf 7449485359) (lf 7674728321559367811092) (lf 7449485359) (lf 7449485359)) (lf 1810525) (lf 3539321) (lf 9371900847131911159852))) (node (node (node (lf 9740205152083657170950) (lf 81371712356360) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 69823350956087) (lf 891813892027105312) (lf 69823350956087) (lf 69823350956087)) (lf 811059) (lf 139646432870411)) (node (node (lf 10805780629) (lf 855774093314916360) (lf 10805780629) (lf 10805780629)) (node (lf 14295802051) (lf 936856482015215684) (lf 14295802051) (lf 14295802051)) (lf 3260681) (lf 11543707692)) (node (node (lf 11611185285) (lf 7305658327697637818380) (lf 11611185285) (lf 11611185285)) (lf 15101206673) (lf 3522881) (lf 94561490010152)) (node (node (lf 11879702701) (lf 792721498568917014) (lf 11879702701) (lf 11879702701)) (lf 69825498701903) (lf 83571943604235) (lf 105561169854516)))) (node (node (node (node (lf 548875) (lf 837769591081353270) (lf 548875) (lf 548875)) (node (lf 1387172460461588500) (lf 882802288551657494) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1585320401457250336) (lf 11543085067)) (node (node (lf 1695879) (lf 81365337014280) (lf 1695879) (lf 1695879)) (node (lf 9371810785588483047582) (lf 7305766427282834440228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 206716307161204) (lf 10201137176)) (node (node (lf 6375612447) (lf 114361557975048) (lf 6375612447) (lf 6375612447)) (lf 1695949) (lf 3293463) (lf 12214796342)) (node (node (lf 26940786647049) (lf 6493947549655459119124) (lf 26940786647049) (lf 26940786647049)) (lf 14295916741) (lf 3539285) (lf 1144019866924613672))) (node (node (node (lf 1089541) (lf 9371954895824997842998) (lf 1089541) (lf 1089541)) (node (lf 106115288719513) (lf 936857579513495574) (lf 106115288719513) (lf 106115288719513)) (lf 6913024067) (lf 835595)) (node (node (lf 1812127763) (lf 96760244649992) (lf 1812127763) (lf 1812127763)) (node (lf 106115288670369) (lf 8191237165519779430438) (lf 106115288670369) (lf 106115288670369)) (lf 69826438225983) (lf 9371783742546483036184)) (node (node (lf 53330676293663) (lf 122053173428232) (lf 53330676293663) (lf 53330676293663)) (lf 14832738501) (lf 3227943) (lf 12885737536)) (node (node (lf 11879686309) (lf 747678909386244116) (lf 11879686309) (lf 11879686309)) (lf 15034122392) (lf 3285391) (lf 918828887084269612))) (node (node (node (lf 1105927) (lf 1008911877701107776) (lf 1105927) (lf 1105927)) (node (lf 105015911276699) (lf 7305649331493499338784) (lf 105015911276699) (lf 105015911276699)) (lf 13503584176538181550126) (lf 954857684640038919)) (node (node (lf 116558232961156) (lf 738678302235164680) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630403) (lf 104465953570878) (lf 1630403) (lf 1630403)) (lf 3195139) (lf 983080)) (node (node (lf 11208532131) (lf 6125012663782550487052) (lf 11208532131) (lf 11208532131)) (lf 1695943) (lf 3408183) (lf 14227914836)) (node (node (lf 1450159) (lf 8191246162823429537812) (lf 1450159) (lf 1450159)) (lf 6510321749) (lf 3391869) (lf 1008906378532012084))) (node (node (node (lf 1207006482449645572) (lf 114361558327376) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 69823216672815) (lf 7305793446681575456800) (lf 69823216672815) (lf 69823216672815)) (lf 2023603) (lf 918836587625283642)) (node (node (lf 1269787) (lf 101166210138120) (lf 1269787) (lf 1269787)) (lf 14295801989) (lf 3195149) (lf 12885426228)) (node (node (lf 30239724216359) (lf 855785093665898508) (lf 30239724216359) (lf 30239724216359)) (lf 5704933443) (lf 3162439) (lf 102258474123304)) (node (node (lf 864788446912544912) (lf 891800691847462934) (lf 864788446912544912) (lf 864788446912544912)) (lf 12913288357382577569822) (lf 112159246352395) (lf 8053653556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188845625398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65424633159703) (lf 104465953177622) (lf 65424633159703) (lf 65424633159703)) (lf 15101321425) (lf 12214255627)) (node (node (lf 927837191354318982) (lf 792714901499052040) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 175926223028272) (lf 7231916401692590342182) (lf 175926223028272) (lf 175926223028272)) (lf 1040507) (lf 10201530392)) (node (node (lf 4228112407) (lf 891817184522125320) (lf 4228112407) (lf 4228112407)) (lf 1794255) (lf 3244315) (lf 112162668904506)) (node (node (lf 1433773) (lf 828750302298767380) (lf 1433773) (lf 1433773)) (lf 14295802005) (lf 3162463) (lf 112158239719464))) (node (node (node (lf 4630585349) (lf 8265006138411358617658) (lf 4630585349) (lf 4630585349)) (node (lf 105565532897432) (lf 828753601236353050) (lf 105565532897432) (lf 105565532897432)) (lf 56631493189671) (lf 17046683655)) (node (node (lf 12013756563) (lf 108856348950536) (lf 12013756563) (lf 12013756563)) (node (lf 7121298999747529801888) (lf 855785096081817648) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140754603131102) (lf 1143997876692123672)) (node (node (lf 10625756967207516225560) (lf 828743704692031500) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 121510062301325) (lf 3457325) (lf 14227767368)) (node (node (lf 12684992653) (lf 7674638249566820237332) (lf 12684992653) (lf 12684992653)) (lf 12765696389844770185242) (lf 3424627) (lf 1144008871808237612))) (node (node (node (lf 581639) (lf 139646433280072) (lf 581639) (lf 581639)) (node (lf 12953559227) (lf 7231871362397781671968) (lf 12953559227) (lf 12953559227)) (lf 1712305) (lf 102258474123275)) (node (node (lf 10256632915856673923078) (lf 855771894291628040) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 42336097181763) (lf 936857586492899398) (lf 42336097181763) (lf 42336097181763)) (lf 3318163) (lf 102266124582956)) (node (node (lf 1466531) (lf 828750301761896460) (lf 1466531) (lf 1466531)) (lf 53331750395977) (lf 3391803) (lf 14630715482)) (node (node (lf 1564847) (lf 720660604922314774) (lf 1564847) (lf 1564847)) (lf 14832853205) (lf 3506557) (lf 918836583665713204))) (node (node (node (lf 918828891648401540) (lf 76967290437640) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 140200686117047) (lf 7674737335355692335136) (lf 140200686117047) (lf 140200686117047)) (lf 958549) (lf 1008922873824018516)) (node (node (lf 10404369013426501148682) (lf 936839987327189000) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12027628456416746422278) (lf 3162383) (lf 14630469684)) (node (node (lf 56628003266595) (lf 7305766414088694906892) (lf 56628003266595) (lf 56628003266595)) (lf 14698586323) (lf 3342663) (lf 8053489704)) (node (node (lf 3557187619) (lf 792723697592205334) (lf 3557187619) (lf 3557187619)) (lf 15101321375) (lf 9060532235) (lf 112158239719476)))) (node (node (node (node (lf 1597573) (lf 100063611781174) (lf 1597573) (lf 1597573)) (node (lf 105015777091763) (lf 122058139484182) (lf 105015777091763) (lf 105015777091763)) (lf 15101305041) (lf 13691314252)) (node (node (lf 11879587985) (lf 891794094777597960) (lf 11879587985) (lf 11879587985)) (node (lf 106115691421881) (lf 882806693175001126) (lf 106115691421881) (lf 106115691421881)) (lf 958573) (lf 83570937102360)) (node (node (lf 12819112095) (lf 891820483057057800) (lf 12819112095) (lf 12819112095)) (lf 51132727140421) (lf 3244321) (lf 12483084346)) (node (node (lf 102266259734690) (lf 828752501322055700) (lf 102266259734690) (lf 102266259734690)) (lf 1827015) (lf 3408225) (lf 1144030862041055272))) (node (node (node (lf 2483200005) (lf 1144016568390189114) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751532957909018) (lf 792718204194914330) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13208400242012121219110) (lf 116553870016519)) (node (node (lf 46732801155093) (lf 720660604922314760) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602263833815416992) (lf 7305793455477668479024) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2105599) (lf 12214255656)) (node (node (lf 864779649745617040) (lf 720652908340887564) (lf 864779649745617040) (lf 864779649745617040)) (lf 6376005711) (lf 3309873) (lf 17046683720)) (node (node (lf 846773498580074636) (lf 891813891221798932) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853147) (lf 3424633) (lf 1008900880974020652))) (node (node (node (lf 40134926082057) (lf 1008926170144309338) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564735) (lf 7231916398394055458848) (lf 1564735) (lf 1564735)) (lf 974899) (lf 119852807651339)) (node (node (lf 13745439023113) (lf 999887084514967560) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953832472922519257092) (lf 7305793463174249873470) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 3383707) (lf 116559775957036)) (node (node (lf 29140078370853) (lf 7305649320498383061004) (lf 29140078370853) (lf 29140078370853)) (lf 1513262256791076936) (lf 3375425) (lf 139653010145376)) (node (node (lf 35737416605737) (lf 936833390257324054) (lf 35737416605737) (lf 35737416605737)) (lf 14832804045) (lf 3408255) (lf 918839882200645684))) (node (node (node (lf 647199) (lf 747674506507681800) (lf 647199) (lf 647199)) (node (lf 105015911309471) (lf 7674593222366639472676) (lf 105015911309471) (lf 105015911309471)) (lf 8121147495) (lf 123154362843232)) (node (node (lf 119857371898002) (lf 855780690384781320) (lf 119857371898002) (lf 119857371898002)) (lf 113263053914246) (lf 3293455) (lf 17046683700)) (node (node (lf 88859811120685952419553286) (lf 738671705165316116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1728659) (lf 3178833) (lf 954863182198259752)) (node (node (lf 12282388643) (lf 999889283538255894) (lf 12282388643) (lf 12282388643)) (lf 17114587295) (lf 954846692946640920) (lf 116556286296116))))) (node (node (node (node (node (lf 548869) (lf 8053899316) (lf 548869) (lf 548869)) (node (lf 29140480991253) (lf 936839987327189014) (lf 29140480991253) (lf 29140480991253)) (lf 53332555735073) (lf 327687)) (node (node (lf 1695889) (lf 936825693675814920) (lf 1695889) (lf 1695889)) (node (lf 9371810785588751548590) (lf 855785095276511268) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 2089207) (lf 10200973336)) (node (node (lf 2214846491) (lf 104465953177608) (lf 2214846491) (lf 2214846491)) (lf 1477224663142154308) (lf 3211543) (lf 119858981978166)) (node (node (lf 26940786663461) (lf 891794094777614356) (lf 26940786663461) (lf 26940786663461)) (lf 12544308438262509879316) (lf 3375445) (lf 1008908577555300392))) (node (node (node (lf 1597587) (lf 954863184614424630) (lf 1597587) (lf 1597587)) (node (lf 1107986675685277862) (lf 936856480001851414) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 17248821409) (lf 14630469643)) (node (node (lf 1543675923) (lf 87963077885960) (lf 1543675923) (lf 1543675923)) (node (lf 106115557171377) (lf 7305766428382346068006) (lf 106115557171377) (lf 106115557171377)) (lf 1810621) (lf 9371765728147973521432)) (node (node (lf 999903581619609754) (lf 999907975236206600) (lf 999903581619609754) (lf 999903581619609754)) (lf 14027432133) (lf 3195173) (lf 116561118134336)) (node (node (lf 1351106279510409228) (lf 7231871355800711905300) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1745049) (lf 3457383) (lf 139646433427496))) (node (node (node (lf 11074183301) (lf 8265096213702441074752) (lf 11074183301) (lf 11074183301)) (node (lf 12685107379) (lf 8191246166121964421146) (lf 12685107379) (lf 12685107379)) (lf 69826438291503) (lf 9060679720)) (node (node (lf 954846693886673028) (lf 936833390257324040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 891817192172601406) (lf 13356277955) (lf 13356277955)) (lf 17248821441) (lf 14227767336)) (node (node (lf 1008911880453030032) (lf 891789696731103244) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1712335) (lf 3506485) (lf 139651667968076)) (node (node (lf 4228243495) (lf 8191237155624174780436) (lf 4228243495) (lf 4228243495)) (lf 6510321755) (lf 3187075) (lf 1008900881376870444))) (node (node (node (lf 106507) (lf 81372115009544) (lf 106507) (lf 106507)) (node (lf 69823350956079) (lf 936849888300892192) (lf 69823350956079) (lf 69823350956079)) (lf 679987) (lf 918834384642424843)) (node (node (lf 12416393365) (lf 936838887815544840) (lf 12416393365) (lf 12416393365)) (lf 14295867589) (lf 3293449) (lf 139649520484396)) (node (node (lf 94569074278532) (lf 7674593209172499939340) (lf 94569074278532) (lf 94569074278532)) (lf 1008921229322190992) (lf 3547567) (lf 954857684640038952)) (node (node (lf 12953460909) (lf 101165807435798) (lf 12953460909) (lf 12953460909)) (lf 69825498701855) (lf 1105931) (lf 1144019866924613684)))) (node (node (node (node (lf 286739) (lf 7527109351664846848054) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 891809487940616214) (lf 1499191) (lf 1499191)) (lf 1585320401323032608) (lf 425991)) (node (node (lf 1433759) (lf 693635708220506120) (lf 1433759) (lf 1433759)) (node (lf 9371806279240076607646) (lf 7305793448880598712356) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 206716307161204) (lf 112160387203096)) (node (node (lf 2080595991) (lf 122058139484168) (lf 2080595991) (lf 2080595991)) (lf 1679555) (lf 3326231) (lf 139650191573046)) (node (node (lf 1333091880732508196) (lf 7305604288900155785236) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14295916693) (lf 3359067) (lf 8053653544))) (node (node (node (lf 872488965) (lf 1144014369366786102) (lf 872488965) (lf 872488965)) (node (lf 12886417590) (lf 999907975236206614) (lf 12886417590) (lf 12886417590)) (lf 6913024035) (lf 983047)) (node (node (lf 10403094675) (lf 12348211208) (lf 10403094675) (lf 10403094675)) (node (lf 141300197695665) (lf 882796793812254758) (lf 141300197695665) (lf 141300197695665)) (lf 14093884496544902529118) (lf 9371810764144247308312)) (node (node (lf 53330676293657) (lf 666609712141336588) (lf 53330676293657) (lf 53330676293657)) (lf 13758931085) (lf 3309863) (lf 12885884992)) (node (node (lf 12685025453) (lf 828759098391920660) (lf 12685025453) (lf 12685025453)) (lf 1794139) (lf 3309935) (lf 954857684640104492))) (node (node (node (lf 73735) (lf 9371954901322555981888) (lf 73735) (lf 73735)) (node (lf 12819325083) (lf 7674584212968361459744) (lf 12819325083) (lf 12819325083)) (lf 13503584176538181550126) (lf 981879282806915083)) (node (node (lf 116558434312324) (lf 747685501624123400) (lf 116558434312324) (lf 116558434312324)) (node (lf 14161600707) (lf 891820490707484740) (lf 14161600707) (lf 14161600707)) (lf 3227907) (lf 17046683688)) (node (node (lf 1351843) (lf 7305604284502109274124) (lf 1351843) (lf 1351843)) (lf 1827023) (lf 3424567) (lf 14228062292)) (node (node (lf 11879702695) (lf 891794097462362132) (lf 11879702695) (lf 11879702695)) (lf 6510321741) (lf 3416479) (lf 100063611633716))) (node (node (node (lf 9887797121270128132100) (lf 936856482484977732) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 69823216672799) (lf 7674728328156437577760) (lf 69823216672799) (lf 69823216672799)) (lf 1728691) (lf 918836583665713163)) (node (node (lf 50031738740763) (lf 855775192826560520) (lf 50031738740763) (lf 50031738740763)) (lf 954875284410613892) (lf 3244301) (lf 589876)) (node (node (lf 56628003282983) (lf 882806691430170636) (lf 56628003282983) (lf 56628003282983)) (lf 5704933395) (lf 3227975) (lf 105557411659816)) (node (node (lf 1466419) (lf 936836688792256534) (lf 1466419) (lf 1466419)) (lf 15101321435) (lf 116557292929035) (lf 139646433034292)))) (node (node (node (node (lf 1106053) (lf 7822284278442500816950) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578662) (lf 107764488110102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 17248821471) (lf 12482723851)) (node (node (lf 10805715085) (lf 101165002031112) (lf 10805715085) (lf 10805715085)) (node (lf 175926223028256) (lf 7305703377987562766374) (lf 175926223028256) (lf 175926223028256)) (lf 1007707) (lf 139648178307096)) (node (node (lf 6375596055) (lf 936853181466918920) (lf 6375596055) (lf 6375596055)) (lf 1794243) (lf 3277083) (lf 116560715481146)) (node (node (lf 1532077) (lf 7231844334202947633172) (lf 1532077) (lf 1532077)) (lf 990909030104334484) (lf 3277151) (lf 1144026463994478632))) (node (node (node (lf 1409392645) (lf 864793391090106426) (lf 1409392645) (lf 1409392645)) (node (lf 12886417560) (lf 7305658335394219212826) (lf 12886417560) (lf 12886417560)) (lf 61029808136231) (lf 9060122664)) (node (node (lf 14161240211) (lf 114354578178056) (lf 14161240211) (lf 14161240211)) (node (lf 9445602264933595545776) (lf 882806693846089776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140754603131070) (lf 9371900836136794882072)) (node (node (lf 123708011454623) (lf 7231790286609372577804) (lf 123708011454623) (lf 123708011454623)) (lf 121509793800333) (lf 3178801) (lf 14630469704)) (node (node (lf 97318390243469) (lf 792714905660030996) (lf 97318390243469) (lf 97318390243469)) (lf 12765696388745191374874) (lf 3252619) (lf 7822239236948668891180))) (node (node (node (lf 1368199) (lf 139646433427528) (lf 1368199) (lf 1368199)) (node (lf 12685107373) (lf 7305658338692754096160) (lf 12685107373) (lf 12685107373)) (lf 17181573296) (lf 9060286516)) (node (node (lf 10256632915856606773254) (lf 882793492458504200) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734143692867) (lf 999907981276201030) (lf 46734143692867) (lf 46734143692867)) (lf 3449251) (lf 105564659515436)) (node (node (lf 1351717) (lf 7305631306099873546252) (lf 1351717) (lf 1351717)) (lf 12396644407632502292552) (lf 3440955) (lf 139652607492186)) (node (node (lf 12819226791) (lf 747682203089190934) (lf 12819226791) (lf 12819226791)) (lf 14832853197) (lf 3539325) (lf 1008908577555300404))) (node (node (node (lf 112161729912964) (lf 693631310173929480) (lf 112161729912964) (lf 112161729912964)) (node (lf 140200686117039) (lf 8191246169420499304480) (lf 140200686117039) (lf 140200686117039)) (lf 958517) (lf 116557293076564)) (node (node (lf 120409073901723) (lf 999890383049900040) (lf 120409073901723) (lf 120409073901723)) (lf 98531217785703672605851654) (lf 3211535) (lf 15033172020)) (node (node (lf 56628540203047) (lf 7305793435686459179020) (lf 56628540203047) (lf 56628540203047)) (lf 14295916739) (lf 3457353) (lf 139646432870440)) (node (node (lf 3557187603) (lf 882795691481792534) (lf 3557187603) (lf 3557187603)) (lf 17114587355) (lf 10201653272) (lf 1144026463994478644)))) (node (node (node (node (lf 1204359) (lf 1144014369366540342) (lf 1204359) (lf 1204359)) (node (lf 101717107957927) (lf 882809985133166614) (lf 101717107957927) (lf 101717107957927)) (lf 15101304993) (lf 13690830859)) (node (node (lf 14027071633) (lf 936830091722391560) (lf 14027071633) (lf 14027071633)) (node (lf 106115691421857) (lf 891813892429758502) (lf 106115691421857) (lf 106115691421857)) (lf 893021) (lf 83567715975192)) (node (node (lf 14966595743) (lf 936856480001851400) (lf 14966595743) (lf 14966595743)) (lf 59928820162629) (lf 3277089) (lf 12483231802)) (node (node (lf 1417261) (lf 7231862348601457147924) (lf 1417261) (lf 1417261)) (lf 2023647) (lf 3440993) (lf 1008926169741606952))) (node (node (node (lf 4630683653) (lf 954868679756546112) (lf 4630683653) (lf 4630683653)) (node (lf 1414197357364863002) (lf 891813891624452122) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 13208400238163494748198) (lf 116557292929064)) (node (node (lf 46732801122309) (lf 747682203089190920) (lf 46732801122309) (lf 46732801122309)) (node (lf 1597507) (lf 7674728336952530599984) (lf 1597507) (lf 1597507)) (lf 17249067233) (lf 12482723880)) (node (node (lf 1008894837821472912) (lf 738667307118805004) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 7449747535) (lf 3375413) (lf 116561923440716)) (node (node (lf 1433647) (lf 936849887495585812) (lf 1433647) (lf 1433647)) (lf 14967070931) (lf 3449251) (lf 7822338316140471222316))) (node (node (node (lf 9740061028098481635332) (lf 1144034160576086106) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35738356244535) (lf 7305703374689027883040) (lf 35738356244535) (lf 35738356244535)) (lf 1007699) (lf 123154362794036)) (node (node (lf 18143619768329) (lf 87968312459272) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868503918762827780) (lf 7674728344649111994430) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 3178761) (lf 119858310889516)) (node (node (lf 29140078338053) (lf 7674584201973245181964) (lf 29140078338053) (lf 29140078338053)) (lf 15101206735) (lf 3408193) (lf 983142)) (node (node (lf 11215908654132681343016) (lf 999883785980035094) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1008927827197329612) (lf 3441023) (lf 981890277923356724))) (node (node (node (lf 9961593105864873558022) (lf 792710503452475400) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 140200551866551) (lf 828759099465662500) (lf 140200551866551) (lf 140200551866551)) (lf 8121147447) (lf 123154362990688)) (node (node (lf 119859250970779) (lf 882802288551657480) (lf 119859250970779) (lf 119859250970779)) (lf 44535120453701) (lf 3326223) (lf 102266795671606)) (node (node (lf 95668720124038) (lf 747678904554274836) (lf 95668720124038) (lf 95668720124038)) (lf 14698569923) (lf 3211601) (lf 100062403674152)) (node (node (lf 12282388627) (lf 792724797103849494) (lf 12282388627) (lf 12282388627)) (lf 9371954918371161129118) (lf 1008889888475185176) (lf 1144030862041055284))))))
set_option maxRecDepth 524288 in
private def p19738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cda259c4950965132e02a84ca8b6704245a8434d859a0d322d8c33d167916be0e18b5a87db0d141f64111838e044227dc10909f5034e08480d28a5f042429744fd80ce13f22d6c49916c516ae24a8b2a8b4f125458f4063809e018a02fc04f00bd0186027806080cb013c03243b5892e0ed21d8c497076103c603480f082f3014c0bc406f80ce01ba079c06901e50bde02a82f680d7019c03542f580aa0bd217dc05505f50be602a82f881eb01a407a417b80a605ea0bec05302f9035602880d481a30144068406d80ce01b2105c4770415083623b820c871311d41c4438b88ea0e2a1c3c475070d082623b8208895f1254257423b893208ea1dbc497076d0ece24b83b284831264120423f893208fa11ec49904790e1623a838489631254258454f8b7e153a291c5cf0a4515ee2e7857a8a67173c29944cf8b6e133a294c5b70a51168e2e38b8e8993171c26445678b8e16aa2b2c5670ac915662b385588a93159c2a445a18b4616822c5c5a30b1515e62d185788b3716c42d345778b6215da234c5db08d1052e2ed814a8ab7156c2cd45858ab616122b5c55b0ad516662cc85ae8a3f16b428f44438b92110a266c5c9099915a62e485688a4f172429344a18bae12822d4c5d50941148e2e684a089a7174425044698b6611a2221c5a90885052e291814a802b134c00a44cf899e0052266c4cd00291326264801496fb013c5be4ba3820e2e8a5b3c47716cd060602b818082ff015c0bf418380ae060a0c2c05703092e9e25f84a896fb2df402f4ba5833e059a5d1c069015203c25d0c57d06b52e7e08f8419027d0aee25e84ba856b0aec25282b48a23171c288459780ce068401c806a89f7029c06d80d080ff01fc27d85ad0b2e0fa25cec4fb00fd135626a806e97371bfc132871097330c0c1ac4b97852604c227fc56d09bd13d603f84ff09e92cb60248b2c972b073404a4b4783d20252282c5050b8e2d1a5c9c3a505dd04460888069015a084c06b444d886e11325c8c31b06b113f6017806e889b01fc27e85990b5e113227cc4f900fd13fe2e3857d06b113e627c84e300c512b627f807e87db12b41f640d3809e037c0694af1880a2bc25c7c4f500fd2cde59b817a8ef3098c3bc4b8d84c61c3a5c5c0471713039c0624b87809e0624019805e970b138c29d452f81be062c0e0852e96b70a4c0f14b3d880a0d72297c04f16b616642978179001e001459e4b5b809e139c2868b5a968b01fc5a281349707142428a4b49802a01fc5a484cc8aeb156c2ba44d589aa01fa5c0c04303662dfe0a7816689ef13dc03f4af180fe0d7457884f496fb2d840984b7b89c613ba5b6c47316d92de60ee829a96ef098c14a45558b9e15525bac5090a392dce02380c4967f02640db8b3e96e316f42b0448f891e2dbe25085bb0b9e1732298c5b10a61136626c858a96db11ec24745918b9e16422dec5bf0b792dae27e807e8b13173c2c44b6988ee07cc1054b6783e608225b2c121051d2d8e0fc826b04792cc604b8b308bb3176c2ec8b248a5b16dc2964b618a3a138e2db84e296ab014c0c58b5496b3014406940d780a2035a2a9c5db0aa513b62768b5903c12d56018805e8a6f172427644dd8a6e0782259c4dd096514ae083807f00da135627a85c709d5132e295852f0996135426f857316a92d7e27c807e96ab2d54031456f8b6e15ba5aec53d03c12d6e02f800301a12d662e4853896af2d5c03f44d189a201fa284c5b70a112d5e28485b709f1134627d850b01a1035e03f84f909a2142406b453d89aa14f25aac00705ed2d4e2e38504968701445a14b5180a200cc06f8b4f80be2cce03f8b3309bd145e2d6851696772cec2954b4d8b8e14aa289c5c90a2515b62e3856c969703cc03f85131693172427b4b478a3204ca5a2cb330a312d0e0568b4180fe13e4268850901a52cfe0218070967b034402f85051677171c26f45038b92140a59cc4d50a5d2cde297807f09aa13f259ac1df0a6f01fc29b8b338b8e13d2598c04100e12cbe0418085051d2cb61ca80ca965711ec2588b2995d612322e5c01d0052059a26ec5d909ba0a262e584a0850f0a2404782868aa312f425b44db89b6154258ccb190aa5136626c85c2964f11f42464b2588f62c6a58bcb170aa52c8e2dd85418b9e150226bc5bd09ae158414a4b2195f600aa58fc48309652c7609782968a97176c2a54b1b892a12ca58cc5db0a7d2bf6105854389422bf42a1436386c6115a2c7c5db0b1d2c5e2ed85b8962b02740f645b589ae153c10c459388d2164c2df85b4962716fc2a14b1183aa0672587c409161b16f42df859e9617120c13282169613006401382ee960f053c0d8819c88530b342144b0583c214ac2e3853696071304580c25909512bfe0438091027d0bf602c82fc8a1716b4285434d80b20d3417e4afd8b7e174257dc15108e12be607483ac95ef03941d645958b8e165257ac3db0671051e0408089028505060a3808302812bce047814295e3171c2be4429869a0c6220dc429084212a2209c41b082612a22e9c2c90ba52bbe1a482c780b20b1c17e45d3864e14d61a383188797128414a85cd0b9e157a0d4c497079611040d484a10a6a16c42e94aed87b612a2575c5b915d3176c2ec40b7816e03f2249c47309251246239847f09212b9e24c81f904be08ea0c2c15303a60612246c4730919) (ReplayFast.packedGroup 6 0x2234447843502122d0c061c1c9114501e602b88cf114e22f421a810f1686072446f401583de10c417f830306a6015c2038015115622a421a803d0292030c45280a900f2072445d416f81122fb2061c089003e041c08588a5116209340814079809a13dc26682f102e9005602b804d014e04245ac850902ea0bc40b788e1002a2d7c0338c1710f9005601e8109014e2d64284851d0a0e140c289850b03de022402b804d003e01e400a80c304c2173445f82510205030e01e863f02b6030a130c36b070a161c2c7855307662e8c0988261047505be0538b590a1607bc21a816f168105d633b8681092616e42c78bdf0cf505be0e3804d05e205dc0b78175002a18e401e821d11c910d603485f50bde17c459c8435087211d424b836b0b2523a61d680d90046005c21882ef00b2015c64f890f11ee23a445c8af901ce23744508109007a029c5ac85070a2614dc65184a9194224645ab8ca5891608ac23783a299470cdc03688889943022c044829d051608e41228ba31191327e046808907fe3276011801706220bba64dc08b01120a741464b57809a084c0e385eb16ad32561aa8c94993316ec2a08208986f30dc2494c978426134264ac2e70c39324e03385ed065e2202648cb41074e1792647c1c912210bde644890a8027004c00282f6991b02e409480ea991701646458303060a270a645c059113a0bfc44d4c8986060c145674c87817a0e2a642cb8709be05dc2d14a9980b2015c4798a7b031a2a5a53ec05711ea29f40c68a9899072e140f04c8184ba08aa63fc637017a18fa63ecc7d18fe225c06d88ae98ff234c63ecc7d01be03844c14c7d932a03744f340cb803e005c0654c7b81ba286a63cc089010204fa63bc8b911ba036c4504c759172084c48c4c73814e2d02638c0df01c22622637c2550571184630885f68b1b16345b44c6d83f608aa635c0591432242c06f8a6498d3015c4768a93031a29e253fc18b031229fa633c18b0bf1319650d890d01be299a631c0591216062c55c4c61811a008c19483bd0631001e272857106060bd400380608017070400545b7838216da265c4cb02f5317e0fd825704a531760a481c902f5316e25e84b498b30cbc62bc2c90631315604e82a50832050a25bc489096d314e0e28b5e98a301a412788c6989f0dec23845cd821e02b406d85cc8b3316642244c4d85da011c2194c4b97f2124a308c611017a1882624c2550951311e1b98c45891611c2580c4c71601310e2458c40985f116c22e8c2e98830de41a683a2987f0f1c1f183b0987b011403b4ad395a624441808ad8986b11dc61a4c3b91da2a741808a9e987316a42054c378b7615045b44b6b83e2082a2ccc59916d530d62a18b66986716ec2a08b6698630dac1c34c2f870e082c2c6c5490b19086623f8218985b15542a645b58b6a177a10cc219091a136e26d85c49857082c0e9c54903a50af612c81e70579305660a838483a71714246415383a6054c0bf414d839e0532614c15508e105360a6817e8993014c0a484c8984f10dc17d4c25813a047c04a4c23839a06b40a7c14f033907465328ab9158e04740e882a5050917662ec85b897df2fbc17a49ad838207144d64c21821e02b407845a98b4216a260fc1d501292d060288b409317262c1ce898696af04245ab80d4983b093c5884bfd879a2ff42044c1b96261582575c26b09222bac58d45e18b421782067c3d9095103260678019019130661698384982f011419782c905dd30562c585a898270f8c1e3840a98230dd41cb423f84c608fa607c2e7072d303624583a2981707c4132821898130b9c219422589160892603c3e1078516762ce8408980b0f8c1da4c038b16170c2464c0183aa0a2a5ffc4c509512ff62ce859f0b1216f41c3845b09192fee105845d09192d1e1bc83c283cb07945a34b3987922ce25fccb71052d2fde250845909192d960f9824096730dac1db457383aa093c5b2400b80a615cc2b78b3916be002c0bd4bf5812e02525f9c01902cd2f0e0988bc300d513fe022807285ef0bdc27f806297e300dc028806b09f62d4c2754bef89fe01825f6c01f01f92fae0358bc302652fa608a821301a12f9e08d80fa96bb00ec190806e8a1b2d74286444f886e113a5f2c02f00d92f8e0dc84a8859f122425a42b3859e11c2155c2b3055612a25f0c34905f92f7e1b583b0967705245c38b3b02f12f7619e85a297b70a9c2544bd9805e0c141908bd780c22dec0364bd588a612a25e9c3c709a52f4619f84f4979f024c1b34bcd824a0a125e5c3dd09512f2616082f4978f012c1774bc5826601b45e1c5370a352f0628180c096c32d840994bbf83e608ea5decb1f00bd2eee190806c9773083c1424bb796b22ed6285801497670d241b34bb188a212a25d7c1bb09512eb65ba8130963f2c7c26f4b83841e08ba5bacb7516b117365ac8b8301e5112e2cc844a8a0303042e68500975700840b34ba9833e01d25c7c23901e12d8e0cf807096b7121c25a4b51821e02b45ac4b3d806e01aa59bc50901a52cae056810709de13ac27885090a22147c06880f10262083c11c829105092c7e5a980d28bb713bc2ebc50916b1175604f813e8ba30b2c23844bf897e173e24383f3096917365a98b588b93152c29f45c7813e0d9a2dfc09b00e108a6245822a8447088c236822889ab019c26a45b780a6)) (q (ReplayFast.packedGroup 6 0x15bc2858b5f00122d6233dc08d01020d9c1d683dd06e60c9c1cb462b88020c1c02c862b0ca314bc485462b87660c1c02b80e711da244421b862a8c83124c30145b780ae23b4457891111f605240848343086e061c2f485b68af3124c18585790b8518ee22984a9054e08da31bc0690a5517c60448081027e29ba183c3070cf614be07383b289bb1314624430782ea0234040805909ba272c1b38059139611544d9852f02ae17c418384a7066a24e40de81a10ca10c1e02c89cb08aa26cc02b89a903160c1a2f8c03300ae01644d4831b130e272c24985c30b42103406f8b8709c214dc0368539865624e2183c647092617042e185770b420c1c20482d3079a0f1c31f8c110c8114be02b80591352272c22a89b30316261c32384930b76170c2a085a1081a14bc10882090c6d13760ba8301028e271429c84dc880f022404084068a73015c4d582e70862268c0c486470c76124c1e78b0e89bb0c040a389c500ae26ac21889a3031217c20a3c08d01020d9c18d845508a2015c00b8021064e269c4e489b1068614e4194832b1762312449b825700ce051c26e81a102ce267a29cc9c90686015c4d384550636022c010832906562ec449b80670a72067247bc0e918f114e60448081009a007c0cf825901f6050c26e8993126626dc4c6802f039214aa26ec04d0316070426e81e10a7214dc27e8931021224ba474c109146119ee0ba808d0102016433d89bf137a0d9c1808327137519ee33d88e581ca31e233dc67b01b231ac18083ad11c30e54461ca1701be298a33dc67b0bed22fe18d8059060200d402f84e10a6e0cac036897091632b54340c30115a119ee1d382608cd729fc63445f18c8e2ff431f400b8016003417d45ef80b2015c54f845518c5098600f8017019905d602c8057003e008400a817512162a7c50c8ad7191209844de8395075a2bdc06c839f07322994218810908e22a245c384df16a6034c06a80ad041e084c51f8205049a2b1a130c17500b200544858c8915ae286402b8a9f06aa022405c80dd014e098426f84e109ce2d4c29b853d17d22b1c2f889710cd617bc62a80ea8bdf005402c81751216286406e80b90bdd19ae02c8057153e020400b8ab918c607045b181e08be30164485803100d9098602c890b1432037402b8a9f036f2e1c2188a8882db019c017806d09de13ac27185090b46017c0b680d082eb0984182801500b206dc06c85f118f205d451280df14d917c60db80d904c2005404480810be204fc22645f181c2037c4c5444d80b227b406e8998836f098400a835306aa11342f783a7036e008c00b85f105dd06de182805900ae005c0108c8b144a2aa407480a714da034c283850b0a6e13945c38b55151e2af40b3819f036e13f44bb45f18116020402c8057086203a42f88a051566295c4d4839f073200c4053847101a6141c28585130a6e139402f8a990cd608b40f6819f08a613f44b2833717c519ae00f8021040a016402b8239174608bc51b82af189218e61eb816e8be303a42188059003e00842f8898b13da28bc4fc839f073206245c3847109be144431c8a21043a081411c824d1746276a31cc04d0216071c2fdc5e90b4517c607480590be217ec0cf8639170e29344d080a701a6141c29b84fd182e257231cc059009a137c2708b530a4e2d6406a80090006003c05385a3134205b40b045fb8116020402c85fb09be2e1c52689a116aa2a0c0f6822d05422d5c54645fb80b200845a98b5901aa029c0568213131e30744e045f181d2016400f802100f60454087810914d629345198a7703120e7c1cc8b3b08e2083c12682048bdf0d542fd83ad0b270dcc1ee8c0e8b1f11ec2574587878a0f342fe8373181d113607385f6886b06e40f64261802a0164493844d06a610d406c80e701d2227446c8059116a0424053805711e609845a0444d80b201a446283c102dd10d602c80150112020421a813f11b110d600a8059116a04241d6805711e60d4c1d9889d014e036c6488261839224a20a2c2a3028908ae074813e82eb039c1ca83ac802b0d4c1818015098a12f40ba822b04c2015c1e088f6880f03a40a2426186f20f04045808900b224b41d1843709160a3463a866a849f098c592422b86a60c0c17f8015098a12f40ba83af00ae08ac47888b31246230c0e4826084570ebc0448081009a32741ca83a7028a08ac12781c9080e229c44688a5015201a40838b4a880f098445e888f0212029c06d8c9084c3013403480ad021e2d2a127c8bb1196228c2e688de8457015c45588bf112617344674175811a022402b804d07fe23dc45c892d039210dc0ba88c900d2043c2cc4175811a02241ff805711ee24b421b805902ea31d411583a3091619aa115c05708d611bc115866a82eb007c044824f0205005617f830306a60234044801f002a24244908175080e0ffc13084ab1166015c478804d00d2043c49181c90899101e00f801706ea0f545c483968767007c00b80c482eb0bfc18188b3075a2be406c80e711ae322c0ba83af0b9a0f0446141759166042402b88f10112007c0ba826181fa230a0bac06916860724491401586060d4c1aa8057192a0eb406c88e9002a23b448788af1926323c1fb816f118201e60878b42802b32541aa8353060623a424383ad01b2015c57c80e7096a0e641fb847103de05bc03c80151126) (ReplayFast.packedGroup 6 0x191422a89cf13660d140c5805f09be168c0338538860f039c182800b00b22b5429789ca82db037c4994147834201ba073c0590012002c567852f1385002e073800b01b20c0c1808009071e039c0058301001210940a3898501be265a0a3c0e70016036444940e780160364181830100120e32005c303060205141a0800900b2015c0268307022e039c4588a9d08aa2b4c55b84370316002c4c640e780120c04181816d01ce0ea40a3416d80120c04181816d071a0d841c7c89313890e361d98147828e27121c4c3e90ab6143a183ca170a5e26120b6c303060200240a2808d01020164183816d01ce0ea41b388b0860f0d0402b804d138a26144d38147022e109422a88e1132e26c449b80df00ce26320b6c14507c20c0c18083410012016402b816d144e21c44378aab022e224c1d6838f0746122c24385f1009a037c2f2860316ae262c302416d811a020444983668013008c00b816d05de0e9c00b802302da0024177838d028a0f8402c83a3091608ca0b6c009003e005c183816c85e7043408b88a682db16cc0b682f306c2227a179c009028a0e242d9816d05e60cbc193893a85e70d0418d83db05e6045c2db83610be626d22dbc867055e115449d802f0c7d0bce18d898906661094497897b021a0bcc22a898085e72234017805712fe01340c582f3086225f20b6c5b3028a0e241a0800905a616dc0a38989022e05b4197893a90cf022c04082af03da114c5f1416d85a6051c18d802f0be626d40b6863f055f0abc5ed463f80ae26ac0458081009a07b40cf89d3039213520b6c0571356262418d8089009a007c1c883d715f203f44cd816d132117ce0178057135601340c582f30be516de193889e8b6705141c4834100120c0c17385b30802101457c88908b6716cc061888d022e0c6c02689348b67019c1978872871300240a280590b6e0e244e585b30802101447b89988b67016444e8645130e045c19e805713520134433863f16be138c29685b286b70c6c1ad45b3886226840c48149170e16cc0bc80d91332083c10982310546270249ac4ad0b0a0d6a433c3af00b219144c38117067a0134433807e85530aa409e48678102016400b806712720cbc039464580ae01644d481c9139d18fe046805900ce316449c4389871200222dbc009082e0e2402c84250046005c44e89871332037c1b082ef075617da0b6c0df02d9105e046808101970c9c1b3400980b226544c980090196225c218886708aa238c2db88d2819724d4004899505a610c406584550cd618fc323864509260f3420b40cb8752032a49ac0090046005c4ca82ef06660c6c0a28057009a260c4d28935022e00bc218899d03120bcc4cf49958012051402c8395137a260c1a081171346265421283a718f1268e02b89a51306225c026812901be03ac2f2898d133f11544d7400980b200241ca8261912e26f418189be8013051402b804d133e0d0413089bf121a286c55081170862219c5458c6514ce00cc0c4805f09be15b45a980d501a600240088c8505f509864cf830304c2225a4cfc059132709844de486781ca219a4c7c46f08da0e8a26cc4d9070905b6056816c931b062c0e085a31682137c001805e931708442d5495d886e3172499cb6100bd24c6496805900ae29ec4b2803309fb068427e8b7b00bd24b60ec818b153117662ec8b6c81c7038c1d9492987b60bba48cc25701f52386040801700e50bce0e081490342135403782f309de14b40bd48a3811600840cf819c914307ec1294899879230c2162c0e711250516162865f0289224e1d280ca83a7074c5b4488f94da0c0c5374867872a032a33acae3084a29c21c4c3950711197e1d282608c571154560438981ce032a183c395018f039c06342c5828a0c1c33f82c50cfa11f424685bb0a82162443383010c560e241d685ff18f223821c4c3a70cea0e24233820b0cbd219e0a2801f002e2e24183867d058a015c4768437122121960c48a8a8c57039c31542c5828a09841628307074e18aa328c48b18d90b160a280590ca10b0e2dd854116d50516183814500b20b0c4e5886500b222746458057135210c416289a090cb051402c889d0586272c64589cd130e015c4d483070832266408480df086226845b08b86882f16ec2c4838a858701640a289cd082a0c1c0a28059113a015c4d484550cf626ca0a2c14506020c1c1618147082d19ee0c58644882f0c041818417138918ae2ff805d0c89105e20b85f38862268a20bc05713560b160c486448587051418083030046005c16189d1138e0c9c5c942c380ae0fbc20a8989135627142188419134605bc4cd899118e202b410acb1f170d051618388a1028a0ea433f85f310ce015c449888d10ca225c02682c3113e0cec1d38af91122042410a42c381b222540748890828b015c449888d112e05141f983ef0832104420a84171122227c084833b018605bc254888f00d202b408880d71132083c64d414590ce015c449888d10ca225c02685f30cfe19ec44f833b028a085610888a2828b22340448081022a042444c81451121030e02b80c31125084621b81c916be15bc17d8011058a0b0c06b82150422123423485b8860f10040ba83070c56227c44b867b01d2224406c889f112b223408480571126016444e804d08aa225445189ad068610dc2b882fb001a00445a045718ae2))) (q (q (ReplayFast.packedGroup 6 0xf840ba867f0cf60a6412e8213044619a214cc059157204a456382a50ce60a645b884928cf7044402c82d50016194456a83e102ea015c33d8a9e8ca302340408425019518fe5c983668bdb020400b833300e511360448081002e04f409f8071083e2c021adc1a100d50b560058089010203a409f800b01d20224040841f0553109c055c2a90951003e044808101d2109409f400b8222002402c800b14ca003c52f82d511c201644338335066e02aa16ac05913da029c02b8a5701721134018804d0046005c4ab806706b613bc035806d033e0c6c2f98a4d170e052427084cd0a060b540608a6d07060bba1adc05900ae295c05c844d09c62e1c526843108aa02ae536830514e9003e004800b022201644f680a70172113402b8a5716aa137c27085270a0614dc01880c10706003c53a80ab14da0b6416b806d12ae2e0452684c9065617b2055c0590046005c177831b066601b44ab400f80ae016452b818b0102008c00b8351060a223c21882ef149a0c6c0a4806d02c22d8c4ab400b80120444018805900ae0384005863f0ca201ec03e8109021628145168a0f060a14bc5aa818b144a137c27084e9169a140c2c2835b0706030400780ab02f2086433f83ab0c050d6e011801706b60bba328c1110012038402c80570ca22ac45168ac31127029c304465182220024070803100b2015c182852f02661474271805f0ca2224c5aa84311551224e02c84311579191602c805718c62a7a297c4010a5d18fe005811100120384322863f0559191602c8a2d00ae2ac40708017004218e45c38a91035a059a31cc0a7163d182658f8b548bcf0e4417744fb811602241228284855b14bc314416b8112020400f8017123201c2005c08900b2007c0058109020e042c4ed8a2101ce002c0848059021a28bc08389db082a023404083670c722ec2005c11100120384018808d0112020402c801f0c8a0d9c18d800b055a197c5d883dd07ae0cc407e85e70c42224c16b816b09de01b422a896b031618220b5c0e10062016402684e300be2d540b58455141d05ae28480a709f605ac26748938116022402c8977144a290403680a7165613bc56e850917d12246036887396f62d5232fc08d010218161958366855b02340408367022201640048057055a259419a8bb0855b016402b8a05014e02340408367063600c4439400b811a020432283670636044400480e10062022c044805900ae013400b802100160ab422a8605140a259454b806d126204c42778291052614240b38aa709f6095c5dc460588aa016432f85ef031606244b58a0f0c0a067c12c888d97062fc232fc0e10062022c0448059009a017c26f84e109ce2d4c28885370a7a01b44a3896b09f616bc0e081e3041e25d41488285048a08e432f487380da2cdc277465f9746253a302c4a700b217cc2f88a82886b029c069400b8222002407080310c0a139428f8131052210d430484a7094a002c32844358116020421a4651925a016454c81891505181625384a50116020402f85ef0016181415784348c0b24b402c8604818f1074063464582220024070863f875217da156c11100120384018851d09c6017c28d853700b2129c156806b033e17bc2f885f3125a181654c8b87150517ce00b8baa8be3022c04082af03d90ab602c805712ca2d5422a896a82230164004890b116a029c08888d901b604245ac85090a3a0ab42008059116a042406d81328b6f147409942ad80b222d4004890b0222236408480a701b62d64284851d0a0e0ab449281330a5f10140ba42ad80b202340408367055a00dc01f888506662472156c31b0a6e0164036832b11090a8e01b806c8223016445a80a701d2015c02c88f3116a0224040801f173e04f409f8927055a0a8c21281171202245449281c104260cf408880d7118a17ac32880fa87b300dc06041458112007c073c24501f5030e011801707b224a2005c01700422ebc0b340098012002c06180e7028a0234040836711ee14bc448889501b216ce1d683dd06e60e5a0a2c08d018602040738367001600240a2805900ae013448588ed115e24241a081170582115456988fb086e0bec2ba838d06562202073c00b00120164073890b12120bfc48640e78012002c29780e68a730164256c8d711b60bfc46c442385fe23d21c7c88705fe220a183c8ff05fe240a071c067009a07044518b348187002c004805901860c1c1c788d901c622721c7c38f1136038c46b438f871e10942978890871f0bfc07380e311b50e3603381c109590c1e061800b00120164485890911a60bfc212890c8187002c061865f112d030e0058059018614bc44e40c7884612a2061c0090016030c00f8017083a0f6406380e6858b22cc0b6c2ff116d030e0a280090016030c2548423058a039e645889e8187030c32f888c81870d04086843301ce129c0268017004214bc43980c302ce019c5808b9d046e08bc28580d9041e0352073c017004206ec0b3400b80b2015c00580e7153e14bc4d440e781ce00d4005814500b20c1c1c68425071e04340b6865f137905b6200852f00b2261c22a89b3031605b21c7c059133214bc532438d80160e341c7805911ee14bc4cc438f801601644de88e514c90e36046830701020d9c073803500160514094838d0bde31ac45f438d821a0234040836700b20134297898701be) (ReplayFast.packedGroup 6 0x23ac10981c709a11366053805709b223bc0e1844e89b3029c08844cd84862c1a088c1090221113e0848b40889b059c21944498c420b6430e443580ae233c46888bd0382043c6394417822e04421c7c38f06560c1c0468081018e0d9a1c7c30700d2019c43b8c6117610c1e03480670112007c1088877049203ea108c081002e0cac03940c18016074410a8307002a03a429c810901b200240538417175a022c044801f05220a4c48b80c100d231444638103050a0a2c1e0822118b5030648f803f0582042410880a7009a108c29b8503099a052447380c105b201b45c0838e8847141c5ac441783a20054074853902120364004852f053f04cc08480a716e9085600581d108aa085449582ff1245085600581d10012005422a821101d214e408480d9014e0d0c21b81c90bea2d02108c057084623c20e8c01501d2036400580090602074410882150bda0a7c22a8a5c853f015c2f68a55014e02340408b5509be2d4c0ba8a71082a181210ac21103a2002c18080090062005407480d900ae085452a895308620a7c524831b08aa29440c684fc842b074422a81d1042a0f66193829f811a0204011801706ce0eac17742158422002c1808009002a03a406c80a714ba2d540c581c109be2d4c2b3864702ea2fa42ec8a730686113a108c1d100160c0400480d9042a224c1ec865f11260c0401880a7082e11544b4829f04222a0220bc08d01020d9c18d8893006210d4283850b0a6e13940368b8708aa10c44ad43d981b2008c00b8401082a0eac16a836105dd0b5608480a70a0a05d4315421583a2002c180800907520424018865f082e023404083670636015c026896308aa019c0368aaf152a13ac1a181c50b450746005830306020024018801501d2036402b81d10532085416a8aab0c72017c433843114f90b56181889305aa18e45c3886715090b561808303014e10c44338609157d08561808303042a0a7c2188978853f00c400b8021086a141c29b8ba500d50856053829f0606015c4b3821512bd0a7e1818031014e0b545de829f14f90b561818031014e084431c8b55150a0a7e5ea82a70be2067c446429986020c0c01880a700b2015c4478a59053225642188211149d0a6619788e0842305240c48067170e137c5a98b4d09922d64178807b02f50746005801507520c0407480d900b2008c00b8143111e0e4419682ee8287002c1818009014e050c1c8814501a6008c00b82ef063600c402b85070a1614dc272806d00be259c0c4843112bd050e1e2800b06060c040048089003e050c1eb83dd01fa290c2e686310c42124c1b584d882e716241c24143878a002c180830310de21c402b8aab02120204026801700e625e403386290c62124c2e185a108120d041088ae4827b2f04283411183822d02071c4bd0951005600480b9002a31f406c800b01c622bc181811118f5038e004801501ba038c00480b9002a31f406c800b12120bfc088890c81c7005400480b918fa03640448081027a050c14880150012037406c80b918fa0444486843111c6002c19d805711da030c2138419121e113408b88810556312447d818701c5050e00a80d9001202e463c8c7c8223109463c401582e6044400488af014e050c486800b0676005408b805711da323c5a041738222002c0a1890d05fe24240338c9311020c6c470401582e604440058143121a015c476890f0832005448884370cf905ce0888143121a002445780a711a6042429785d7115e04242db4143822205cc0a1850f0aea002c48482c100ae23b402c8ad30686309a0a1c08d01020744212836702220744212808100ae23b44578009014e2fa4483808906522ec414f814283a3044400488af014e234c0848b5882e70c9c0e840d1806e019c053810900da13bc2758509099e168c0b980d083a302340408023002e18fa0a2c023002e0cdc2f3411180160c0c02c8057022205144588aa1170e10c4545414580120444005830100ae051454e8b5508aa2ada0a2c0090062044402f8455086219aa088c4e102220514004800b0606286c05385030a6e00c4011801703a20bbc470838307b225ca0e8c31b065e01b44b94145822219440a2800909be2d4c005830314ce286c08481b7814e2d620a2c009017203ac270853700160c0c018808d010206dc1b385ff06360ccc0e8814507c219042e185a10b0e10220e8c06d128506de272851f080210540a289e7143a043409941458012137c5a980a7028a29a40bac11716b1051631c80088223002c1808057153a0c0c56884df0ace016422a8ad3156e0d0c21b81c50891002e00480890102016402b811100160b5454f8a1901ba05146448ad5084a17bc22a8ad9157207145aa84e70a7a078c1488142828b002402c82d51432044406e8057153e051426f81b6828b0b54088800900b2286406e80a70016194456a817508322b5c08b833d05320974213841f02522d4c28880d1041e17ac0e88239095205146108a3e8bd7016402b8a9f009a062c0e085fa82eb044416a80590012002c50c80dd0ca22b5402b8a9f009a05d456b8117067a17ac55c864503822d542fd84de8bd70b54088800900b2286406e80a70016194456a817515ae045c19e82990112020415281428533016450c8057153e01341118ac7038e084c2f584d082eb0b5402c800b1432194456a8057153e)) (q (ReplayFast.packedGroup 6 0x2e1c26f84e10a6e029c50888670be225240cf806a814f2d3402b8a07029207040bd82f106b625240b589dd00d202a4264407b80620234040805706ce003c18d807b0bda029c4f1893d08aa10c44f289e1031a06840e081d0814f17b4046808106ce0c6c02b84550862029c0618189031a27fa061c0e10062015c02f84df09c22d3429b806d128225744a540a781c200c402b893f13e622444fa407b801e022c02b89eb1406038422a8a0d1456062c5aa843709be139c5a6853d18ba16bc4fb84cd143d007e01e80150016002405380c3018e0c0420a84250116022402b80d100f6007c07081070216043451489df1446282422a8431048a0a741428a1313fa083c0c58b3a803f022400f89f1022604644ea80e713d103461808031082a109402b804d01a227ac4f189f10bda11541a0893d13ca019c0e084f70a6e10c41ad89e081a30c0420a8057009a038406880d7064e28a45018945068211540b58a0d13b207045aa80691665035e0408023002e01cc5c9894481a30384018841d0802015c5e2813317d60c6c28e819f09c6017c2f885f301a2062c0c689f281a30c04011801717262832061c0a7007a031c108830710ea00f4053800b084a105445c82f30682002401b80ab80ae22ac0268455115a070427b853706b601ac454819f0be50086045802100ce01a443a88a5036a09240ce40a7807a029c005807d015610c445440ab807a029c00a800b00fa030c00483a90c7622b402b88ab030e17e41d28c7e814f002c01e807d0186005400480b900ae008c00b80310606281c05389ef18e202ac1d582ef08620c6c4fd8b8709c214dc0368c17129102ae01e800b06060054055863b142102ae01e800b0606015c6338a06814f030c21380e9015501f616283010606289a01ec00b00b200f406883010606035c09e807d111e106433a8117014d01f609e8015001603441808303007a035c02b8aab0012037403e81091126029c55f8ae3082218ea09ec00b01a20c0c01e80d700120374018807d01720eb432083730b860e5c2d081430279035e00a800f00fa002401e80b9011a020406b85b306cd04d61ee839681af01f400480d101ba17940058301007a015c200841501ae04240538aad11260b52053c4010012034406e800b060201f4053834102ea0e9428785fd0ab6180c1f481730925035e02b804d14e2295408b834108aa263452e40d1801201f401e81df01b6034405c808d011202041d68373072e0f7409f83670a7100f603e800905a600f406b80db0c0615e403e800901ae036c08480a7006204d41d683830a0104d620080d70012005403e80db0212029c5ac85090a3a04d4148823681af01f406b829918f20e9401e82d30012037418585770b82015c00a800f11ea002c1588439091a19e405e86628533005406b803d05a601f400480890102180c300847d091a17042e185770b420c2c018813d01860aa206bc015007a0b4c03e800b0012008c00b80d70c06180423e848d0b82170c2bb85a1061600c409e8b93064e0a621c6c3c906d60e1209ec0a70bfe0eb42068383027a05d206bc0a70172023404080dd11b617b422a887911a2035c1d682e706cd035e02b88cf0382019c0268401018e105463b811706820e3406b855b041e084c1f588d50956326a158c677017a19820efc07d0bed05ce2dd83c906d605ca03acb29095d00f603e80090046005c01e80db0a5e17fc03a8b92822300dc5e2407580fa00241738610807b002c181807d0012005408882b118f221e40a2886711a20cbc02b88cf0382020400b80750862067c466803d0292061c0b085250a522d3429d817903be083c148823085630444005807d002a030c15884270157022404080aa8563008c00b8b9306060cbc43c41d189da051a088c1110012002c00a807d0c220e4401b80a703a10856158840683a3019c181805718f2233c218863b119a23440a481c1030e06840b08525169a1324178817a8223002403e80d1874a1842060c5a9081d01f603e8023002e03041d382ee818301f400a832d01820abc045808117aa06bc0f640c180fa0cbc0e880570182019c43e887f086221ec0c385e8818301f4197831b07b2074400a80e900160024044801f0182236c46888790676044408b810f11ba034445e4111806e015c46781c1009a13540d084311199030603e832f06360f640e880d90012029c00580570182221c43e887f06760442068c3c101f9030608480d90012029c211407d83a2005407480d90012029c005808d01020854060838f00fa042420b836706360cac06888830847176c15140d1811a02041b3832b0636042405382c1007e03441a184230a6e01b444540d1811a02041b3832b0212015c068887d10fe070463940d1811a02041b3831b0212015c02680d118e623ac0e288f8882f0364074838f00fa029c2008415075610d4160803f0892042418d832b082e0d045e28888882f015c026841711d6034443f44178212029c02b8bc510fa105c44444358212015c47888ff1242070426c407d886a01f226cc341168110d626c829d094a022c04488df068610d40b7824509f60f041458221096913660468081018e0d9c268c329176101f605384d100fa0d0c5ba891b120a2e5c46f44d1814e015c02684d1119e234446a81c1022a325a268c0a700ae013408484d911fa) (q (ReplayFast.packedGroup 6 0x79c15c404b809619122dac4830b6a169a27cc04f09f11e8608b81b68f2f026c1a3832b00e6007418c47838f06157a2bcc57908151e5612e85788f1f097c3bd47838aaa1dee0f9823c8ef307e410b474181da16b239fc8ed086e242a21cc1f904be085a003c33b000d10d621a84388ceb0f4c33a457180a215c22f0c305006a0182001c0df000e0c0c28580d30022000c5f7407980d201e213cc4090bc22c6a13bc27904ee0252177c3e30b4d09d60448274804708842384017802e008c17746a184c61a82356c34706cd18c631888508cff2a6c0c489068cfb16bc1ff467b8916313a33cc7f9071a200233bc1cd08ad19d61f78b468ce707cc330466b85ce0ce2334c2e506ee0e5a331c65f101d18a61318628858b0b140ce466184c608f232fc0890caf0de462241ed812607b2328c1cd033916be04185ae83db021c0f6403b80762eea081c1210205191e0128bf28c8b0b24015464185920eac18c463f803600a41f6463b83ce06f2168c2d1063106d623b81b483af075c0bf46398906302a318c83d04be20c2315c263052d18a62958c1b16cd18864818abf06022b0a30ec4410f2d186e21b87a48c031e3c3d183550f2917d62fa86008c23098c40640c1879e0302301c6030ef21dea2fbc5f711c629fc53c41a783ba069a304c15d031d18160ae8b668bfb1e741c687a0891f0e641cf8afa84eb122c13a408b88e6080c247408983fa181202bc057011602222fbc5fd0bed18160ff802a86970d2c1b3460384ca09ac3c145ff879e17fa300c83704d6206a2ffc355081d17f60c6818711d90df6245837d03fe11c22fdc263047517e612f86ac8bef2a4c53f88fa8beb099413188128bbf153c2ef45f3816202cc23842bd96ce098c15e45f183e607c440845ef98662db22f6c1f90bd705c458542cf87c60b3a145c7a302e22182044c0890516088a2f4c3f50745179e51388b3060628922f2c20309190ae626282b885c30b841cb45db8b0a14822ebc3fb096916de25e84b6887b05c421e45af81220d9a2d4c37b05e505162398144859f0f1c16783b08b3b119c28840c186aa03022c3c2d3071915e61f084b88acf11fc601838c8a7b2c3c246445b803600a4177442388b6108a292c5250a920824230845d091d14e623f847d104914be0f8847f042d14ae0ee82948a530f341c5420388f611fc23e882e84030804101802a8a4f11dc57e45258b8a2fda28ec47b185514460ae820888b3057420c438f88fe0e3a14ec29d08b2118461545058eb60f1c3aa414388e6050a281c6f7078e1bd214ec473053914061aa840889fb1ca41e3872a89f711cc24744ed83f6311a273c48d08f611f43b044d9825e1a5226bc745079e1d6a26ac26509220b542dc840315d2169a268c3cf0e4913363ae83cf0e8d132e37b83cf0de113261ea83750957012c0238396879707741e54475812203f221cc4390e91113626b848c88932c3c5b64439878e1d2a21ac3c9079a1d4a213c0bd028d030609780c0884711d460a4387870e124220ec361085510660f88208880f00a400e8406882f09540fd827104a510360f683aa880f0b2422643ed85de10ca1f4c3e90e7e0f3c3a543e987a20f343a04147985e051a1ecc47502850eae1a3845681f30e0407c83c2871f11dc247438783e232621adc06900ce18b40a9843712990cd622981bc866306bc22b4307892a0302146c09105190bce243847085e30e9c06242d584ca0742167c5910b390b1601281028587120c13284b0857b2c645df42b184c62db458b8bbe827b04f42ef4147891a16ec2a08589028d0ab664c8492855316ec249429d8a46134c2dd8b1317f50a6e05e8696853300ac101827586fa11c2122c3e30bb108ae14d8b7109190856261842a84232c3424941df858612420e8cbf90921073e0b28432836b11cc23a87fc82f7046c04a417383ce0052004c0090cad05be004861a82d7023c07d4161827a155a0a3c38708ce082a0a2c49508f6123a0a1cb6f092504f62de8b6c81cf120c57540d780ce314a068c33f173100e601c814681970f1c60240c382320fb2055c4c50579029e13285a680fb130403e408d83aa1332009c437002502060348b6480fb09d425b407b839e060a03ac00d05e9004e00984ca807b0fdc5a34021808e033200fc47b00e900562628456801f0a2c1678284801700740624009807a005400580890102007c0108009001e08ac453400f811a020401180170606003c1b3807d13de0bbc10a804d872212a2007c301060601ec0448081009a003c19889ea80f72ec418180890102013611589ee8013008400f803d0016002402b804d00620c0c070807b0636029c0558bb1140e25245ea806d10e62842055c329065a01f2053c07b014e051419a807c814f2ec4197807c80f703841818031011a020402b8023002e0d9c03e8a0705de0e442188bd513f628440c48149170e138429b852706b605845d48948809b007c01e808d010201341b382ad116d013601e8021003e0ab426888b68043007c01e801500160024046808111ee01ec1698301007e0b141b388bb06860cac02b88ab08aa22b40e088a70636008402688750a5602ac45282f302de0f0445c407b802a007c47b803d00160024046808100f6229c45982ad019622da03dc8f7094e02e402b8031060601ec03e8a07086227ec0c489ef18e2) (ReplayFast.packedGroup 6 0x29a02cc9b914c2036c50a4057874e096400b805705ce129412b888305ca0bb402c83e10e8e1d142ec872504c60994336866280b3129c5a3805705da0de407983a308e202d402c40f384b20e940a08057072a0b9c00b848b046231f434740b394b6279c5308a53149625540e0814910de084a02bc379094e0e5c1d38057073e02ca02bc4a706f20e5c1d381cf01e5005e25284a704ae005c441837904b2081c1d283970cd20e9c176814100ae08c413c8287028210c444b8c7d0bf2241c543818d03122ad403d8a9a80af197c11b805684f30a1c1188a6118fa17e2103c4a5002e220c1d283a7072a0ecc0058207039e197a103c2590462095c1438141069a081c13c882f0bea241c56382fb158a0c043594279850e234c5328a6114c617d41808856840f0964101848d0b76170c2a085a1040e09640a080b904ae09e421c84490dee17c41054449893e129c1aa844907c202ce0e780b3018910e63468723025e1ce213cc49f11a62994531831f0602103c39c4207828220bc4698a6514c60c0439e4017802e00f60d88432802f00f418d825704b21294584845b002e012c44182070e3e00f412c8257040e1cbc3b186cd0ebe098c24082790bba15545df427984b22c6c1f08c43035e054c11785f6840f09e410384930b76170c2aa85a10e2e10e4280875088731e2c41f88491096136c40b8c4307c20fbc45c8846840f081c21c87230d821cb439884db164e1c042e185a118860f841f788b90e5510e624985bb0b72170c2aa854b0b42140439e87610a521b3c62184390e1d14a61f083ef11721d72280c263177d081e24f8711028e124c10385b90b861c8438986bf0e3a152c2d085eb0dfe310c1f083ef11721c6a13cc387055a07bc0f9823d8cae1bfa01ec49f04ae096428087e50eea1294253803d10161f6413187ed100e120411e83e107de200c1aa8278847b201c3ec826306f22d1c076834d181a1f3c11e8c2d0bd9140628086f287ef098c2ec403d86f20fdc01e848709720bcc09088948a03095c12c84a7094a1a6424985bb0b72170c2aa858915d216844418501168e310c076822f07521f2c29487d7100a16b43e6452985b217fc64685288f971f4c3f785ad0f95140624f83e107de1f8428086ee8fc31f5c3f0824f10091a6606482570636096425384a5036210cc584845b11ba0eb433a80fb17ce023c22a823702fe31f42fb869891bb0eb446dc67507de2f9c21548d981da301a02cc05902aa1912109c1c7042522c626288b08aeb0cec2ba42e187ba0b82031c02f00c50fee24383fa90fb026c43e452588ee149231dc2590c7517a624585e891af0d244664389871206da46ac09709fd233e0238b2085ef0bdc56a44fb8c562dc45b64423884613ea446c5bb0aaa08f220ec4c307b6107215bc259098a0ada17dc88d120d05de017805f09be2d4c2b68067009e045c1a08175169e004406a817705f521be0c3886e919b10942e348c78c8e0082462c393019122fe52988bb9402037c476416982d23202201c5d90806312a3c1c33b06b116d6131814516da17642e284030b69198613185270bb116d62b2862a8a9b16d42ee85e30a8215542b2866116d1149e1f08403168e03b43c14523890609940f88477092a148c25084b30a4e15342af855907c6302c330c62b0b9a198245cc3cf0a01000e19d8002916f042409948b3817a1c9a1a9c35307ca1122420c25f04d62102458c25910e5046e057811b01f922be04b804100e522b626184a89157121c2a8485f893213ea174c4c315d9033e26180ce826b0ba409a433989460ce242ec85f08fa217242fc4bf08fa11ec42f400b804e002a454c0bd0de90ade0f382b68a87150c22c4119867a04642d146a981b2032463e46a1815e03f22fcc6a10bf2099413586a8914f01143224213842605e21f5c40507d5228e1818062906b043441a489f867e072c5af45718ae20bd244dc5850b6115d617f8bc885f3143c2ba82f8906b0cf457846af86860be2353c52b183614422fcc6a10bf21aba350c6a10d4d18c62fa86309033206413588348d6f226c35b46858d0a1b7405e86d087fb12f41fe40cd8092033244ec04101991be606c80c8844b08dc11246a3968215c400882f4884310842e346938d261d3405e86f88d431a84351489b85361bf244bc8970d05204613182651021225e365812f0d81225605a80fa8c2309943084893888206aa247c48f02cd224619683b910c1223653080df14290cc62528330805300a4013820491171d3c1e6875a91131c641e48716910f1c641e3871a839f0bb40e7488387ee2d6a3c1c2630f0618aa43fc32f09fd21f619984fe90f704540db43fb87f6316a3bcc74f017a1bea21ec485087909d613a802a87fb121c1fe84b889b709ac23f877909b62db243cc37905a11de60b8877890ef013c0288055116921d60878107114d21ce1ea84a88b1f0f8c2c7487188ee1bea437c1a1160902ce05780b30785004e1a18012887312140b884388be7191c06240f38be60312056c0ad01e5219e614819c90c30d3c62b485198522c4241bc1c3168920c60178060847b07e411e44f38ad613ca3acc7090d9605c43ac482f8e621d74097869688130d1419f84089037086c40680511769204e6418062901b085c10d811516b1200624384b507ee1e961a783188f47075414742b984b2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c12b80a7110e00f400480db04ae051c38b40db84ae0964388801704ae029c01e8009094a1c6444380db02920e9c34440db81b609740b08c2b041611e423d8547031a1c820b0c45d03e2123437f85c3091616842058c1307c212e439040f38c2220e201ec0170dea029c37b82570dd609643768503036e1bf4243803d036a1a1a01ec2a90012005c37a858911320e9c379400983a2002400b86f50de6029c0e880f30916005c2818259007a12941b586ed0dee06dc24986fd0b7616440b083b081e7074407986e88013074425380b901e600241b983970cd20bb437481d38112311a0dac12f0369074601e81f3055a055c00b813d827a10ca0dbc3e307ed06d624985c30b4212946258795081506362d08578830f161c219403d814e095c38d8257002e029c44382590e2200f41d380f3094a1a2409787190dfe122c0c3840b0b3e16942de856516da2c74390825d096d061e1f083e30e4212e412e8c4a807b095c0c380170e320dac0538887092616ec2c4838505a600f20c3c2570e2d03ce0c380f3002e095c38c86eb0ace0e1c16981570865061e12c825701e61c4400b80a7110e129438d8717074e1a24248812f0b860b542d087210256102a0b0c3e1096903ce053801704b203cc27e847f02c21ca4376836b070e12340ab85bb0b123064219416184b203cc39384a70172005c1b98397027b174c198412b87c22d6a079c4910b76155457340c9874a0322053c3a9014d02d65cd805980b202d439840ed9612033205ac26b0e01029e00b8257074a029c05a80ed01e61d54060874f017a1c7a079c2b1111203cc38b40ed8dea1bec37986eb0dde11ec27d83f7091a04a41f085bb0b120e3416c841d0de1036e14b855f0ac215042de8bfa816b129405a85cf0df902d61d2801704ae129405a85cf0ea102d620080b50eaa1a4438c885d1152074a05ac3c9016a03cc38f40b5817a02d406040bd8b1a226205ac1f30792051c14d848707e612e412e80b50b76155411d40b5964e1a4a053c3a5002e096439487270e5e1bb434583c9084d005e12b825901b6005c1d280a7016a1cc439787110dda1a2c0f988b30a3902d61d48016814f005c1d48257074a19d4076840101b60ebc0538187027a04ac05a80bd02c21d420c3c0a7002e0ea412b867501da100406d83af027a061c095c6fd0dd6184c3078b6d04c60fdc27d85c50b560d14095856500fe07145bb418784ae036c00b867501da029c0c38c370e41061e28e816103de07c411e413d8d2e1a1c0b08688814f095c00b83a507520fbc12c80db0ec6310c05340c18ef21a52053c0c9050e08c42fa86951372285406e8906802f096412b80170182122c053813d092a06340da81870b6a1bfc1328403071d06d609e825904ae005c060848b014e1c441098700831b04f412c8257002e030424580a70e36084c384413d81b61d7412c80db0e62096412b83af002e036c06084790916029c09e80590e4104f637e87310e421c3c24c81f3071e074c0db81d10b9a0862053c0db0ec61d6c25386fb0e5e0ebc053871f03f21c32060c25701b6005c09e80c10ec6036c3ae87210ea212641e683d8818304f412c825701b6005c0c683a708e61d7439087310d2e1cf424c80c106221d1a0c6c0db0ec504f613c8259027a063439740a78e3e1bec053870c831b0634253801706f20f0c1f08871074e06d418884d6836b12543ad84d91871063625383790786096412b801707c206d424a888b0512154c38f872f04c612cc22e823a827b063409e8259002e051418884d0831b04f412c872a827b129c1bc827907860f8412c825701b6063414a813d0fc10a560c68257002e16d4375418d894e095c14a82b3079e19840c642b3894e0de413c83c307c20fdc12b871a852b005c0a24279878231020fcc5270a4506de0db847f091a16ec2aa81f90e421e3c39841f98b5a135438841b78dfe1c3c0b08700830f1bac2da86ec80af0acc17e401780ae095c06d801704b20c443a287250e2a0f840c384930b7615542808746830f1f743ea87f707ee1fd20b0c1610ce5015e621805682230d3460640db894a220a02bc4a51106005c12b818d03f2015c02cc25f1719015e0cf825904ae005c02b818d04f207cc0fc8287094e12941d9812901b6100433a83ef075210ac076823101921dec02c8a151372155c35b8109022216f44b68b6d030e0cac41040db80ae036c3a88257002e063438282130e9d036e1d9827904ae005c0c6849f075e036c0f987630e1e051c10c84910b9a223206dc3b304f207e412b8017031a0de41d784a701b604bc09681b70ef603b41e183e1014e176438641b7833e095c00b818d04f207cc0fc85570b7a061c5b6870c830f15542af85590bc6155c2a78b13083218e458582c304160a540db81c9030e143206dc1f3075e1c2405383e1021a2d1c076878f0aae1564589854f0bc6082c31c82c301b60d141c443b384ae005c0c6827903f2127c1bc83af094e0a5c2af85630aaa16843bd80ed0cea0f0c1f0840b0eba029c38442798dd2095c00b818d0df61bf4109c48304d6129c2ec848d07c216ec5a385550e8107e60fc820784b21cba0fcc25904ae005c0c684a706f21c0423f848d0b7616e4398855515d209ac2d688d90b4d06361888714829304bc38d40f3828e02d638b80bd0d11029e12f81f90a9a) (ReplayFast.packedGroup 6 0x22c0cb85e6801f0b2400740f985860ff40a1408b81160c440cd843301160a64173843505a617942dd85410b1203e417483f38de61b7422c870485d30e141c684670dea144436f4299865a038c12d82431155066e04582e904b610cc17582e303360c9c2618677030a08bc1f985f7162a0a6420e43f388660b4c04582e7097e080c24685bb0b1203e214cc39f053103e6364838d0d8d02ce0ae8386811f12f430e408b88660b4c05980f9040612342dd85890116023c1f9840b87d2108c0a28750811f10cc11780b301da03e40c2840b075a023c17d81990bee2c5407542fb85f61b12268c77108821d92047c63f030a08bc32885f7011e1342205c08b07e70a5c12d828d851a0a5a1bac76708821e42146c2490ce9022e219822f016603e4101848d0b7616240c282d306ea0fa4045828d0c2217da1bac43309861872146c28d05f7110435c428d8f220e343c940f9897a220c30e40b388660b94176865f051a0e941ba8185045e02cc236820104b60a1c439839508a6219c1f980eb0bee1a0c02c82fa816710cc17282ed0cbe0a341d283d5081602cc0cd802b073e03e2059c433187a0614117825b050e21cc1d38453028202ca045c08b028a125c3ab428d8cbe0e9421982e5074e10cc61e8185045e050418c828d03da02ce2fb88970165197e21982e5097a2002322c453182e06f231cc5bb0aaa1e043c48ae70f19188622d86510cae190230ec5d308ae18460f68c568c1f1d1c22086e68787131c21c408f8c0617641f084330c7e16d42f88b09010a023c049837901f619d41e18367094619da2fac67f150d17c60ce809318ad17b60c380948bd70c3404a45e7890e22ac0ea85508bc712f42da8315010a0d9c33b45b5829e18fc0ce45678c4216d42b345d785d610ca07fc09101fd154625e85d70aa1177625e879708ad175e5e684b4806700cc45144bb90c212ea2e7c3170055003e25e87a506320aec048800e8663121c198425f84be204440c412f8e5e04bc3ad44ad89a6108c2e7429b895a223c182829a8bab234452f830114b9173646985cd14c5028e0518094851b024c146425f9076213c12f882c8b9f125424b885887930f243a745cd860229922e4c39f08e116b62e485ad06020c1457045c995be244c1818adc8b6b0c141818abc8b5b245417f891685ef16b4476416d8bce0bdc0b688b48b5b2a7c1818aa08b4b106c2ea459f8d361ac435986ab0d4a136c35a41e38382078a2c6c3290d59078e0c581e3170a017a2c5cab9156e0c0447d4587952a0c0454b4571858215c22bcc085011e04fa2b8c8f511e20bfc47942c185820c141818aa885830b04558456791fe0bfc48042f7860a0c04516422785ee089c340890c87930f243aa422799120bfc48441d783ae089a2b1c1891541084610885fe8ac31f1422c879c8abf01ec22b454f82e21f8a0c3c4c3030d0fae19e83ea86ef0d8457a42e186ee0b82072c0e5118915360278b4e8a7b11cc4384529838a2f42293c10d17b90fae08683ea802707240094523893230d2224c4490e99147637983d10de114363a883d10e8d06d60da86c48a071c0c1e787088a031c141e8870289ab135436344fd85a6108a22fc3a70465108e22f842289f71e041c3877689b31ffc1c3882888bf117c1c24281850216da26ac3d10d89134630e8768897304941ff44b7908611043dd417f832a05fa259c6d908821cca248c4410f5511ae37184410e8511261e8874288730f4c25442b586ce171c05082b487f30de41fc8c0c88170dd4238440386be02521b2c47b078e0f8c29e411983860462053c365014e214a079c0f3102a03cc420883281e703cc12f8611103d0cc625e83310aa10d8e0f5836287fb1ce41e7873287e7021457943ef890e175a11ec1eb02f70fec11e416f82de05ea109c16f042508660b7821883a705bc0e943d982de233a011c16f004508f60b7823c879b05bc453404b82de012a14cc16f053109de0b78276877f05bc32243b382de197a044c16f011108060b78200871f05bc5ca438982de30921c0c16f183d07960b781e486ff05bc5fa409582de0252015c16f00550d961e887328663214411dc46b047612d2161c2c3092a1cf217cc2ed189a0e5a03bc077187a010c21942c385860b6e25e888285ab0f4c1f882bb04862e9a168c3d709510b0e24b873685830c0455542b385820b6a154c23305690a6e1808a74852f0f4c456429587aa3042144c3af06310a0e1f78c4084a311c4128886684f311f423f877e84eb172410d426b8b960b94219424d85060ff211ec2771155081e00481bc81ab081c06a400d8d4600342b8423b877e0d3c16842198cf609d2109c38106fe00aa105c33f06b9081e1a182f883f30084066843283a30cdc27f41b5879e1b2a0c3c36508ad04f624a8499107904ae0958107021e278a095c8e913ad036e43a88bd0212229205ac121049a225202cc0b500b21c82053c3d10e6900f63a783d10e89008e0448022802f00c4070805e8013095c2528017014e002406d85050eb600f43a787550e3e0e9c34a812f027a158c2d08c13081604ac3b1413d825e2c74315825d11561d8a01ec1b1001200f42c58017030e1d5201ec547007a095c004871f03e6005c1048157027906362c5889882c312040a4c3e31635036e0048206807b1bec004c03d001230dc05382570e36)) (q (ReplayFast.packedGroup 6 0x9ce02780551215097e46180df06022862121ca9f06822a8a11ec37b07460d3c1ff423b82c610ca118c64716e508b65238a4506022322005c00b05c108ae02185be833306642f5421b8142100a0b7c09d02dd08460a5817a839f12f422b41778012096a0adc27f0b6d052e262836282870f4c46d40e189820fba059c5db0b61013620c870e801f0134007808f81f210ca045c48b0505003e070808f0012023c0598433032e0eb41698645115a0a5c1e285d30cee003c24985bb0b12050c393808b0e2e0ac4379414387160e34454869081c30134219808f001219141a684a907520f7c1bc83b91819023e0a5843301660134070814304fe178c047414381c2052c21982d30166013412e848b028611bc0fd88508287122c32b847106d20fa423984930b7617142de85890aca12b41c282fb096e14ac36e40e181c216dc02640e182960d340a98143086602cc169804d045211bc0f78c0d07c2038424985bb0b8615042c485a10816183c259815b0a221b5c1fb86d482b705dc3784159847611c20a5c0b302b2052c026827b04fa10cc05984c302b60eac2f6414b8866116c0a5415b8c22090c14b41598866116c05981430297096c32884c3052e19020a1c04d03f6049e0a9822881870e6421540b3809a10cc07c804d018610cc07680b3024e116c262814309ba19441d583ad01d613142e38456828702cc1ef804d08660d3444883bb1819049e026822d075a02ce21980b3009a03e617682e503a502ce02680b3018710cc31d88d5008a02ac15c83ed043a08842e840b38866013403e863f02a6030c05982550ca217dc07040c38c7e054c02684c7086602cc12a82a70185038626a82fb024d030e21986410c4211b414140b3898e0f0c05986510c8102ce0fd8271045101ee220814480b71fe43f887eb05b219e2026c07b00b61c1403d805b0a7212342dd8541009a10cc07086f3018602cc07c83f309a903e6169857b0a8213140a2856106460d4433b819b0b6902ce3c880b30f7d030e03d805b0a7212342dd8541009a10cc07083f306e9016e061807b00b61404026843305a6038407c85bb091a04ee23e870a81f315042c483850d7a167436940c38dd2016e03d804d08fe016c07c848d0b7617042dc85c30b12166c2d081430a96147431f818108660b4c58480e107160e141c684d10276056c231846706da0dbc0b8843d04360efc01680c301b2037411988ec8187152c10b880d0a1e156c06181770f5a196440d8159029505de22088b90f61050e23f80f9091a16ec2c4807b00b61474026843305a603841c5814302bf1104378415b8f6611043f9414387521a1209dc4910fd103e603d805b0a3a11fc24685bb0b1213f4219405b88fe01340f8805b093e109c615848d017e02ec2dd85b90a8216242a5841908660b4c1c2836d01c211ac17d817108b2056c306881a81c3079c31d887d0029016e03d804d098a0a4407083e90866016c164880080b705143ae873d0d9e1d1c059805a81c301ec31f804d086603e4070850d078a0f4426a844909b6137438a40e1809a01ec31f843301f2051407040f9898a05dc0f3865105aa09cc25d40e188fe12342dd85b90a96162439e86cf0ec21d1c16c81710166022c29786e70276097415c405b85b20f3c24985c30b4217042bb85bb0af608441aa88b906160c94086805b00ba2f0a03dc0e1009a01ec0f3818508be17da070c6c5009a01ec31d88b103ce038436183550d920d942ee86ce81c30e94365407b82861b4c0a180e1039e08ac1d2807b01f208c413b407b839e050c070822b074a013403d815f096608c636d807b009a11fc24685bb0a8210642e0857706aa10cc169839108aa0c2c157856282bf1ef43e3817108660d3422a82988287073c07080b3074a013424982310b7611042a0825e81c31ae435e804d074a073c13c848d0b7608f42a08b6b0832057c2e185a10b8215dc26281b50522050c07c8497093210cc16982bb01c21e4c15a878481c30d542ff88b9061604340708b7c8577126424b879f0f0e0ad612a8872847b110436241cf847a1eac3d481cf045601342198185069a0ad43d9423d8dd20e94115823d0996013415d80f90de20d540a1843308aa0e44157886c857708ac0e7804d088210cc0c2834d0fd21fcc15ac45502e20a6617b8391055d08f6265804d0fe211040a2823d1009073e1d2804d0ed611fc0e7423189262c8c1184277874a1b8212fc605101e10cc1c884dc8463057422c85030a4908ae1d383a5009a1314119843307560b941c8801518920ad42d788010f45073e0da84d1028a217c3bb876d033709cc4554177898e0eac00a81870ba609dc1f882ba824f05140a184990f1103ce12e8bbe81171a5c37e8c870ea10136045804d001210cc173864500e70cb4254404d833610cc0458197050e01341bc800900e6116c584820508e211e41a68185045e123432282970b8612a42d08315182e0ee41de81bd075a07640f280d9024e04a4115872501e62a6c2fa8907158e25b45658177142903ce07985ff04bd01ce0458009009a066c0cb828710e60e9c1188493030a033c0a084530bee18e444b860314c10136045819b0866065c004804d0ba619141a684a907be08bc143841f07521aa42fc859f158e2b241818906809b10cc0458009039e0b940268453037a0c6404380728337) (ReplayFast.packedGroup 6 0x2ca04bc0a51542012c551809714a610141118a01117e22dc290858504162a9206bc00108da11bc042819f04a1012e0528aa100962a7406b88ed0bc2137c2b68575021f0e7454f40d780962a740528aa1073a2a7c0438083010a22fc1bf8961064209fa025c0a51542012c068c33f1549012e00080a51542012c1ce8a9f1402035c47680070a16034206bc0d9000223b406e89a501622cb2068cb51016a28d2025ca9b010e021406b8a5307122a4c0e180d112c223b401780670002088c1ce8a9f1402045400684f901ba17dc4d281510162012a06bc8ed014a01d455040d1814a2a8404b88ed14a601d61ce80d1153d00ce0878356800309d44b080a5154201d454f8001010e02141578a530712035c019827f08622a7213fc0a5154209fc087c5810ade15d2019ca9314f200cc5bd803881af021c000808500ea2a7c13a82af14a60e244b080a515420c8454e80d709c610c401940d78636000413a8961014a2a841908a9d059204e451a8087010a01d454f82af14a60e24549833b00aa280408780d715490abe47680a501a22a8213ac0a5154201d454f88ed012e294c068c003140101d61ce8001810e000403a8a9f00af0e8402b40758106021404380a515422a8c2028a5306fe2584476802f013a2a4c111807506422a7455281c501a2092440940d195420c8454e8a93034210c453c40758106021404380a515421014529837f12c2019c476804f013a2a4c19e8223154a071429480d107ce112c2c140019546000454f807512c22a9413a8a93013a294c02a8223014a2a8415785b10b0215f415a8595088e0faa15ac2230ade1aba157ca5300ce02945508223106909d60338055014a2a8419e8223038a082c2be85a3022f045c500407580022a7c03a8aa2806723b42fb803314f101d60528aa1067a088c1ae809714a601540528aa1067a088c2c0857d0ade09d403a852684eb02641574001954609d400042af85322a4a13ac0a515420cf411182af0b02138c14c8a930132027413a8960853307145524001814a2a84551833d0532258404b82af11da294c0528aa1044622fc02785810afa138c293800100c10abe11180a506ba2a8214cc0a515422a8c19e822300ce280402881170b4601fc2be83af06ae0c6c21442238446021c14c82c715390a660528aa104af0c14476422385ee029655288ed01362584017809f0446029461d8257117e0182052c0a505030e7455140a581422a4c0e288ed009e026c4b0802f00ce027c5298345021a13dc2d185370a320a042a680a5134a2cf40ee8130814b027c529810d0136258403388ed068a028454981c50446013c06b84e304ea30ec1408271008e28041cd83a1089e2bec05282cd00550a0604f88be84eb23b445f883084af137c0508a93038a23b4027809b12c2019c04f8a5304ea095c2d1427586860d3454f427180ce23b402784f70a6e2a4c2cb8a788447027c529822304af0424500422384462a7c1a180a115260714476809b12c200bc033809f04ae22fc2a642578142092621885f68447021c163421782ba18a20d8c2810129066621a831107d10536220847709a504e61e087a48223065c20384c504aa12a420b83bd029a09c4088812302710536043814b063104e626282550952105c1de8197080e09c4088809106320cb41948433069a115c138814d194904460cc815300b1040624182170bbe169a067c1f102e209d422c40b782720ada053c0a7001e1cea053c6ef0e76033c2188157115602dc2dd85410222040410681530172016414a80a703110406261825702a610e40808c5f0025044645580cf07fa065c0c440cf8e261bbc0ab88ab16ce15242e280b70e75016e00980591156040462f8157019e016c0d88bb108420ae40f78223022102de2468b6d016d088e24985bb0a82155410486ed0dfa17ec37541118df603fe3b1871f057a1cba07ec4130cf9016e02c81ad0026059404481ff03de10c40ab834d02e603fc1f084570946130c1118b8b046e19a402d873b02221cba02dc4930b76170c2a085890b42082437780fd00b504462d6856701d20a4c14d40ff88de044207ec8b90de1033e009805902ca0c4c04440b788fa215202cc013080e0c6404980b7053201640a740b78026101c3d2831901220d340678059016e3032067c4070632004c049819d03fa311c31f405981fa2282009c34d019e004c02c85cb0f4a0c6404980ff029d062625981450e79016602c8189045d01660cf8013086222ac1a682b7032e06b402c8ac515362b1c4838ab5006a0704180818b102504e6119822f02720ae20d4c70d0ebe05c43664189898a079c12c82b90756005420d85c6802722ac1a6800f0866315c2e9808709fe06a40cb863b045e18c40c48acd15362b1c48385f50606004a0d4c433001e09242f8863f074e08cc36685f703b21d5429e86fb0dca1d140ae81a8849310cc62b8861019e0d3407fc0fd131e094a07ec0870126129412a840c819f0404007843318ae0b24049809101fe0b1435080fd04922c2406783a707222bfc11984a918fa114c2fb869c82030a6407f8027032e040207fc319032e03fa14cc5cb0c8e11d418c416f87a60f040b7821483132a2c4868aa115aa2b6c0c4861a850716ec2c88c3e84ff0bfc3c1427d865212a213dcc4f063109e60428bce84ef25c4440830112dd))) (q (q (ReplayFast.packedGroup 6 0xe9415282a1002e07e41d48c7d0d2a003c21882270d19009e18c8c57080e06b421940218022130c1d5828d0632065c20340198986085406185c8802f0064013864707d9004e00884c3022207ec2458471032e21e40f683aa8023130c008843302a6004c245808b18460d341d5818710f217a4238838100b5004e0a984bf002e05dc14382970025005e008843302a6005c0108013011a031a010c3d3052e19d45808b070c8e05aa00bc0110866130c00b83d302862c043234017898619dc0088433002e024409b83a9046602ac2e58318802f054c25f828f002500461d28431002218fc2f88009115a104400884310c7e17c425f80ed0ba6003c1a6801703ce315c0488c01014e0ea4060823704c1005e00884310c7e17c400488ad097e03b426185d30cee003c1a681bd03a201141f683a9059603046068083051e02dc119863113710046218808b074a0a5c33a863f161205dc0048be701f619441d48121055100362ab824080170dac14140078e7e2442001c4770a85000600180010501000e00689610022294c00189a5006e001c54e803f005e005c18d88ed18762f5a000c01114a6043400689610006269401b8347005e00040058a010a0e0a7c29b840100420d9a006c03506562a840088a53001a2a8c202833d063600c45d0400d821e0044529803506562a8418d8007153a003451a8069020e012c0198049000206fc04a812500722a6a025c2ff0676015427a400d8066012401a832b1542001c54e82ff06760044529802f0002048c04a81bf140204240064033806a0cac5508007153a0bfc19d801114a60c6c55184050065012601a832b15420044529802f069e2a8c025810d080a04ca01ac0490069012e018851880930044529834d002d00460088961006a0d1c19588cc806b2a840038a9d005e00c426f85e111d900c60038a9d0ada2d4c2ba8049153d00464768003134a001c54e803f005e004461d8bd7063600c2008c037000626940038a9d007e235c1ce831b154600d403640078022001c4b04049873a002c5514037954200bc4768bd9000e2a7201ac4ef0a12002e00189a5005e002a008c00110fd001e1a6800715420d1c1938017119a294a003c8ed006a2a7c19d8003134a00dc164802f00c2137c274856d0b0a0bd40088a01005e001c285833b16a205d451a8aa3172204e201ac35105ed00c6476802f153a2f6455083471199005e476801709ca147c1a3800106ce00bc200841502660434551401780062694018802f002e018401d8c3a8043000c4d2831b06560a8c4b0400b8f422802001c00307520322001c003153a002c57b8a5311da280401a800b15ee294c500810900062a7412b8c3b15420d241ce845500ae2a8c5528a9301620d140e28021113a09c44b04035806a00bc000806109be1384274856d16a615a42c280d300220b7418d804915422ecc1a58a9f04862f22024c0750b622a8a001c0030016033201dc4550491000e50080af146a00bc5a885070a6e002c584831b069a2a7c57b8a5311da000c550833317ca2582005c00b154201241d3803a8093002c5508395153a095c1c1802f11da00d42f084e10ad20b7a01dc395153a02e4017831d063e23b4182869f053a1aca005c00b00021ab2005c31b070600bc1ca88ed153a00d41d3800b153e30ec159856b09d20182005c00b17c100e60e58aa4805f23b445d8a53000203640178aa1084a04fc50080dd134a04740a08579007625842d7831b056e039415584dd1526012401c814f14f1012645d8a53000203640178aa1084a04fc08e8a9b028223b450080dd134a03941558a9303862e7c551810500762584027806709d6168c1a28aa4807723b40178aa11176294c50080dd134a0cac457402f805e280406c88ed01ba03244d2402f9176294c00080d9027e280408e8141005e23b406e89a5056e2cc2017ca01005e2a7447680dd134a0e5437c402f84ae2584068832106b215fc29b803a8003012445f802f12c223b404c804b1546012452980a51542088c00081b30bee019444d84e8800300bc4b088ed009e0264549804b15460124529810d014a2a84202833d000211b4237808502aa0674128824b146a2a6c0348293106d00be0258aa30092294c0528aa1080a0cf4111806306ae15fc29b806d005e23b2031c0a515420c8454e806b010e025a024c04b154600040428049134a018c28a806f033e035c51a811302aa06740548b8e80df018c2778083010a021c1bf896111da00bc03580a515422d740378a9d012f0c6c62b4063809226940418085010e0dfc4b088ed0446138c41880dd140101260418085010e0dfc4b088ed005e01ac0258aa3000211b42378223014a2a84058811b146a044c024806302a20f6415f81670862067c54e832116ba13cc16e406381060214043837f12c2019c476802f013a2a4c0528aa100962a8c19e82230bee0a6427c4049813a2a4c0418085010e0dfc4b088ed044602945508047009217dc53c8a9d00c606845bd8b5c80d70ebc0528aa100962a8c19e8223012e258403380b314a602744768a93009e00bc08b8a01025202b451a80d7016a01ac54d811909d504a6017804f00ce145428b84e309e22e7403181db00d502d605a8000822f012c08b8aa28167012c551810d014a2a842028129016622fc09940b380962a8c0528aa10446) (ReplayFast.packedGroup 6 0x11ec02c815700fd018e1b983dd05f2074a02bc7550dea00543838387009f1b7c0ae86c8809315040f78510808b1cec022819f000e0044377804907fa0622024c00700220c4439d84930b761504361851108ce1cf439b82830e71011600286d8806b09741144007800a001a017c015000d00a623f813a804f03dc129400984c6013a002c1970012009c2188015002200a445581ad032a073c2d78005050900a600a802702ae00a407f86fb0053005401a802702c605fc004816502ae139c2e085b90b8a15dc5748565008a1bac024822f0406000401486bb0dde1bf4029826316ee18ac12783e7096207040c58405005e0c22024c0570fba1f6c3f3835506ca01243ef40578dfa06dc37a804986fa173a022c4e70b7615041c38b67041207bc10c86fe806b0054013815700221bdc38d80390a7e15242a985c5006a139c0f9884d0bf6218a004c009004e10c40d681b30076114419c403b84fa115a014c06b0edd009e01380290012081c219845300e5009e0138029801200a40158011008a12a41a6803b07be015c4c740458052129422981bd0056305c219403b8056195c1ef4029802a08bc0a98011001e00a400080490d9a00043af817100762074410835500c500a611d8181002a08bc00781a90001008e5b38720802b079c00a81e7098a00a41d580110b8e008c0554029898a096413e40238052008c00885c70572088410e827a805300a402282b68053131412c84a902e600a40088197165e1632040c4fb0f4d011602282328047131412c801105a205cc2d78085015605cc26282590952020c0ea8029032e0c5c1478081077605940114085898a096400881730952027c2c64083802222c415b8af9057100a616d817b00520044581814b07bd020631d887d086501fe2628259001e18ec25483370865000e220800280eb071403a407d892e2f4a035c54f0f91001e20384bd090e22ac0038801096a07541088551049601aa03bc5d7001d00ce0198bb6805f00cc0174075806601fa038c033113d01be0198b4880db00cc5ce4069806613da033c03316bd017e01984ce80b731f4075869480b312342dd854116ce1c6202bc3b90951010e1f28445003d00ce02c86130086155431980810066017c02b803080ab055c01840338066065c3198043001e15042998157083213b4333805b0c9100ce02182e700861504019805502ae083405c820908ce065c2998067052a01a432781a70c8501a62c8853300d2019c1db849f0356183202acc090087188c021859100d22ce430f83110c4d010e319831b0086003c299815700b61832021c31b00aa055c0214055801e18ca021c5410086015420c861480ab1554019865315ce065c32a404380be16442aa803300d201540b28163032e084c32a823f0cca0904244804280bf155404081970c2d016e033889280b316ec02c4033806601663198b270c5900ce30c8033022216ec0cb84c5189209542c8854100b20c445e580550c2a10640ab832d0865016603b819b098a31240c2834d00b615cc1de805880b701a4033894f06b62542019c0330c2d015e32585910a8214cc034806702ae06ac104849f0882119c33783b7062219c2019c5bb0aaa00ca02ac0690cb62ce432e40338102184a014c02b032e179c01581970052002426080e1179621cc18c402b874e311c0ff802b018a00ac0238041001206f42298393095100ae62381ff03fa00240158033052a21cc26483cd066900ce0198373005604d4214403380560dcc09a8c47006600743d2898e8067311c01581ff03fa00241fc8295062a13241e681e5037900ae0478c4703fa07fc1d2848b001200ac1878033062e03e41d3839d069e001411e80fd0972047c02a821f00b501561138c7d0d1900ce62381fd03fe00ac1b982cd181900960ff8025091600cc112403f825e1a5201cc0570ded001e01c800507f60b6c62b40058072001421982db02b6073c0d68036800b0d3401c8055013e026c0508489041e054c455815b06fa0b6c01f8103043a0cc4000819f00da1b0c2e68ad30b1607140f0853b09c614b40bc817d000a001c12f805e80db083c036806f11f628ec52d8ab914162aec083843701be0352037c2730316070446080db12162444034802e80db09cc13b8ad30b16019c0e2818b01b600bc485403982b600e2035c39905e500e603e81770071019624280ce80c7219448640618b0e23aa02bcb670e3501561fd824d0361013e23b84a10ab22efa025c47f04ca1132024c28b1055011607482b8808707bc238403f897a056201cc4bd01c609f419681cf184610ca01bc4070632024c0a7403581e622aa014c0290b5100ce11b81d6806330240074021904a1e643fd84590f81006657784328023130c008836108ae00c400c801107b60aac26183610cee2c5200cc021098600441ed84a9003206e459f809908660bac0384019802210741b084c30cee0c3400c83f5012900c600883db098606bc2544019802200641bb402f868610dc2cc4019804207ac0f4801105c60bac1ed84c309520d8400c820104b50086008841d06c2130c33b83ab00420fd4051402180220084013c32f0865008600884c3083a0f6c254843106ee06ec021848e8027110426940118042073400880130cea03dc18a821b02dd004e01080130022130c214802706be065c2af805903da)) (q (ReplayFast.packedGroup 6 0x7c0b888690086008c22c804d16260532000c1850001003e245800e808b0c04022405d80ba011203ac3af07bd012e1ea804a80c70de4025405787ba19aa02ac0050ca100f601e83a500a900f601e831100c5015602b831100a9002e003802c800308bc005800080e70d54022406f808a08cc1c882268017002c0d4405b8016016a036c00b0d2900fe005803e80d7002c3af406980161802031c00b07910186005813c807b002c01e40598016030202bc00b0a09015600584d680a7002c317404f80161b32026c00b0e890126005875a8087002c372403980161ff201bc00b104d00d600587c28067002c42d403180161cba017c00b0e3d00b600587628047002c37d401f80161c3200bc00b0f35004e005874e801f07ec238400b800a002c009800f08660b4c018800709ce16ec2c480170ffe0e3401340178016004c00b800f08660b8c03b80890022001c27386f70622122c025847106d20a0a009c00b0da2002c00886f7002e054c0038013003e07ec37e80350099007e005800700221bdc37e831100960d941a88b81029e10c419c86768027002c003801109961bf40af81448017004c00f800b02ba001c008802d092616ec2a082090072119c188804b0506008a016c00f002600dc00f800b002e124c32b80490b75004e00f800b02ba11cc0168017092607ec2dd85c50b7a15042b2820908c2119c00380110066054c01781990026195c114804b04ba14ac3a38283108900ce00880070016005c0fd802d0622012c02284ed0332007c0ae84930b76150410481f503ee1174232820d0b8a15942e185a10b82166c298858900661cc43b086350ea21d740ee852b16f202fc1c686090326071c09682d700de0c04204843a8067007c0ae84930b76150410484670b8a15942e0853105061cac0ee852b091605a4304402f89da005a016c111002d002e0168017061e018c019802f0926004437386e10dba002c0134033802200b40038017006600c42e580628067066418d86e70dc61b5c30586e1028a010c026844304ce09a4034402d8022003c0ab81530b96001c27385bb0a821624104820d03de07dc0fa804f0d0a03640228bc7069a0154025853516fe00b42b8822700a62be40b6829b021200cc36e82d70719015632b8016809f055c00384e70b76150410481ef188e005a00fc057000a0164013804f07c60f1c02a823916da0d942ec801f0b76170c19f81cb0b221684609810b07620ed41b880f10a2e181c0364059809e10040da86b900f61b1202ac6bb00b2124c2dd85410d7e01545b340598d76013c35f80570bde2db40ab800f002e1b1c219807700160b8c1d9804a80af001c367404f80221b2a026c245004d00a616c8044804f0c44025402187ae012a00bc005004e013c219834d000e005c188804b02ae01140088029091a170429885bb0a8216f40c2847300ae01f40108081009a20243da87d102e206440c782c10602069411589648043005c188804b00521234005802080af1bdc20c87088043009c0278433069a016400b8311009601140088029091a170c2d085b915d217042cd85bb0b22150418d81990e9600842c7840906ca0a0c609844705fe0c14231843f16fe2e04029802d110a18dc0654027809e10cc1a68059002e0c440258157008a0044014848d0b8616842dc8ae90b7616442c485410332009c1c6874b0042102403580d900ae0d94065844706a201e40b64057800e01fa027c01100b2001c014848d0b8616842dc8ae90b7616442c4854105a6015c025838d0e960184027807300ea01fe3ff8419105101d602c8011005212342e185a105a6015c2dd858900960e343a585910b722ba4030804f00e60a0c23382ad0de5013e00387b70f5e193402787c480e70574379406180960e3400385fd0c7a1dcc3be804f809e077a02bc311002d009e003804b071a1d2c2c780270bfa1f140ae87fe804f001c1c6874b0b1e136200bc00f0862003c02c8011008a00142e5834d002e0f7c01b853509ba015a00bc00f00b200141a6801706f2009c57d8471040a0e8c022824707722ffc5d88057845e089a013c059008a00440078005075a0d344638315004e089c2e380ea804f0c540088059001e00141d680d9073e11b41a68185045e2be426280570cee115c0a781eb071e0a84153802680af1314148800f00b200145bf8877005a0ebc0228011005212342e185a103320d4422a8279029e08e426e8c6f077a097402b85ab0bb20d1403980610baa103c03a407382560f9c3ac4057800e0044007815700ae1bf2030c1310a36147c28980f5045a01cc1a2806d038a07240304073947a232c0f18a3880b3011400280310c8e0d340398059189a0bc202cc4310b960a5429a805880e70014018843100220e9c035c2310b65016622f822680af133429283870f721104411404f87c6039c1e382ef0b1e304c137826d081201b428b8ba30195012e008804f0e521d4c3aa80570e321bd4025803102ae0e1c276870680971bd40cc87490096001436f404b800e1d5c0a280590e0e012c0d1838680b30114003875716da17142b28147017e02ec31285bb0b1215040fd848b06a611c41b486c9070a14445bc852b05ae07d4096826700dd015e37a8755000e0ac43ab404f80d61bd402b81110eaa00bc3ab847b009e0162035c6f500ae04443aa802f0eae) (q (ReplayFast.packedGroup 4 0x2ba4136887b095e14242228066801f006c12a80030046006400f84c5003a003c00b806b041a05c42a28531031e076401d401d803609545ff80210046006400f8b6b031a151a00dc019003e001c01181f1008600c401682650d4e013a00cc111004607ec0218031009e001c016801904ba049a00cc49508ee00f435383cb0a56117422080110aba01340248ae90292009a001c3a7003200741d28025086208cc001805b072215e4155818300350096002801d0b260e9400c8373074e0e5c11984a7004a0d3403785a500b5009604885af00de09ac17e401d874e007402380050be500761ca8432803717dc02740198032122c0158373011e2bec0b3401985da10cc00d8019098a044400e83730956012c1ee828900aa0eaa00cc025074a0e9c0368029008e01040a0803f00320d4402b823700d201744694019807e0504176823714c6299c4698019008a2992012c0250053164c1d283a7005600f401f80070052010c0268049005a110429e8306805301340398048804b0bc41d38024801f00e401a815d002d000e0a08235072a016a000c06300d6001c0078005000213740258021009e061403b843302ae008c01e8079009a00a40198037006a12540014079807a007c0b8841910d62c4c021814d009901de2188077008605740114077807a) (ReplayFast.packedGroup 3 0xc011804f000e0054000815d008500060088007002a00040cc80050a4600ba003c0310012008c0218007005a000400b4009800e065c0308023007a0014017800900590016002800b0882010a005c04d000a009c000802f0016008c008806b002607cc0248053009e003c05e80bf017600343028042801b0f8c1b584810936127429f8b1315d211a40068161095e10bc21680ef00be01c200bc02f042e013a007c36b059d0006008800f0036000c26e80750001003e00d825517fe008401180030032007c0f88007001e010c02c802d0092036424183e3009e01ac22c817100ca14fc0808051022a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19738 : (runProg 6 (evenMask 217) (s19738,get4 s19738 0) p19738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h68 h75 h78 h84 h90 h107 h108 h114 h116 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u101 := (R (R (R (R u117 (R Z2766 u113 113) 117) u118 118) u119 119) u125 125)
  have u85 := (R (R (R (R u117 (R Z2767 u113 113) 117) u118 118) u119 119) u125 125)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u21 := (R u85 Z1023 85)
  have u37 := (R u101 Z1871 101)
  have good : Claims4 f s19738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5390 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1279 121),(R (R Z7217 u28 28) u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2454,(R Z4030 u115 115)⟩,⟨⟨(R u71 Z319 71),(R (R Z6721 u28 28) u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1597,Z7514,Z1597,Z1597⟩,(R u57 Z3029 57),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z6832 u68 68),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,Z1822,Z3412,(R (R Z4953 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z7042 u75 75),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u121 Z2128 121),Z3691,(R Z5101 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5462 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1374,(R Z7258 u75 75),Z1374,Z1374⟩,Z2495,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R u71 Z370 71),(R Z6745 u68 68),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1637,(R Z7592 u28 28),Z1637,Z1637⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4799⟩,⟨⟨(R u71 Z745 71),(R Z6860 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1937,Z3475,(R (R Z4978 u14 14) u78 78)⟩,⟨⟨Z1088,Z7088,Z1088,Z1088⟩,(R u108 (R u107 Z2223 107) 108),Z3762,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5597 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1472 u21 21) u30 30),Z7370,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,(R u62 Z2792 62),(R Z4158 u84 84)⟩,⟨⟨(R Z462 u14 14),(R (R Z6769 u28 28) u68 68),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1663 1),Z7709,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z3294 126),(R (R (R Z4908 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z807 u78 78),(R Z6904 u75 75),(R Z807 u78 78),(R Z807 u78 78)⟩,(R u7 Z1995 7),Z3564,(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),Z7138,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z2336 101),Z3862,(R Z5272 u115 115)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5845 u115 115) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1555,(R Z7444 u28 28),Z1555,Z1555⟩,(R u57 Z2944 57),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨Z557,(R Z6793 u68 68),Z557,Z557⟩,⟨Z1743,Z7777,Z1743,Z1743⟩,Z3352,(R (R Z4930 u14 14) u78 78)⟩,⟨⟨(R Z887 u50 50),(R Z6961 u28 28),(R Z887 u50 50),(R Z887 u50 50)⟩,(R u120 Z2070 120),Z3616,(R (R (R Z5050 u14 14) u78 78) u115 115)⟩,⟨⟨(R (R Z1205 u8 8) u56 56),(R Z7188 u75 75),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,Z2401,Z3885,(R Z5345 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5411 u90 90) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7224 u75 75),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2475 u44 44) u64 64),(R (R (R Z4050 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z6728 u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1602,(R Z7524 u28 28),Z1602,Z1602⟩,(R u121 Z3057 121),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),(R (R Z6840 u28 28) u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1843 u44 44) u52 52),Z3425,(R (R Z4959 u14 14) u78 78)⟩,⟨⟨Z973,(R Z7048 u75 75),Z973,Z973⟩,(R Z2160 u44 44),Z3708,(R Z5114 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1392 u75 75),(R Z7269 u75 75),(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2500,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R u1 Z392 1),(R (R Z6750 u68 68) u75 75),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1644,Z7605,Z1644,Z1644⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4813⟩,⟨⟨Z758,(R (R Z6868 u68 68) u119 119),Z758,Z758⟩,(R u101 Z1952 101),Z3491,(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R (R Z1098 u21 21) u30 30),Z7100,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,(R u108 (R u107 Z2275 107) 108),Z3811,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5612 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1481 85),Z7398,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2848 u53 53) u56 56),Z4195⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z6776 u68 68),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7736 u28 28),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z3317,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6912 u75 75),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2010 71),Z3570,(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R Z7151 u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2354 62),Z3868,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6351,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1563,(R Z7450 u28 28),Z1563,Z1563⟩,(R u57 Z2948 57),Z4342⟩,⟨⟨(R u108 Z591 108),(R Z6803 u68 68),(R u108 Z591 108),(R u108 Z591 108)⟩,Z1756,Z3359,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩,⟨⟨Z917,Z6984,Z917,Z917⟩,Z2083,Z3633,(R Z5072 u84 84)⟩,⟨⟨(R u120 Z1224 120),(R Z7193 u75 75),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2423 u43 43),(R Z3903 u84 84),(R (R Z5352 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1355,(R Z7243 u75 75),Z1355,Z1355⟩,(R u108 Z2481 108),(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z331 71),(R Z6733 u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1606,Z7547,Z1606,Z1606⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z6847 u28 28) u68 68) u119 119),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u117 (R u101 Z1905 101) 117),Z3441,(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z7063,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u108 Z2173 108),Z3735,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5508 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1443 u90 90) u124 124),Z7294,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,(R u116 (R u114 Z2602 114) 116),(R (R (R Z4114 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z421 65),(R (R Z6755 u68 68) u75 75),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1651,Z7613,Z1651,Z1651⟩,(R Z3233 u64 64),(R (R Z4844 u100 100) u115 115)⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z6886,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,Z1961,Z3512,(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R u85 Z1107 85),Z7120,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R Z2316 u37 37),Z3830,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5652 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1490 85),Z7412,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4246 u124 124)⟩,⟨⟨Z514,(R Z6782 u68 68),Z514,Z514⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7743 u28 28),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z3322,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z6931 u119 119),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2030,Z3579,(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R u71 Z1163 71),Z7164,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2365 62),Z3876,(R Z5326 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z6611,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1580,Z7465,Z1580,Z1580⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4391⟩,⟨⟨(R Z620 u14 14),(R Z6810 u68 68),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1768,Z3376,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩,⟨⟨Z926,(R Z6994 u28 28),Z926,Z926⟩,(R u57 Z2102 57),Z3647,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z7199 u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2430,Z3943,(R Z5366 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),(R (R Z7250 u28 28) u75 75),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 Z2487 108),(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R u71 Z363 71),(R Z6739 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7583,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z6853 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R Z1919 u69 69) 101),Z3469,(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R u117 (R u85 Z1064 85) 117),Z7075,(R u117 (R u85 Z1064 85) 117),(R u117 (R u85 Z1064 85) 117)⟩,(R u108 (R u107 Z2216 107) 108),Z3756,(R (R Z5152 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5531 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1447,(R Z7331 u119 119),Z1447,Z1447⟩,Z2633,(R Z4130 u84 84)⟩,⟨⟨Z440,(R (R Z6761 u68 68) u75 75),Z440,Z440⟩,⟨Z1656,(R Z7690 u28 28),Z1656,Z1656⟩,(R Z3260 u125 125),(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨Z801,Z6894,Z801,Z801⟩,(R Z1976 u118 118),Z3546,(R (R (R Z4995 u14 14) u78 78) u100 100)⟩,⟨⟨Z1116,(R Z7128 u28 28),Z1116,Z1116⟩,(R u101 Z2323 101),Z3858,Z5221⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5767,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u126 Z1541 126),Z7418,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2938 57),(R Z4271 u90 90)⟩,⟨⟨Z546,(R Z6786 u68 68),Z546,Z546⟩,⟨Z1723,(R (R Z7753 u28 28) u119 119),Z1723,Z1723⟩,Z3337,(R (R (R Z4925 u14 14) u78 78) u100 100)⟩,⟨⟨Z865,Z6941,Z865,Z865⟩,(R (R Z2053 u8 8) u56 56),Z3596,(R (R (R Z5037 u14 14) u78 78) u115 115)⟩,⟨⟨Z1182,(R Z7180 u75 75),Z1182,Z1182⟩,(R u126 Z2386 126),Z3880,(R (R Z5338 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z6716 u68 68),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1589,(R Z7491 u28 28),Z1589,Z1589⟩,Z3018,(R Z4582 u124 124)⟩,⟨⟨Z644,(R (R Z6817 u68 68) u119 119),Z644,Z644⟩,(R Z1790 u43 43),Z3385,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩,⟨⟨Z938,Z7011,Z938,Z938⟩,(R u121 (R u107 Z2121 107) 121),Z3658,(R Z5088 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z7208 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2440 107),(R Z3978 u84 84),(R Z5375 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5401 u90 90) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1280 121),(R Z7219 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2458,(R Z4042 u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z6723 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1598,Z7515,Z1598,Z1598⟩,(R u57 Z3031 57),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z651 u69 69),(R Z6834 u68 68),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1825,Z3413,(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R (R Z7043 u28 28) u75 75),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2136,Z3694,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1388 u75 75),(R Z7262 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u108 Z2497 108),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z386 u68 68),(R (R Z6747 u68 68) u119 119),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1638,(R Z7594 u28 28),Z1638,Z1638⟩,(R u126 Z3202 126),Z4800⟩,⟨⟨(R u71 Z746 71),(R (R Z6862 u68 68) u119 119),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1945 u37 37),Z3477,(R (R (R Z4979 u14 14) u78 78) u100 100)⟩,⟨⟨Z1089,Z7090,Z1089,Z1089⟩,(R u107 (R Z2241 u75 75) 107),Z3763,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1475 85),Z7372,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R (R Z2795 u50 50) u53 53) u56 56),(R Z4159 u84 84)⟩,⟨⟨Z464,(R Z6771 u68 68),Z464,Z464⟩,⟨(R u1 Z1674 1),Z7713,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 (R u120 Z3304 120) 126),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100)⟩,⟨⟨(R Z808 u78 78),(R (R Z6907 u28 28) u75 75),(R Z808 u78 78),(R Z808 u78 78)⟩,(R u7 Z1996 7),Z3566,(R (R (R Z5007 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z1137 7),Z7145,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2344 u125 125),Z3863,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5852 u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1557,(R Z7445 u28 28),Z1557,Z1557⟩,(R u57 Z2945 57),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z584,(R (R Z6796 u28 28) u68 68),Z584,Z584⟩,⟨(R u114 Z1744 114),Z7809,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z3353,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩,⟨⟨(R u114 Z897 114),Z6963,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u120 Z2072 120),Z3618,(R (R (R Z5056 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z1207 u8 8) u56 56),(R Z7189 u75 75),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,Z2404,Z3886,(R (R Z5347 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5417 u90 90) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z7238 u28 28) u75 75),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2477 u44 44) u64 64),(R (R Z4053 u14 14) u78 78)⟩,⟨⟨(R u71 Z328 71),(R (R Z6730 u68 68) u119 119),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1603,(R Z7526 u28 28),Z1603,Z1603⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R (R Z6841 u28 28) u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1844 u44 44) u52 52),Z3427,(R (R (R Z4961 u14 14) u78 78) u115 115)⟩,⟨⟨Z976,(R Z7050 u75 75),Z976,Z976⟩,(R Z2162 u44 44),Z3713,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5492 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1393 u75 75),(R (R Z7271 u75 75) u119 119),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2504,(R (R (R Z4102 u14 14) u78 78) u115 115)⟩,⟨⟨(R u1 Z395 1),(R (R Z6751 u68 68) u75 75),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1646,Z7607,Z1646,Z1646⟩,Z3211,(R Z4814 u100 100)⟩,⟨⟨Z764,(R (R Z6877 u68 68) u119 119),Z764,Z764⟩,(R u101 Z1954 101),Z3498,(R (R Z4984 u14 14) u78 78)⟩,⟨⟨(R (R Z1101 u21 21) u30 30),Z7102,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,(R u108 Z2281 108),Z3818,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1484 85),(R Z7401 u28 28),(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R (R Z2849 u53 53) u56 56),Z4199⟩,⟨⟨(R Z490 u90 90),(R (R Z6778 u68 68) u119 119),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1694 65),(R Z7738 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3318,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z833 u21 21),(R (R Z6916 u75 75) u119 119),(R Z833 u21 21),(R Z833 u21 21)⟩,(R u71 Z2012 71),Z3572,(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R u7 Z1149 7),Z7153,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2356 62),Z3873,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z6419,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1566,Z7454,Z1566,Z1566⟩,(R u121 Z2956 121),(R Z4350 u115 115)⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R Z6807 u68 68),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,(R u114 Z1757 114),Z3372,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨Z919,Z6985,Z919,Z919⟩,(R u57 Z2089 57),Z3641,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u120 Z1228 120),(R Z7194 u75 75),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2426 u43 43),Z3915,(R (R Z5356 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5429 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1358,(R Z7245 u75 75),Z1358,Z1358⟩,Z2482,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z332 71),(R Z6735 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1614,(R Z7578 u28 28),Z1614,Z1614⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R Z4746 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z720 7),(R Z6848 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u117 (R u101 Z1909 101) 117),Z3443,(R (R (R Z4967 u14 14) u78 78) u100 100)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z7071,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u108 Z2175 108),Z3737,(R Z5140 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5509 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z7300,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R Z4115 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z6756 u68 68) u75 75),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1652,Z7615,Z1652,Z1652⟩,(R Z3234 u64 64),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z6890,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,Z1963,Z3528,(R (R (R Z4991 u14 14) u78 78) u100 100)⟩,⟨⟨(R u85 Z1108 85),Z7121,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2318,Z3833,(R (R Z5203 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5653 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1496 u125 125),(R Z7413 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4255 u90 90)⟩,⟨⟨(R Z515 u43 43),(R (R Z6783 u28 28) u68 68),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1712,(R (R Z7747 u28 28) u119 119),Z1712,Z1712⟩,Z3323,(R (R Z4922 u14 14) u78 78)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z6933,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,Z2035,Z3589,(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R u85 (R u71 Z1167 71) 85),(R Z7166 u119 119),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,(R u126 Z2377 126),Z3877,(R (R Z5328 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z6713 u68 68),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1583,(R Z7467 u119 119),Z1583,Z1583⟩,(R u62 (R u57 Z2966 57) 62),Z4442⟩,⟨⟨(R Z621 u14 14),(R Z6811 u68 68),(R Z621 u14 14),(R Z621 u14 14)⟩,Z1771,Z3380,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩,⟨⟨Z928,(R Z6996 u28 28),Z928,Z928⟩,(R u121 (R u107 Z2112 107) 121),Z3649,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u57 Z1242 57),(R Z7202 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2433 107),Z3947,(R (R Z5368 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5441 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1365 u28 28),(R (R Z7252 u28 28) u75 75),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2488,(R (R (R Z4074 u14 14) u78 78) u100 100)⟩,⟨⟨(R u71 Z364 71),(R Z6740 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7588 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z3181 62),(R (R Z4756 u84 84) u100 100)⟩,⟨⟨(R u71 Z733 71),(R (R Z6855 u68 68) u119 119),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1924,Z3470,(R (R Z4972 u14 14) u78 78)⟩,⟨⟨(R u117 (R u85 Z1067 85) 117),Z7077,(R u117 (R u85 Z1067 85) 117),(R u117 (R u85 Z1067 85) 117)⟩,(R u108 (R u107 Z2217 107) 108),Z3757,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5571,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7343 u28 28),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R Z2634 u52 52),(R Z4146 u84 84)⟩,⟨⟨Z450,(R (R (R Z6763 u68 68) u75 75) u119 119),Z450,Z450⟩,⟨Z1657,(R (R Z7696 u28 28) u119 119),Z1657,Z1657⟩,(R (R Z3261 u119 119) u125 125),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨Z803,Z6896,Z803,Z803⟩,(R u7 Z1984 7),Z3547,(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124)⟩,⟨⟨Z1119,(R Z7129 u28 28),Z1119,Z1119⟩,(R u101 Z2326 101),Z3859,Z5237⟩⟩,⟨⟨⟨Z157,(R Z5788 u124 124),Z157,Z157⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z7434 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u57 Z2940 57),(R Z4275 u90 90)⟩,⟨⟨Z547,(R Z6788 u68 68),Z547,Z547⟩,⟨Z1734,(R (R Z7762 u28 28) u119 119),Z1734,Z1734⟩,Z3339,(R (R Z4926 u14 14) u78 78)⟩,⟨⟨Z866,Z6948,Z866,Z866⟩,(R (R Z2054 u8 8) u56 56),Z3613,(R (R (R Z5040 u14 14) u78 78) u124 124)⟩,⟨⟨Z1183,(R Z7181 u75 75),Z1183,Z1183⟩,(R u126 Z2388 126),Z3881,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6717 u68 68),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1590,Z7494,Z1590,Z1590⟩,(R u57 Z3019 57),(R Z4630 u115 115)⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z6829 u28 28) u68 68),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R Z1791 u43 43),Z3386,(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124)⟩,⟨⟨Z940,(R Z7038 u75 75),Z940,Z940⟩,(R u121 (R u107 Z2123 107) 121),Z3672,(R Z5089 u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z7210 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2444 107),Z4006,(R (R Z5377 u90 90) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5402 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1282 u90 90),(R Z7220 u75 75),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2463,Z4046⟩,⟨⟨(R u71 Z321 71),(R Z6724 u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1600,Z7517,Z1600,Z1600⟩,(R u57 Z3033 57),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z705,(R (R Z6838 u68 68) u119 119),Z705,Z705⟩,Z1831,Z3422,(R (R Z4956 u14 14) u78 78)⟩,⟨⟨(R Z969 u115 115),(R Z7045 u75 75),(R Z969 u115 115),(R Z969 u115 115)⟩,(R Z2157 u44 44),Z3696,(R Z5104 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5468 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1390 u75 75),(R Z7265 u75 75),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u108 Z2498 108),(R (R Z4089 u14 14) u78 78)⟩,⟨⟨Z387,(R (R Z6748 u68 68) u75 75),Z387,Z387⟩,⟨Z1640,(R (R Z7596 u28 28) u119 119),Z1640,Z1640⟩,(R u126 Z3203 126),(R Z4801 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z6864 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1950,Z3488,(R (R Z4980 u14 14) u78 78)⟩,⟨⟨Z1092,(R Z7097 u28 28),Z1092,Z1092⟩,(R u108 (R u107 Z2269 107) 108),Z3764,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5601,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1476,Z7374,Z1476,Z1476⟩,Z2842,(R Z4162 u84 84)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z6772 u68 68),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1675 1),(R Z7733 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4910 u14 14) u78 78) u84 84)⟩,⟨⟨Z809,(R Z6909 u75 75),Z809,Z809⟩,(R u7 Z1997 7),Z3568,(R (R (R Z5010 u14 14) u78 78) u124 124)⟩,⟨⟨(R u7 Z1139 7),Z7147,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2348,Z3864,Z5276⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5957 u68 68),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1560,(R Z7446 u28 28),Z1560,Z1560⟩,(R u57 Z2946 57),(R Z4311 u90 90)⟩,⟨⟨(R u108 Z585 108),(R Z6797 u68 68),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u114 Z1746 114),(R Z7811 u119 119),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z3355,(R (R (R Z4935 u14 14) u78 78) u124 124)⟩,⟨⟨(R u114 Z909 114),Z6964,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u120 Z2076 120),Z3619,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u120 Z1212 120),(R Z7191 u75 75),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2409,Z3895,(R (R Z5350 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5419 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7240 u75 75),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2479 u44 44) u64 64),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u71 Z329 71),(R (R Z6731 u68 68) u75 75),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1604,Z7532,Z1604,Z1604⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z4739 u14 14) u78 78) u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z6843 u28 28) u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u117 (R u101 Z1900 101) 117),Z3428,(R (R (R Z4964 u14 14) u78 78) u124 124)⟩,⟨⟨Z982,Z7057,Z982,Z982⟩,(R u108 Z2164 108),Z3715,(R Z5126 u84 84)⟩⟩,⟨⟨⟨Z35,Z5493,Z35,Z35⟩,⟨Z1426,(R Z7273 u75 75),Z1426,Z1426⟩,(R u57 Z2521 57),(R (R (R Z4103 u14 14) u78 78) u115 115)⟩,⟨⟨(R u1 Z398 1),(R (R Z6753 u68 68) u75 75),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1649,Z7609,Z1649,Z1649⟩,Z3231,Z4825⟩,⟨⟨Z768,(R (R Z6882 u68 68) u119 119),Z768,Z768⟩,(R u101 Z1955 101),Z3501,(R (R (R Z4986 u14 14) u78 78) u115 115)⟩,⟨⟨(R u85 Z1103 85),(R Z7106 u119 119),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3823,(R Z5197 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5636 u124 124),Z88,Z88⟩,⟨Z1485,Z7404,Z1485,Z1485⟩,(R Z2850 u56 56),Z4213⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6779 u68 68),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7740 u28 28) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z3319,(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124)⟩,⟨⟨(R u65 Z840 65),Z6919,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u71 Z2016 71) 101),Z3574,(R (R (R Z5016 u14 14) u78 78) u115 115)⟩,⟨⟨(R u85 (R u71 Z1158 71) 85),Z7155,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,(R u62 Z2360 62),Z3874,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z6551 u28 28),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1571,Z7461,Z1571,Z1571⟩,(R u121 Z2957 121),Z4378⟩,⟨⟨Z599,(R (R Z6808 u28 28) u68 68),Z599,Z599⟩,(R u114 Z1758 114),Z3373,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨Z922,(R Z6992 u28 28),Z922,Z922⟩,(R u57 Z2091 57),Z3642,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R Z1229 u84 84),(R Z7195 u75 75),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2427 u43 43),Z3931,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5431 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1361,(R (R Z7248 u28 28) u75 75),Z1361,Z1361⟩,(R u108 Z2485 108),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z6737 u68 68),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7580,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4749 u14 14) u78 78) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z6849 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u117 (R u101 Z1911 101) 117),Z3445,(R (R Z4968 u14 14) u78 78)⟩,⟨⟨(R u117 (R u85 Z1053 85) 117),(R Z7072 u28 28),(R u117 (R u85 Z1053 85) 117),(R u117 (R u85 Z1053 85) 117)⟩,(R u108 Z2177 108),Z3750,(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5514,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z7322 u28 28),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,Z2629,(R (R Z4117 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R Z6757 u68 68) u75 75),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1653,(R Z7688 u28 28),Z1653,Z1653⟩,(R (R Z3258 u119 119) u125 125),(R Z4848 u100 100)⟩,⟨⟨(R Z783 u8 8),(R Z6891 u28 28),(R Z783 u8 8),(R Z783 u8 8)⟩,Z1965,Z3531,(R (R (R Z4992 u14 14) u78 78) u100 100)⟩,⟨⟨(R u85 Z1110 85),Z7123,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R Z2319 u37 37),Z3837,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5701 u100 100) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1530 126),Z7415,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4259 u90 90)⟩,⟨⟨(R Z518 u43 43),(R Z6784 u68 68),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1713,(R Z7749 u28 28),Z1713,Z1713⟩,Z3326,(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z6936 u28 28),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,Z2041,Z3591,(R (R (R Z5034 u14 14) u78 78) u124 124)⟩,⟨⟨(R u85 (R u71 Z1169 71) 85),(R Z7173 u75 75),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,(R u126 Z2380 126),Z3878,(R Z5329 u90 90)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6714 u68 68) u75 75),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1586,Z7469,Z1586,Z1586⟩,(R u62 (R u57 Z2971 57) 62),Z4562⟩,⟨⟨(R Z623 u14 14),(R Z6813 u68 68),(R Z623 u14 14),(R Z623 u14 14)⟩,(R Z1787 u43 43),Z3382,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩,⟨⟨Z930,Z7002,Z930,Z930⟩,(R u121 Z2115 121),Z3651,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R u57 Z1244 57),(R Z7204 u75 75),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u107 Z2434 107),(R Z3955 u115 115),(R (R Z5371 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5452 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1368,(R (R Z7254 u28 28) u75 75),Z1368,Z1368⟩,(R u108 Z2491 108),(R (R Z4078 u14 14) u78 78)⟩,⟨⟨(R u71 Z368 71),(R Z6741 u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1633,(R Z7589 u28 28),Z1633,Z1633⟩,(R u62 Z3188 62),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z6856 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1935,Z3471,(R (R (R Z4974 u14 14) u78 78) u115 115)⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),(R Z7085 u28 28),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,(R u108 (R u107 Z2220 107) 108),Z3759,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5586 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1470 u30 30),(R Z7352 u119 119),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2635 u52 52),(R Z4149 u84 84)⟩,⟨⟨Z456,(R Z6764 u68 68),Z456,Z456⟩,⟨Z1658,Z7705,Z1658,Z1658⟩,(R u126 (R u120 Z3292 120) 126),(R (R (R Z4906 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z805 u78 78),(R Z6902 u75 75),(R Z805 u78 78),(R Z805 u78 78)⟩,(R u7 Z1986 7),Z3550,(R (R (R Z5001 u14 14) u78 78) u100 100)⟩,⟨⟨(R Z1128 u118 118),(R Z7130 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u101 Z2330 101),Z3860,(R Z5251 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z5818 u115 115),Z161,Z161⟩,⟨Z1553,Z7436,Z1553,Z1553⟩,(R u57 Z2941 57),(R Z4283 u90 90)⟩,⟨⟨Z548,(R Z6790 u68 68),Z548,Z548⟩,⟨(R Z1735 u50 50),Z7769,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z3341,(R (R Z4927 u14 14) u78 78)⟩,⟨⟨Z875,Z6952,Z875,Z875⟩,(R (R Z2055 u8 8) u56 56),Z3614,(R (R Z5041 u14 14) u78 78)⟩,⟨⟨Z1193,(R Z7183 u75 75),Z1193,Z1193⟩,(R u126 Z2391 126),Z3882,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6718 u68 68),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1591,Z7496,Z1591,Z1591⟩,(R u57 Z3020 57),(R Z4654 u115 115)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z6830 u68 68),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R (R Z1814 u100 100) u115 115),Z3388,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨Z942,(R Z7039 u75 75),Z942,Z942⟩,(R u121 (R u107 Z2125 107) 121),Z3689,(R Z5092 u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z7212 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2446 107),Z4010,(R (R Z5380 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1296,(R Z7222 u75 75),Z1296,Z1296⟩,Z2469,(R (R (R Z4049 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z322 71),(R Z6726 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1601,(R Z7522 u28 28),Z1601,Z1601⟩,(R u121 (R u107 Z3056 107) 121),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z6839 u28 28) u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1839 u44 44) u52 52),Z3424,(R (R Z4958 u14 14) u78 78)⟩,⟨⟨Z971,(R Z7046 u75 75),Z971,Z971⟩,(R Z2159 u44 44),Z3707,(R Z5108 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5471 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1391 u75 75),(R Z7267 u75 75),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u108 Z2499 108),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R u1 Z389 1),(R (R Z6749 u68 68) u75 75),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1643,Z7598,Z1643,Z1643⟩,(R u126 Z3209 126),Z4812⟩,⟨⟨(R Z754 u75 75),(R Z6866 u68 68),(R Z754 u75 75),(R Z754 u75 75)⟩,(R u101 Z1951 101),Z3489,(R (R Z4981 u14 14) u78 78)⟩,⟨⟨(R (R Z1097 u21 21) u30 30),Z7099,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,(R u108 (R u107 Z2272 107) 108),Z3789,(R (R Z5192 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1478 85),Z7380,(R u85 Z1478 85),(R u85 Z1478 85)⟩,Z2843,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R Z488 u78 78),(R Z6774 u68 68),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1689 65),(R Z7734 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3306 126),(R (R (R Z4911 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z810 u78 78),(R Z6910 u75 75),(R Z810 u78 78),(R Z810 u78 78)⟩,(R u101 (R u71 Z2007 71) 101),Z3569,(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),Z7149,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2351 62),Z3866,(R Z5293 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5959 u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1562,(R Z7448 u28 28),Z1562,Z1562⟩,(R u57 Z2947 57),Z4327⟩,⟨⟨(R u108 Z588 108),(R Z6801 u68 68),(R u108 Z588 108),(R u108 Z588 108)⟩,(R u114 Z1755 114),Z3357,(R (R Z4936 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6966,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2078 u100 100),Z3620,(R Z5063 u84 84)⟩,⟨⟨(R u120 Z1223 120),(R (R Z7192 u28 28) u75 75),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2411,(R (R Z3899 u14 14) u78 78),(R Z5351 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,(R Z7241 u75 75),Z1341,Z1341⟩,(R (R Z2480 u44 44) u64 64),(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z330 71),(R Z6732 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1605,Z7539,Z1605,Z1605⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),(R (R Z6845 u28 28) u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u117 (R u101 Z1903 101) 117),Z3430,(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z7061,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u108 Z2166 108),Z3733,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5502 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7275 u75 75),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u57 Z2522 57),(R (R (R Z4113 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1650,(R Z7611 u119 119),Z1650,Z1650⟩,(R Z3232 u64 64),Z4837⟩,⟨⟨Z777,(R Z6884 u75 75),Z777,Z777⟩,(R u101 Z1957 101),Z3505,(R (R (R Z4989 u14 14) u78 78) u124 124)⟩,⟨⟨(R u85 Z1104 85),(R Z7118 u28 28),(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z2295,Z3824,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5637,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1487 85),Z7406,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2851 u53 53),Z4223⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z6780 u68 68),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R Z7741 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3321,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z6925,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,(R u101 (R u71 Z2018 71) 101),Z3575,(R (R (R Z5019 u14 14) u78 78) u124 124)⟩,⟨⟨(R u71 Z1161 71),(R Z7157 u119 119),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2362 62),Z3875,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z6609,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1572,Z7463,Z1572,Z1572⟩,(R u121 Z2963 121),Z4379⟩,⟨⟨Z615,(R Z6809 u68 68),Z615,Z615⟩,(R Z1760 u100 100),Z3375,(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100)⟩,⟨⟨Z924,(R Z6993 u28 28),Z924,Z924⟩,(R u57 Z2093 57),Z3645,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z1235,(R Z7197 u75 75),Z1235,Z1235⟩,(R u107 Z2428 107),Z3935,(R (R Z5362 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1363 u28 28),(R (R Z7249 u28 28) u75 75),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u108 Z2486 108),(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u71 Z362 71),(R (R Z6738 u28 28) u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7581,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z6851 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u117 (R u101 Z1914 101) 117),Z3446,(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R u117 (R u85 Z1058 85) 117),Z7074,(R u117 (R u85 Z1058 85) 117),(R u117 (R u85 Z1058 85) 117)⟩,(R Z2187 u122 122),Z3754,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5519 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z7325,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,Z2632,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z6759 u68 68) u75 75),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1654,(R Z7689 u28 28),Z1654,Z1654⟩,(R (R Z3259 u119 119) u125 125),Z4867⟩,⟨⟨Z794,Z6893,Z794,Z794⟩,Z1968,Z3545,(R (R (R Z4994 u14 14) u78 78) u100 100)⟩,⟨⟨Z1114,(R Z7127 u119 119),Z1114,Z1114⟩,(R Z2320 u37 37),Z3854,Z5212⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5707 u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u126 Z1535 126),Z7416,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R Z519 u43 43),(R Z6785 u68 68),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1714,(R Z7751 u28 28),Z1714,Z1714⟩,Z3333,(R (R Z4924 u14 14) u78 78)⟩,⟨⟨Z864,Z6939,Z864,Z864⟩,(R Z2052 u8 8),Z3593,(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R u71 Z1172 71),(R Z7175 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2382 126),Z3879,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z6715 u68 68),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1588,Z7471,Z1588,Z1588⟩,(R u62 (R u57 Z2972 57) 62),(R Z4570 u115 115)⟩,⟨⟨Z641,(R Z6815 u68 68),Z641,Z641⟩,Z1788,Z3384,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩,⟨⟨Z935,Z7009,Z935,Z935⟩,(R u121 Z2117 121),Z3656,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u57 Z1245 57),(R Z7207 u75 75),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u107 Z2439 107),(R (R Z3974 u14 14) u78 78),(R Z5372 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5453 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,(R Z7257 u75 75),Z1369,Z1369⟩,(R u108 Z2493 108),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨(R u71 Z369 71),(R Z6743 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1635,(R Z7590 u28 28),Z1635,Z1635⟩,(R u62 Z3191 62),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z6858 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1936,Z3472,(R (R (R Z4977 u14 14) u78 78) u124 124)⟩,⟨⟨Z1076,Z7087,Z1076,Z1076⟩,(R u108 (R u107 Z2221 107) 108),Z3760,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5588 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z7355 u28 28),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,(R Z2637 u52 52),(R Z4150 u84 84)⟩,⟨⟨Z460,(R Z6766 u68 68),Z460,Z460⟩,⟨Z1659,Z7707,Z1659,Z1659⟩,(R u126 Z3293 126),(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z806 u78 78),(R Z6903 u75 75),(R Z806 u78 78),(R Z806 u78 78)⟩,(R u7 Z1987 7),Z3563,(R (R Z5002 u14 14) u78 78)⟩,⟨⟨Z1129,(R Z7132 u28 28),Z1129,Z1129⟩,(R u101 Z2332 101),Z3861,Z5258⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5831 u115 115),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1554,Z7437,Z1554,Z1554⟩,(R u57 Z2943 57),(R Z4286 u90 90)⟩,⟨⟨Z551,(R (R Z6792 u68 68) u119 119),Z551,Z551⟩,⟨(R Z1738 u50 50),Z7771,(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z3351,(R (R Z4929 u14 14) u78 78)⟩,⟨⟨Z881,Z6954,Z881,Z881⟩,(R u120 Z2064 120),Z3615,(R (R (R (R Z5049 u14 14) u78 78) u115 115) u124 124)⟩,⟨⟨(R Z1203 u8 8),(R Z7185 u75 75),(R Z1203 u8 8),(R Z1203 u8 8)⟩,(R Z2396 u78 78),Z3883,(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z6720 u68 68),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1592,(R Z7512 u28 28),Z1592,Z1592⟩,(R u57 Z3022 57),(R Z4666 u124 124)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z6831 u68 68),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1819,Z3390,(R (R Z4952 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z7040 u75 75),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u121 Z2126 121),Z3690,(R (R Z5097 u84 84) u115 115)⟩,⟨⟨(R u121 Z1277 121),(R Z7216 u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2451,Z4022,(R Z5381 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19738 ok19738)
