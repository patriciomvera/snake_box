import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31513 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94565113888779) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 981879283881033772) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 134700912672800) (lf 120410416455883) (lf 120410416455883)) (node (lf 958517) (lf 107764488405060) (lf 958517) (lf 958517))) (node (node (lf 7379382255801213173892) (lf 123154362876000) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 139646433312820) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 720650714149552136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293453)) (node (node (lf 792721505079361672) (lf 9371846792941266337816) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12349390998) (lf 9372062992111659581512) (lf 12349390998) (lf 12349390998)) (node (lf 69825498701915) (lf 6125057699778824273932) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 1269787) (lf 954875276826345512) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 9371981942711529554020) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 6493992592248802672672) (lf 131407143297191) (lf 131407143297191)) (lf 3457387))) (node (node (node (lf 1204359) (lf 9329000500) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 954868679756480564) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 134702523826218) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007707) (lf 909834883848290372) (lf 1007707) (lf 1007707))) (node (node (lf 81000834017446539126980612) (lf 136347495776267) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634421388) (lf 954868681233039424) (lf 96768634421388) (lf 96768634421388)) (node (lf 14161600663) (lf 7305676339897124077576) (lf 14161600663) (lf 14161600663)) (lf 3293463)) (node (node (lf 10182836929063844724740) (lf 1008889886529028120) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11732696719620923834398) (lf 9371972922318135263308) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114587295) (lf 909804095912099852) (lf 17114587295) (lf 17114587295)) (lf 3195211)) (node (node (lf 14832377997) (lf 1144034160575987752) (lf 14832377997) (lf 14832377997)) (node (lf 125907571875973) (lf 134702523547656) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 828753601907441700) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 109958276907019) (lf 4630618117) (lf 4630618117)) (node (lf 10846892702916925472774) (lf 981896874993221684) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (lf 140203706269886)) (node (node (lf 1187979) (lf 1143997876691861528) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1144019866924957760) (lf 11745452199) (lf 11745452199)) (node (lf 15101141145) (lf 882780300735184904) (lf 15101141145) (lf 15101141145)) (lf 3162407)) (node (node (lf 10671562903) (lf 1008900880973791272) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 1026937270387376212) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 6494001592850987663380) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 6375858207) (lf 1008900880973856812) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 1103486371706159116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17114718439) (lf 828755801064947750) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 119853881704500) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 1140957193) (lf 83569997676568) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 8486484168583169130568) (lf 12953460911) (lf 12953460911)) (node (lf 999920078253867210) (lf 6124985642184786214924) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522861)) (node (node (lf 88520954929289) (lf 954868679756480552) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194036617376) (lf 9371972930014716657754) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134155788370116) (lf 8191102048734865047574) (lf 134155788370116) (lf 134155788370116)) (lf 3490145)) (node (node (lf 53330676293649) (lf 9371846803936382615596) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120437257) (lf 1103473178237517846) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 909818391173873702) (lf 974931) (lf 974931)) (lf 1008889888475185176)))) (node (node (node (node (lf 155659) (lf 109955995041803) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 8486511174787770613804) (lf 6644097059) (lf 6644097059)) (node (lf 981896882577490058) (lf 1103486373316771876) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 111063023091786) (lf 8523817079) (lf 8523817079))) (node (node (lf 1138699) (lf 1144037459715145824) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 8043681241621995257920) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832804037) (lf 738665111048454152) (lf 14832804037) (lf 14832804037)) (lf 3244303)) (node (node (lf 1812127763) (lf 9150503878454858579992) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 954875278302806092) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 747674509326467084) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 1302683) (lf 1144026463994478632) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 1117019159479009382) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387475110) (lf 747685504442744864) (lf 130857387475110) (lf 130857387475110)) (lf 3285391))) (node (node (node (lf 1335435) (lf 981890277923356683) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 1116998268757737524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120960038027404) (lf 134703731900490) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007261) (lf 909835983359918150) (lf 2007261) (lf 2007261))) (node (node (lf 13758505101) (lf 774702701744554008) (lf 13758505101) (lf 13758505101)) (node (lf 4228259887) (lf 981890278997311552) (lf 4228259887) (lf 4228259887)) (node (lf 1745097) (lf 882806691161735176) (lf 1745097) (lf 1745097)) (lf 3522841)) (node (node (lf 10268876933) (lf 9150611964845915668504) (lf 10268876933) (lf 10268876933)) (node (lf 12953575583) (lf 9372062994310682837068) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818512) (lf 828744804740546580) (lf 193520556818512) (lf 193520556818512)) (lf 3457357)) (node (node (lf 120956615032972) (lf 125351439925288) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377182341) (lf 134699301863432) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 8781397866791225835556) (lf 61030076604459) (lf 61030076604459)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 981896874993221643) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1117004865827602484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 7305541231908302716936) (lf 16040714443) (lf 16040714443)) (lf 17249067201)) (node (node (lf 1695889) (lf 8043555118842196099096) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8412634141893413404744) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 891787499989942280) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 1302679) (lf 105557411659816) (lf 1302679) (lf 1302679)) (node (lf 1441187619047604256) (lf 9150621005030519259220) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 747678908983590932) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 14966595743) (lf 1144008871808237612) (lf 14966595743) (lf 14966595743)) (node (lf 15503794375) (lf 134699570298892) (lf 15503794375) (lf 15503794375)) (node (lf 17114718383) (lf 882806693175001126) (lf 17114718383) (lf 17114718383)) (lf 83571943735320))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929608) (lf 1035951066443415604) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1745107) (lf 675614717875765256) (lf 1745107) (lf 1745107)) (lf 3449251)) (node (node (lf 2214731785) (lf 7822284261949826400280) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 8412724213885960978504) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999919527894007962) (lf 7010429357724455305228) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873)) (node (node (lf 12416393367) (lf 1035933474257109032) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1144034160576118874) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8191246163922941165590) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 10805829785) (lf 8486421102795223040044) (lf 10805829785) (lf 10805829785)) (node (lf 12101532530700077006856) (lf 134700241584150) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1007667) (lf 1071947978162110502) (lf 1007667) (lf 1007667)) (lf 1035911484024225803)))) (node (node (node (node (lf 548883) (lf 123154631229492) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1026915280154820652) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 134701180911652) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693419988264583272) (lf 130854232637544) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 8043699256020504772672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1827027) (lf 6494001586253917896712) (lf 1827027) (lf 1827027)) (lf 3178773)) (node (node (lf 10403094675) (lf 8412670144302153367576) (lf 10403094675) (lf 10403094675)) (node (lf 1556634) (lf 8412697194487219961932) (lf 1556634) (lf 1556634)) (node (lf 123710025195727) (lf 7453277316283856453644) (lf 123710025195727) (lf 123710025195727)) (lf 3211591)) (node (node (lf 10805797013) (lf 1035944469373550632) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115943860034904068) (lf 1103458883646619656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498665) (lf 101165807829024) (lf 57731273498665) (lf 57731273498665)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 954873081225707592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 981894675969933364) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 134706147819630) (lf 5436465227) (lf 5436465227)) (node (lf 14093884496544902529118) (lf 999907975907491910) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 112711552835717) (lf 918817891967893528) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1008911876761583680) (lf 7449468971) (lf 7449468971)) (node (lf 2040033) (lf 101164197412872) (lf 2040033) (lf 2040033)) (lf 3277083)) (node (node (lf 1237015) (lf 1116976278525526040) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 9150566961834990714964) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321437) (lf 6125039689778361270292) (lf 15101321437) (lf 15101321437)) (lf 3244369)) (node (node (lf 2214846487) (lf 1144040757645852712) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 666609718516678668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355992207350703931434) (lf 891813892295540772) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1026937269984591924) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 6124985639985762959368) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105569)) (node (node (lf 1302663) (lf 864774695634239512) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 8043735289215570313288) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765696389844703002698) (lf 999873890375827464) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162411)) (node (node (lf 18143619768329) (lf 119852807651368) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744825) (lf 9372062998708729348180) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 891794095449096212) (lf 1876069) (lf 1876069)) (lf 3162463)) (node (node (lf 12819095703) (lf 8412580083304722071596) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1103469879568367636) (lf 1646665) (lf 1646665)) (node (lf 17181819056) (lf 999900283486847014) (lf 17181819056) (lf 17181819056)) (lf 900803497418096664))) (node (node (node (lf 79790579942186610048679940) (lf 1117012563415990362) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994466657705893576714) (lf 1035953265466703924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1794259) (lf 693629116385280008) (lf 1794259) (lf 1794259)) (lf 3211529)) (node (node (lf 5436088337) (lf 7527172385566955733016) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 8486529204579442917448) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305045) (lf 666609716033650700) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 101715094446217) (lf 954873077803057192) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 9150612004428334268512) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 828753601236353050) (lf 65428391780423) (lf 65428391780423)) (lf 3424615)) (node (node (lf 12953329817) (lf 8043735273822407524396) (lf 12953329817) (lf 12953329817)) (node (lf 13490495625) (lf 1103492969715548186) (lf 13490495625) (lf 13490495625)) (node (lf 111830139851395718072385586) (lf 891809488611885104) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116976279800709144)))) (node (node (node (node (lf 1138821) (lf 126450682724363) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1116987273641803820) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 101166210785318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17249018041) (lf 104460584615998) (lf 17249018041) (lf 17249018041))) (node (node (lf 1663115) (lf 1117019160485757030) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 8043735284817523802176) (lf 97318390243469) (lf 97318390243469)) (node (lf 1826967) (lf 8191102041038283653128) (lf 1826967) (lf 1826967)) (lf 3162391)) (node (node (lf 945840594210685075) (lf 981868288764755992) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 101164465651724) (lf 14967070927) (lf 14967070927)) (lf 3342663)) (node (node (lf 14832328853) (lf 1026940568519524392) (lf 14832328853) (lf 14832328853)) (node (lf 125908377182403) (lf 1103469878763061256) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 891800692518862880) (lf 66527500738633) (lf 66527500738633)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 1008916276754251848) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 109958276907060) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 134703328591940) (lf 5302214727) (lf 5302214727)) (lf 140203773386943)) (node (node (lf 385035) (lf 1026904284635398168) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 9150611986836148224064) (lf 11879702699) (lf 11879702699)) (node (lf 2039961) (lf 7305793433487435923464) (lf 2039961) (lf 2039961)) (lf 3244321)) (node (node (lf 1252017190627065862) (lf 864785690750451752) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 2089151) (lf 1008922871877861460) (lf 2089151) (lf 2089151)) (node (lf 17248821409) (lf 720657311219318804) (lf 17248821409) (lf 17248821409)) (lf 3375445)) (node (node (lf 4228112411) (lf 864785690750517292) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 1103469879031496716) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438324271) (lf 8191264186018032074788) (lf 69826438324271) (lf 69826438324271)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 1035944471588290644) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 1144030862041055284) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553310987325458780586000) (lf 7305577260705321746440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3187075)) (node (node (lf 1695903) (lf 981868287690702872) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 954873079279550536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825607806998102042) (lf 5534689831825006821388) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375405)) (node (node (lf 1261025489527685128) (lf 7113965608) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115288670369) (lf 9371954915616207143002) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678058756990325784612) (lf 828750302432985110) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342687)) (node (node (lf 53328528793625) (lf 8043681230626878980140) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729796874311) (lf 134702523645972) (lf 57729796874311) (lf 57729796874311)) (node (lf 958563) (lf 882796791798988838) (lf 958563) (lf 958563)) (lf 918817891967762443))) (node (node (node (lf 79791760605869320014209030) (lf 1144034161448697946) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11611234467) (lf 126450951569460) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 828750301493461000) (lf 14698569875) (lf 14698569875)) (lf 3326217)) (node (node (lf 11879456909) (lf 8412616101106624823320) (lf 11879456909) (lf 11879456909)) (node (lf 12416508055) (lf 9150620998433449492552) (lf 12416508055) (lf 12416508055)) (node (lf 1810645) (lf 7453160222693544607756) (lf 1810645) (lf 1810645)) (lf 3277119)) (node (node (lf 10805780617) (lf 1035937872303685672) (lf 10805780617) (lf 10805780617)) (node (lf 14161600707) (lf 1117015860944126048) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 882790194729222170) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342697)) (node (node (lf 15101075617) (lf 9150539918246993887276) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 134702523744288) (lf 58829979639883) (lf 58829979639883)) (node (lf 16376414418) (lf 891820490707484740) (lf 16376414418) (lf 16376414418)) (lf 136348502523944))))) (node (node (node (node (node (lf 155653) (lf 1116987273641295883) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 9150566939844758159404) (lf 3422855203) (lf 3422855203)) (node (lf 8043708269824413548682) (lf 1103473179177041956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 108863999836230) (lf 2040053) (lf 2040053))) (node (node (lf 900799099506311300) (lf 123152416636939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1144050653250650164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531287650685190164) (lf 6125057697579801018376) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3326221)) (node (node (lf 1204243) (lf 7822338305145354944536) (lf 1204243) (lf 1204243)) (node (lf 12752044182) (lf 8265096220299510841420) (lf 12752044182) (lf 12752044182)) (node (lf 53332690034719) (lf 738667310071709708) (lf 53332690034719) (lf 53332690034719)) (lf 3440961)) (node (node (lf 1270031589404983306) (lf 981896874993221672) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 46734412161093) (lf 1117018059967381604) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704518) (lf 738678306798600224) (lf 130857387704518) (lf 130857387704518)) (lf 3506539))) (node (node (node (lf 1335431) (lf 136347495333899) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 981890277923356724) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793800333) (lf 134701583761450) (lf 121509793800333) (lf 121509793800333)) (node (lf 25502367860) (lf 999906875724660804) (lf 25502367860) (lf 25502367860))) (node (node (lf 9887797121270329483274) (lf 136348770959466) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1433647) (lf 9150539929242110165056) (lf 1433647) (lf 1433647)) (node (lf 14966907031) (lf 828759097586614280) (lf 14966907031) (lf 14966907031)) (lf 3326231)) (node (node (lf 10182981044251920580612) (lf 9150593950447406153752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1432213954964602910) (lf 9150621000632472748108) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 9371954918371161129118) (lf 8191264172823892541452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244363)) (node (node (lf 87971266199692) (lf 1026943867054456872) (lf 87971266199692) (lf 87971266199692)) (node (lf 125908377247941) (lf 1103486371437723656) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 747687703466000420) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 1117002667811340360) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1008918473160097844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (lf 17249067257)) (node (node (lf 1187975) (lf 774702702281457688) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 9372062987713613070400) (lf 12819226795) (lf 12819226795)) (node (lf 16711950489) (lf 7453376393276635529224) (lf 16711950489) (lf 16711950489)) (lf 3227943)) (node (node (lf 1253527) (lf 94565113888808) (lf 1253527) (lf 1253527)) (node (lf 35738356162593) (lf 9150611997831264501844) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 828753600833699860) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 10805829787) (lf 1035922479140732972) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 1103489670241091596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 828759099599880230) (lf 16040911055) (lf 16040911055)) (lf 83571943604235))) (node (node (node (lf 581639) (lf 1144030862041055239) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 1117012562409111604) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 7305586267904576503816) (lf 6107603027) (lf 6107603027)) (lf 3293443)) (node (node (lf 2214731789) (lf 1116976278525083672) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 981894677043822664) (lf 12953460909) (lf 12953460909)) (node (lf 999920078253867162) (lf 6272559594774731063308) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 10805780631) (lf 981890277923356712) (lf 10805780631) (lf 10805780631)) (node (lf 1153027620231053472) (lf 9150621008329054142554) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 134155788370084) (lf 891813891356016662) (lf 134155788370084) (lf 134155788370084)) (lf 3514795)) (node (node (lf 10625612834976808763408) (lf 8043699245025388494892) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729259970569) (lf 1103475377260806166) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 8781559997477323096102) (lf 974899) (lf 974899)) (lf 1008889885857349643)))) (node (node (node (node (lf 286731) (lf 112155286732811) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1008900881645305900) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 1103489671851704356) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 111063023288394) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 1035953265466703883) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 900825485704495168) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14832803989) (lf 8191093033839028895752) (lf 14832803989) (lf 14832803989)) (lf 3260687)) (node (node (lf 3422740499) (lf 9371864807339775852568) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261784) (lf 9150539935839179931724) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913153249393756454942) (lf 747674510937079820) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178821)) (node (node (lf 1269907) (lf 981901273039798312) (lf 1269907) (lf 1269907)) (node (lf 55531042021381) (lf 1144040757645885542) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 747685506053357600) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935))) (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1144019866924613684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 990904631520952460) (lf 16443179088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17181868252) (lf 8781560015069509140550) (lf 17181868252) (lf 17181868252))) (node (node (lf 112711552868493) (lf 83566373699608) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 9150566950839874437184) (lf 7449485359) (lf 7449485359)) (node (lf 2040021) (lf 891813890416492552) (lf 2040021) (lf 2040021)) (lf 3162395)) (node (node (lf 14295441557) (lf 9371972893730832941080) (lf 14295441557) (lf 14295441557)) (node (lf 17114341567) (lf 8265123246295321624660) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818464) (lf 7305586274501646270484) (lf 193520556818464) (lf 193520556818464)) (lf 3490125)) (node (node (lf 120957017686156) (lf 1117018059967332392) (lf 120957017686156) (lf 120957017686156)) (node (lf 8412670172896167502018) (lf 1103503963624030216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13355992209000575549514) (lf 828759099465662500) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1026932874287022156) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1144026463994478644) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 630578719991365640) (lf 14966972615) (lf 14966972615)) (lf 2105593)) (node (node (lf 1302667) (lf 8264916047727113371672) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 918844282260521032) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 8781541966586139164680) (lf 52232909905995) (lf 52232909905995)) (lf 3408169)) (node (node (lf 1253401) (lf 109955995041832) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 9371981933915436531796) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 792714905257377812) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 10671579287) (lf 7379562415175108132908) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 1103503963892465676) (lf 15503777987) (lf 15503777987)) (node (lf 1144045712428351662) (lf 891813892429758502) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 83572212170776))) (node (node (node (lf 1630343) (lf 1026940568519524363) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331913224) (lf 123152416636980) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698586323) (lf 7231817306008113594376) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 3288473609) (lf 8043645190834743672856) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 1008916274808094792) (lf 3557187603) (lf 3557187603)) (node (lf 14832853205) (lf 7231790286609372577804) (lf 14832853205) (lf 14832853205)) (lf 3326257)) (node (node (lf 88520954912905) (lf 1116998268757737512) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 9372063002007264231514) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 891795196571336726) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 12953329823) (lf 918828889097732140) (lf 12953329823) (lf 12953329823)) (node (lf 13490512069) (lf 1103472078994309146) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 101166479114282) (lf 811091) (lf 811091)) (lf 83569997447179)))) (node (node (node (node (lf 548899) (lf 125353386082356) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1103503965503078436) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583272) (lf 7305793463174249873470) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155211) (lf 1117018061242564708) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8265060184905422045248) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728711) (lf 828753600028393480) (lf 1728711) (lf 1728711)) (lf 3195157)) (node (node (lf 14161191059) (lf 9150539907251877609496) (lf 14161191059) (lf 14161191059)) (node (lf 12752076954) (lf 981896876067078220) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862875) (lf 882806691430170636) (lf 140202833862875) (lf 140202833862875)) (lf 3227975)) (node (node (lf 10805797005) (lf 116555346772008) (lf 10805797005) (lf 10805797005)) (node (lf 125907571876035) (lf 1103463281693196296) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 101165808025632) (lf 66527500755017) (lf 66527500755017)) (lf 3252619))) (node (node (node (lf 1089541) (lf 954873077803057163) (lf 1089541) (lf 1089541)) (node (lf 125355869642914) (lf 1008916274136809524) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 134702925938750) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902529086) (lf 111057654382666) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13758734477) (lf 954846689523728408) (lf 13758734477) (lf 13758734477)) (node (lf 4228243495) (lf 9150593972437638709312) (lf 4228243495) (lf 4228243495)) (node (lf 1843353) (lf 7305766411889671651336) (lf 1843353) (lf 1843353)) (lf 3326235)) (node (node (lf 10256524826167014998022) (lf 1143997876692402200) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117023) (lf 9371927890719907987540) (lf 140200686117023) (lf 140200686117023)) (node (lf 17248821471) (lf 828750302298767380) (lf 17248821471) (lf 17248821471)) (lf 3260753)) (node (node (lf 4228128799) (lf 136347495776296) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 1103463281961631756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 101166076461092) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1008922874092453972) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1035944469373550644) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412361) (lf 6493920521460625080328) (lf 53331750412361) (lf 53331750412361)) (lf 2105537)) (node (node (lf 1433735) (lf 900803493190074392) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 8265096218100487585864) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765696389844703002650) (lf 74773770665992) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195179)) (node (node (lf 18143619751945) (lf 123151745187880) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691323553) (lf 8412724223781565628506) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 891794097059708948) (lf 57731139018789) (lf 57731139018789)) (lf 3244383)) (node (node (lf 14966579351) (lf 9371810775139363586092) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 1103472078591655956) (lf 44535120453701) (lf 44535120453701)) (node (lf 1949872) (lf 101166210678822) (lf 1949872) (lf 1949872)) (lf 900803493189845003))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111563) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 125351439925300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 6051252706886319079432) (lf 1728707) (lf 1728707)) (lf 3227913)) (node (node (lf 5436219409) (lf 7822320290746845429784) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 1026930673317609544) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 10268876937) (lf 981894675969933352) (lf 10268876937) (lf 10268876937)) (node (lf 14161584323) (lf 9371972933313251541088) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7453250302382673575962) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 15100813465) (lf 8265096202707324796972) (lf 15100813465) (lf 15100813465)) (node (lf 110514207752328) (lf 1103472079396962336) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007267) (lf 891809490222497840) (lf 2007267) (lf 2007267)) (lf 1143997877296545816)))) (node (node (node (node (lf 1204357) (lf 7113965575) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 1144008871808679980) (lf 55528088969251) (lf 55528088969251)) (node (lf 1495239061920104460) (lf 134702523793446) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140754200461496) (lf 891820483728162884) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1155085) (lf 1117019159478976523) (lf 1155085) (lf 1155085)) (node (lf 96768634470564) (lf 8265096213702441074752) (lf 96768634470564) (lf 96768634470564)) (node (lf 1630359) (lf 747672311913824264) (lf 1630359) (lf 1630359)) (lf 3211543)) (node (node (lf 1220629) (lf 9150566928849641881624) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 9150593979034708475980) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587355) (lf 101164465848332) (lf 17114587355) (lf 17114587355)) (lf 3408201)) (node (node (lf 14832328845) (lf 1035947767908483112) (lf 14832328845) (lf 14832328845)) (node (lf 117111747322053) (lf 1103472077786349576) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738601) (lf 891800694129475616) (lf 66527500738601) (lf 66527500738601)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 1026930675263766600) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1117002666804314164) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 134703462613062) (lf 6375989323) (lf 6375989323)) (lf 140754603065566)) (node (node (lf 385055) (lf 1035911484024356888) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 9371972915721065496640) (lf 11879702695) (lf 11879702695)) (node (lf 15101239497) (lf 7453367386077380771848) (lf 15101239497) (lf 15101239497)) (lf 3277089)) (node (node (lf 10268893331) (lf 918828887084204072) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 9150593983432754987092) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564941984) (lf 6125057704176870785044) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391829)) (node (node (lf 6375596059) (lf 918828887084269612) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 1103472078054785036) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438291503) (lf 90166933454884) (lf 69826438291503) (lf 69826438291503)) (lf 3441023))) (node (node (node (lf 1105927) (lf 1035944469373550603) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1008926169741606964) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396576851988690042896) (lf 666607517010395144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195139)) (node (node (lf 1695919) (lf 1008889885857579032) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 9150539933640156676168) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610379350219) (lf 5682263784414951669772) (lf 122610379350219) (lf 122610379350219)) (lf 3391789)) (node (node (lf 1261025489527668744) (lf 136347495333928) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 141300197695665) (lf 8486529214475047567450) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604253569890156580) (lf 7305631311597431685142) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375457)) (node (node (lf 53330676293663) (lf 8265042159511796252716) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453641) (lf 134700107366420) (lf 44535120453641) (lf 44535120453641)) (node (lf 958547) (lf 7453376409769309945894) (lf 958547) (lf 958547)) (lf 954846692946640920))) (node (node (node (lf 110510650499205) (lf 1026943869403299936) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452195) (lf 1117019159478976564) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 7305631303900850290696) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 10805715081) (lf 8486403077401597247512) (lf 10805715081) (lf 10805715081)) (node (lf 12819161239) (lf 9371981927318366765128) (lf 12819161239) (lf 12819161239)) (node (lf 1810637) (lf 7453178237092054122508) (lf 1810637) (lf 1810637)) (lf 3309887)) (node (node (lf 12416458905) (lf 109958276907048) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 1144037459111002208) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 882790196339834906) (lf 131407143526599) (lf 131407143526599)) (lf 3359083)) (node (node (lf 8265006124671624741008) (lf 9371900847131911159852) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99739700883462732043010058) (lf 1103486373048336416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 909834889216999492) (lf 991349) (lf 991349)) (lf 136347495235595))))) (node (node (node (node (node (lf 286725) (lf 1116987274916986924) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 9371927868729675431980) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 1103475378200330276) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 108864000032838) (lf 2007269) (lf 2007269))) (node (node (lf 900803497552822404) (lf 1117015861950873696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 24741897609229) (lf 7527172407557188288576) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 6493992579054663139336) (lf 14295916741) (lf 14295916741)) (lf 3162383)) (node (node (lf 1543675923) (lf 8043699234030272217112) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 8412670172889455689804) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 738667311682322444) (lf 69825498701855) (lf 69825498701855)) (lf 3506497)) (node (node (lf 10404368998033136959498) (lf 1026932871938015272) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505183301) (lf 1144039658134257764) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857387704486) (lf 6494001599448057430048) (lf 130857387704486) (lf 130857387704486)) (lf 3211631))) (node (node (node (lf 1597575) (lf 900825487650652224) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1026926274868150324) (lf 55528894341157) (lf 55528894341157)) (node (lf 120960038027460) (lf 134703329247300) (lf 120960038027460) (lf 120960038027460)) (node (lf 2105589) (lf 107759119499332) (lf 2105589) (lf 2105589))) (node (node (lf 9887797121270128132100) (lf 139646433312779) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719403) (lf 9371900858127027437632) (lf 3288719403) (lf 3288719403)) (node (lf 122059885166742) (lf 7305703361494888349704) (lf 122059885166742) (lf 122059885166742)) (lf 3408153)) (node (node (lf 10268876947) (lf 8486529178191163850776) (lf 10268876947) (lf 10268876947)) (node (lf 1581247) (lf 1117004865827848268) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 909804097522712588) (lf 1843297) (lf 1843297)) (lf 3342667)) (node (node (lf 120957017735316) (lf 1035951066443415592) (lf 120957017735316) (lf 120957017735316)) (node (lf 117111747289221) (lf 1103489669972656136) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 8191102056431446442020) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 1144024265575612488) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 1026932871938015284) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198023) (lf 6124949611188743929864) (lf 13893198023) (lf 13893198023)) (lf 2105599)) (node (node (lf 1302673) (lf 7379472332187444281368) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8043699260418551283784) (lf 16040452267) (lf 16040452267)) (node (lf 16711753881) (lf 891787498379329544) (lf 16711753881) (lf 16711753881)) (lf 3260711)) (node (node (lf 10671546515) (lf 1116987273641295912) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 9371972926716181774420) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 7010510426915794632724) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 10805829783) (lf 94565113954348) (lf 10805829783) (lf 10805829783)) (node (lf 13893181639) (lf 1103490769752735756) (lf 13893181639) (lf 13893181639)) (node (lf 16040911023) (lf 792724800862027814) (lf 16040911023) (lf 16040911023)) (lf 112159246352395))) (node (node (node (lf 1122439) (lf 1144030862041055243) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929636) (lf 1144034160575987764) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5704933395) (lf 675614716265152520) (lf 5704933395) (lf 5704933395)) (lf 3318163)) (node (node (lf 3288473613) (lf 1143997876691959832) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 9150566955237920948296) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253801626) (lf 6493920523659648335884) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 101715094462601) (lf 1008911876090232872) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027619828400288) (lf 9371981937213971415130) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099004218327990436) (lf 7305793441184017317910) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375461)) (node (node (lf 10625756950164884619280) (lf 8265060173910305767468) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874249) (lf 134702523662358) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007715) (lf 91266445082662) (lf 1007715) (lf 1007715)) (lf 1026904286984699928)))) (node (node (node (node (lf 548875) (lf 119852807651339) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 9150593961442522431532) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1103490771363348516) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 12348883024) (lf 8523800679) (lf 8523800679))) (node (node (lf 221195) (lf 125351439925259) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 9150485886046581620800) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295802005) (lf 738665112659066888) (lf 14295802005) (lf 14295802005)) (lf 3293455)) (node (node (lf 3422773267) (lf 8043735262827291246616) (lf 3422773267) (lf 3422773267)) (node (lf 12819194011) (lf 9371900864724097204300) (lf 12819194011) (lf 12819194011)) (node (lf 12913288357932668928030) (lf 828755799320117260) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195205)) (node (node (lf 14698111123) (lf 1008922871206674472) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 9372063008604333998182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 792721502327144480) (lf 66527500755045) (lf 66527500755045)) (lf 3342703))) (node (node (node (lf 1597587) (lf 1116998268757737483) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 918844280247222324) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960037978252) (lf 134705074077790) (lf 120960037978252) (lf 120960037978252)) (node (lf 2089087) (lf 999907975236288582) (lf 2089087) (lf 2089087))) (node (node (lf 11610988677) (lf 864774695634141208) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 9371927879724791709760) (lf 3154468903) (lf 3154468903)) (node (lf 1745049) (lf 101164197216264) (lf 1745049) (lf 1745049)) (lf 3195163)) (node (node (lf 14295408773) (lf 9150620972045170425880) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 8412697198885266473044) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457250336) (lf 8191029990041315360788) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 1302559) (lf 1144039658134208552) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 134699302060040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355992209000575549482) (lf 8191147092427720228900) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 112157300195339) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 981901273039798324) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 630578721601978376) (lf 16040714439) (lf 16040714439)) (lf 17249018081)) (node (node (lf 1433739) (lf 8412490000317058220056) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 9150503904843137646664) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 909801896888844296) (lf 52232909840411) (lf 52232909840411)) (lf 3457321)) (node (node (lf 18143619768341) (lf 112155286732840) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 1117009263874359380) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 101165002719252) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 12819095707) (lf 7822284272944942678060) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 134699570495500) (lf 15503843527) (lf 15503843527)) (node (lf 17248936113) (lf 909828290939273254) (lf 17248936113) (lf 17248936113)) (lf 83566373568519))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1117015860944044084) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 7305604282303086018568) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 5435957257) (lf 8412580072309605793816) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703204) (lf 9150593976835685220424) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 7305577262904345001996) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 101715631349909) (lf 1144019866924613672) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033746499) (lf 8486529217773582450784) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 82470352060438) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 15100813471) (lf 9150503889449974857772) (lf 15100813471) (lf 15100813471)) (node (lf 110514274869385) (lf 1103473178505953306) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 909820590197129258) (lf 811059) (lf 811059)) (lf 1116976279532273688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 9371972904725949218860) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 134701181108260) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161204) (lf 891817185193279550) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269899) (lf 1144039658134208523) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 8412634137495366893632) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728663) (lf 7305658325498614562824) (lf 1728663) (lf 1728663)) (lf 3227925)) (node (node (lf 10403111059) (lf 9371900836136794882072) (lf 10403111059) (lf 10403111059)) (node (lf 1392794) (lf 9150566957436944203852) (lf 1392794) (lf 1392794)) (node (lf 15101321423) (lf 891813890684928012) (lf 15101321423) (lf 15101321423)) (lf 3260743)) (node (node (lf 14832378011) (lf 1117009263874179112) (lf 14832378011) (lf 14832378011)) (node (lf 117111747289283) (lf 1103464381204840456) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500754985) (lf 7305793446681575456800) (lf 66527500754985) (lf 66527500754985)) (lf 3375481))) (node (node (node (lf 872488965) (lf 981894675969933319) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 1026930672914726964) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 1103490773510832196) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544902398014) (lf 1071967769371410506) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7527046280383705464964) (lf 981868287690604568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8486529200181396406336) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 855758701360300040) (lf 2040009) (lf 2040009)) (lf 3178785)) (node (node (lf 10256524826167014998022) (lf 9372062965723380514840) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564847) (lf 8412724220483030745172) (lf 1564847) (lf 1564847)) (node (lf 15101321377) (lf 7305631310497920057364) (lf 15101321377) (lf 15101321377)) (lf 3293521)) (node (node (lf 6375612447) (lf 139646433312808) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 666609718919331852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 7305766427282834440228) (lf 69826438324327) (lf 69826438324327)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1026937269984591879) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 116555346772020) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 828743704423596040) (lf 53331750395977) (lf 53331750395977)) (lf 17248821441)) (node (node (lf 1695879) (lf 918817891967991832) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 8412670170690432434248) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765696389844702937114) (lf 999873891047030792) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244331)) (node (node (lf 1261025489527685140) (lf 125351036878888) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 141300197744817) (lf 1008926170412744794) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604255219359170628) (lf 909808493958610964) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3277151)) (node (node (lf 14966841503) (lf 7527172396562072010796) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 1103473178103300116) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819056) (lf 1071957877524906022) (lf 17181819056) (lf 17181819056)) (lf 900803497686532120))) (node (node (node (lf 79791760605864921497911300) (lf 1117012563684425818) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 1117018059967332404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728659) (lf 6125039683181291503624) (lf 1728659) (lf 1728659)) (lf 3260681)) (node (node (lf 9731940489) (lf 8043681219631762702360) (lf 9731940489) (lf 9731940489)) (node (lf 12819308711) (lf 9150611991234194735176) (lf 12819308711) (lf 12819308711)) (node (lf 1843421) (lf 666609717644263436) (lf 1843421) (lf 1843421)) (lf 3522869)) (node (node (lf 12416393365) (lf 1008916274136809512) (lf 12416393365) (lf 12416393365)) (node (lf 15235326147) (lf 9150621011627589025888) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 101165405372442) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211625)) (node (node (lf 12953329809) (lf 8412670155297269645356) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 1103473178908606496) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 96764003221552) (lf 2007251) (lf 2007251)) (lf 109960223064104)))) (node (node (node (node (lf 1335429) (lf 9060565044) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 9372062976718496792620) (lf 29140078338083) (lf 29140078338083)) (node (lf 1495237412451287052) (lf 101166210834470) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1040507) (lf 891820485338775620) (lf 1040507) (lf 1040507))) (node (node (lf 9887652990688889487364) (lf 1117019160754192486) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96768634470540) (lf 8412670166292385923136) (lf 96768634470540) (lf 96768634470540)) (node (lf 14967005383) (lf 8781397851398063046664) (lf 14967005383) (lf 14967005383)) (lf 3227927)) (node (node (lf 46732801122323) (lf 9371927857734559154200) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823350956063) (lf 9371954907919625748556) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070879) (lf 7453340366678639755276) (lf 14967070879) (lf 14967070879)) (lf 3457353)) (node (node (lf 10805747853) (lf 119853881704488) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 1103473177297993736) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139051561) (lf 87967910199328) (lf 57731139051561) (lf 57731139051561)) (lf 3473785))) (node (node (node (lf 1409392645) (lf 1035937874518523976) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 1144024264971190324) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731147) (lf 134703462809670) (lf 7449731147) (lf 7449731147)) (lf 140754603065534)) (node (node (lf 647215) (lf 83569997578264) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 9150620994035402981440) (lf 12819243183) (lf 12819243183)) (node (lf 16711950549) (lf 882780299124572168) (lf 16711950549) (lf 16711950549)) (lf 3326241)) (node (node (lf 10268893331) (lf 954857684640038952) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 7010501419716539875348) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 4228112407) (lf 954857684640104492) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1103473177566429196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 999889284209819684) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473791))) (node (node (node (lf 73735) (lf 116555346771979) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 1026940568519524404) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292496) (lf 8191020976244990836744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227907)) (node (node (lf 7600842271574581133446) (lf 1026904284635496472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132547092496) (lf 9371900862525073948744) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510733373595) (lf 5903624713299868942348) (lf 121510733373595) (lf 121510733373595)) (lf 3440941)) (node (node (lf 84122774184073) (lf 139646432870440) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197695649) (lf 1026940568922259546) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134604255219358924836) (lf 720658410730946582) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3408225)) (node (node (lf 53328528744465) (lf 900814490588217388) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259986953) (lf 1103469879702585366) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007735) (lf 891803991053746214) (lf 1007735) (lf 1007735)) (lf 954846689523597323))) (node (node (node (lf 110511187435657) (lf 1026943867054456843) (lf 110511187435657) (lf 110511187435657)) (node (lf 783720904639398026) (lf 1144040757645852724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531287650685304900) (lf 720650712538939400) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195149)) (node (node (lf 11879456905) (lf 900803495471939608) (lf 11879456905) (lf 11879456905)) (node (lf 12752191654) (lf 1117002666804592712) (lf 12752191654) (lf 12752191654)) (node (lf 1826911) (lf 828750301761896460) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 12416393353) (lf 1117002666804314152) (lf 12416393353) (lf 12416393353)) (node (lf 15235375299) (lf 9372063005305799114848) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 84669375315994) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)) (node (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1103489671583268896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 107764488208452) (lf 958565) (lf 958565)) (lf 139646432772107))))) (node (node (node (node (node (lf 548869) (lf 109960223064116) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 8412724198492798189612) (lf 3422871587) (lf 3422871587)) (node (lf 981897982156300426) (lf 134702523777060) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 1071965575314260038) (lf 2007253) (lf 2007253))) (node (node (lf 900803498022609030) (lf 1117015860944044043) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055082509) (lf 7822320312737077985344) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 828752500516749320) (lf 14295916693) (lf 14295916693)) (lf 3211535)) (node (node (lf 1812111379) (lf 8412634115505134338072) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 8486457149184428113996) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 828753600296828940) (lf 69825364451407) (lf 69825364451407)) (lf 3522881)) (node (node (lf 10671579283) (lf 112157300195368) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 9372063007504822370404) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008761233574) (lf 828753601639006240) (lf 127008761233574) (lf 127008761233574)) (lf 3260783))) (node (node (node (lf 1204363) (lf 954868683447631936) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 105560230330420) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713499443340) (lf 134703463465030) (lf 112713499443340) (lf 112713499443340)) (node (lf 2105565) (lf 999906876395864132) (lf 2105565) (lf 2105565))) (node (node (lf 11611021453) (lf 1144050654123114616) (lf 11611021453) (lf 11611021453)) (node (lf 3288719399) (lf 8412697187890150195264) (lf 3288719399) (lf 3288719399)) (node (lf 1843413) (lf 792708308187611144) (lf 1843413) (lf 1843413)) (lf 3490073)) (node (node (lf 14295408787) (lf 1026904285038542872) (lf 14295408787) (lf 14295408787)) (node (lf 12953575599) (lf 1144026463994724428) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 76972793921548) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 120957017735308) (lf 1035953265466703912) (lf 120957017735308) (lf 120957017735308)) (node (lf 125907840311429) (lf 1103490769484300296) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757233557544) (lf 747687705076613156) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 954875276826345483) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794660253702) (lf 112157300195380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966972619) (lf 828739306377019400) (lf 14966972619) (lf 14966972619)) (lf 17249067233)) (node (node (lf 1433745) (lf 7527046284777389129752) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 8265060189303468556360) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867118911640) (lf 8191246156226359771144) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3309863)) (node (node (lf 1237139) (lf 1144008871808172072) (lf 1237139) (lf 1237139)) (node (lf 175926223028256) (lf 1035944469642133588) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 8191102047635353419796) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 12819112095) (lf 1116987273641361452) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 1103492968776024076) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114718415) (lf 855785095410728998) (lf 17114718415) (lf 17114718415)) (lf 123154362793995))) (node (node (node (lf 1237127) (lf 1008926172358901850) (lf 1237127) (lf 1237127)) (node (lf 10920940888539839889416) (lf 1026943867054456884) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107586627) (lf 8191029983444245594120) (lf 6107586627) (lf 6107586627)) (lf 3416479)) (node (node (lf 5435957261) (lf 7527136356769936703512) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 9371927884122838220872) (lf 12953460881) (lf 12953460881)) (node (lf 990912328639266970) (lf 828743704692031500) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 10268893321) (lf 1026926274868150312) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 1117012562409242714) (lf 1597507) (lf 1597507)) (node (lf 134155788124324) (lf 891795194960723990) (lf 134155788124324) (lf 134155788124324)) (lf 3391845)) (node (node (lf 87046201075363972919787536) (lf 8412634126500250615852) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12101532530700077023300) (lf 1103486372377247766) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1007699) (lf 999890383721447462) (lf 1007699) (lf 1007699)) (lf 1035911486239457304)))) (node (node (node (node (lf 286739) (lf 123154362794036) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 9371954890327439704108) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1103492970386636836) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 122058139566174) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 7822338327135587500096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9003002017000365523092) (lf 8781388844198808289288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 10134659219) (lf 8265096191712208519192) (lf 10134659219) (lf 10134659219)) (node (lf 1556650) (lf 8265123241897275113548) (lf 1556650) (lf 1556650)) (node (lf 15101321435) (lf 7453250294686092181516) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 1794203) (lf 1026937269984591912) (lf 1794203) (lf 1794203)) (node (lf 97926681079912863791333380) (lf 1144050653250650218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 909828290536620064) (lf 57731273498697) (lf 57731273498697)) (lf 3482023))) (node (node (node (lf 1597603) (lf 918844284206678088) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 954873077803057204) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 16443179112) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 108858631127110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13758472325) (lf 900803493189976088) (lf 13758472325) (lf 13758472325)) (node (lf 4228243499) (lf 8412724209487914467392) (lf 4228243499) (lf 4228243499)) (node (lf 1843401) (lf 999900281473581064) (lf 1843401) (lf 1843401)) (lf 3244315)) (node (node (lf 954846693886673028) (lf 9371981900930087698456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114341567) (lf 981901274113589332) (lf 17114341567) (lf 17114341567)) (node (lf 193520556703776) (lf 675621314945531924) (lf 193520556703776) (lf 193520556703776)) (lf 3211601)) (node (node (lf 2214846491) (lf 1117019159478976552) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 1103512759717183496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355992209000575352874) (lf 792723701350400036) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 981901273039798283) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1008922871206674484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 5903624711100845686792) (lf 16040845519) (lf 16040845519)) (lf 17249018049)) (node (node (lf 1695883) (lf 9150359763266782461976) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 9371864833728054919240) (lf 26941189365801) (lf 26941189365801)) (node (lf 50033349713947) (lf 909801898499457032) (lf 50033349713947) (lf 50033349713947)) (lf 3522857)) (node (node (lf 13745439023113) (lf 116553870114856) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 1144030862041235540) (lf 106115691389089) (lf 106115691389089)) (node (lf 1035953273856082082) (lf 7305793440084505690132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539291)) (node (node (lf 14966579355) (lf 8043645201829859950636) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 1103512759985618956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2097390) (lf 101166210482214) (lf 2097390) (lf 2097390)) (lf 83572212269080))) (node (node (node (lf 40134926082057) (lf 119853881704459) (lf 40134926082057) (lf 40134926082057)) (node (lf 58826892337187) (lf 1144037459110920244) (lf 58826892337187) (lf 58826892337187)) (node (lf 14295916691) (lf 693629114774667272) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 3288604689) (lf 9150449835259330035736) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703188) (lf 9371954905720602493000) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810651) (lf 7453151215494289850380) (lf 1810651) (lf 1810651)) (lf 3424565)) (node (node (lf 10805780629) (lf 918844280247222312) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 1026943867457142880) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 999881587628425238) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 10805780625) (lf 9371864818334892130348) (lf 10805780625) (lf 10805780625)) (node (lf 13490512009) (lf 134702523695130) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 101166881767472) (lf 679987) (lf 679987)) (lf 1116976278524854283)))) (node (node (node (node (lf 1106053) (lf 126452897726516) (lf 1106053) (lf 1106053)) (node (lf 1017906985415508131) (lf 9150620983040286703660) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1495239061920104516) (lf 1103512761596231716) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 206716307144808) (lf 891817186803892286) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1400971) (lf 126450951569419) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150503900445091135552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827015) (lf 747672310303211528) (lf 1827015) (lf 1827015)) (lf 3277077)) (node (node (lf 14161240211) (lf 8412697165899917639704) (lf 14161240211) (lf 14161240211)) (node (lf 12752076954) (lf 8412724216084984234060) (lf 12752076954) (lf 12752076954)) (node (lf 17114603743) (lf 909828289194442764) (lf 17114603743) (lf 17114603743)) (lf 3293511)) (node (node (lf 10403094669) (lf 1144030862041055272) (lf 10403094669) (lf 10403094669)) (node (lf 125907840311491) (lf 1103466580228128776) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273269289) (lf 882793493264105504) (lf 57731273269289) (lf 57731273269289)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 981894675969933323) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 1035937872303685684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 134703328395332) (lf 7449747535) (lf 7449747535)) (node (lf 14093884496544365527102) (lf 122052770775120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253969) (lf 1008889885857480728) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1026926275271098432) (lf 7449600047) (lf 7449600047)) (node (lf 1646745) (lf 855758702970912776) (lf 1646745) (lf 1646745)) (lf 3211553)) (node (node (lf 1252017190694215686) (lf 94561490010152) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1564831) (lf 8486511196778003169364) (lf 1564831) (lf 1564831)) (node (lf 15101304993) (lf 8191075026037589147668) (lf 15101304993) (lf 15101304993)) (lf 3342673)) (node (node (lf 2080595991) (lf 1144050653250650152) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1103464381473275916) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 891802893152731172) (lf 69826438324303) (lf 69826438324303)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1026937269984591883) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1117009263874179124) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750363153) (lf 7010429355525432049672) (lf 53331750363153) (lf 53331750363153)) (lf 3162371)) (node (node (lf 1433759) (lf 954846689523826712) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 8486457146985404858440) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696388194831515674) (lf 1071931485487693832) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309867)) (node (node (lf 1261021641035644936) (lf 126450682724392) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 141300197744801) (lf 9150593986731289870426) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604255219359170596) (lf 81370840432660) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3318163)) (node (node (lf 1318945) (lf 7822320301741961707564) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1103475377126588436) (lf 40136939708425) (lf 40136939708425)) (node (lf 2097328) (lf 7305793449980110340134) (lf 2097328) (lf 2097328)) (lf 918817895927611416))) (node (node (node (lf 79791760605869319544422404) (lf 1144034160575987723) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 1144039658134208564) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 6493974564656153624584) (lf 14698569923) (lf 14698569923)) (lf 3293449)) (node (node (lf 10805715085) (lf 8265042148516679974936) (lf 10805715085) (lf 10805715085)) (node (lf 12819308695) (lf 9371972920119112007752) (lf 12819308695) (lf 12819308695)) (node (lf 14832804045) (lf 8781316788803793485836) (lf 14832804045) (lf 14832804045)) (lf 3162431)) (node (node (lf 101715631349897) (lf 1026930672914726952) (lf 101715631349897) (lf 101715631349897)) (node (lf 13624729795) (lf 9371981940512506298464) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 7305793443383040573466) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309929)) (node (node (lf 15100813457) (lf 8486457131592242069548) (lf 15100813457) (lf 15100813457)) (node (lf 58829979623499) (lf 1103475377931894816) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 104465953521726) (lf 1859795) (lf 1859795)) (lf 123154362794024)))) (node (node (node (node (lf 1597573) (lf 7113965579) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 900825483422728244) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849541) (lf 134701315325990) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007723) (lf 909834882237677636) (lf 1007723) (lf 1007723))) (node (node (lf 9887797105876965343236) (lf 1144040757645852683) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119165653132) (lf 8486457142587358347328) (lf 95119165653132) (lf 95119165653132)) (node (lf 14967005335) (lf 828755799051681800) (lf 14967005335) (lf 14967005335)) (lf 3277079)) (node (node (lf 46732801155093) (lf 8412724187497681911832) (lf 46732801155093) (lf 46732801155093)) (node (lf 1432179870104141854) (lf 9150611993433217990732) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 17114587343) (lf 891789699013197836) (lf 17114587343) (lf 17114587343)) (lf 3162443)) (node (node (lf 14832378005) (lf 1117012562409111592) (lf 14832378005) (lf 14832378005)) (node (lf 125908377215173) (lf 1103475376321282056) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 6494001601647080685604) (lf 66527500509225) (lf 66527500509225)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 109960223342664) (lf 2483134469) (lf 2483134469)) (node (lf 56628003266595) (lf 954875276826345524) (lf 56628003266595) (lf 56628003266595)) (node (lf 6375989319) (lf 16442523728) (lf 6375989319) (lf 6375989319)) (lf 140754602934462)) (node (node (lf 81605370723245044590002182) (lf 1116976278524985368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1116998268758081600) (lf 16040468655) (lf 16040468655)) (node (lf 16711950537) (lf 8191237149027105013768) (lf 16711950537) (lf 16711950537)) (lf 3195173)) (node (node (lf 10671562903) (lf 981879282806915112) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 8486529211176512684116) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 738671709728833556) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 6375596055) (lf 981879282806980652) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 134702523580428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503584176538181550126) (lf 1071946878650482724) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506559))) (node (node (node (lf 188423) (lf 1117009264881107028) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 1035947767908483124) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502259728) (lf 666607518621007880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3252619)) (node (node (lf 1187857) (lf 1035911484024455192) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8412697192288196706376) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 6051198665889813790732) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 10268893333) (lf 900825483422728232) (lf 10268893333) (lf 10268893333)) (node (lf 141300197630113) (lf 9150612001129799385178) (lf 141300197630113) (lf 141300197630113)) (node (lf 125909316706469) (lf 828753600967917590) (lf 125909316706469) (lf 125909316706469)) (lf 3440993)) (node (node (lf 53330676293657) (lf 9150485875051465343020) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 1103472078725873686) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 891803992664358950) (lf 974947) (lf 974947)) (lf 981868287690473483))) (node (node (node (lf 684626317392527492) (lf 1035951068658057312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 136347495776308) (lf 1417261) (lf 1417261)) (node (lf 1531287650685304852) (lf 8191075019440519381000) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3244301)) (node (node (lf 11879587985) (lf 9150485864056349065240) (lf 11879587985) (lf 11879587985)) (node (lf 12752191638) (lf 1144024264971468872) (lf 12752191638) (lf 12752191638)) (node (lf 53332690034767) (lf 7453205258689818394636) (lf 53332690034767) (lf 53332690034767)) (lf 3375425)) (node (node (lf 6789122479188201341064) (lf 1144024264971190312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 6125057710773940551712) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)) (node (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 134700912476192) (lf 113813212455107) (lf 113813212455107)) (node (lf 958549) (lf 999906881764573252) (lf 958549) (lf 958549)) (lf 1008900883591462956))))))
set_option maxRecDepth 524288 in
private def p31513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f604b827c879f01ac1e7408180ca0202043c065010d159e30285668acb18142b2448f8c0e123a041c0650105186e301861a9cb7012c72d4e61809a398277fc067008e3bfa0f1c1e300e13e1e13f823082bb02340ae4f858de21b7e3c786de9d8303ac7604f8386ba18aa774c04701ea01947744f818a463dfe23884e69efb3bbc37dc7570df51c9637e87249ef7012c73d407f809201fa355c7a30d551b1e04580e5050e00fc04e4663802a198c3634133820a05340994f79805a0eca7bbc2231c993dd60e280dc9ee700bc1d94f71841608d2345c13b023102fe05f868b0f121d542854f6f858a172a336c0650096020a267c4cf0cd93db634580be9cc7012c731415d820e060a03fc15d00fd3dae293850a8d2f1e2434b4ed180ba02fc02e8ed09ed30fdc4b94f67889a12927a6cedd0cdd1a1605f8f4d0d093b0e1568ec29ecb1c44390c7a50e413d8e04b82b901b9101e04c84069ec3017405f86850f4619bc03a800504713d7e17280dc88170264205470f8e1e1e8c396845e9ebb01a415d80dc9eb70f8422c4f5983720234084865e9eaf103422d4f55806a0282346c0bf0d1a1d5c3c585be9ea310c402e836d1ea13d4e02e8f5187b60ef27a7c0a705411a2634480be9e9b1e8c396845a9e9701741ed83c08d131a2433980748d1f1a3c05f4f498c5e0c8a09ac05d02a204d27a3c5271cb13d1633987309e871a1405f42398472090a7a0c05d04a600e40384f3f80ba00ec1f180729e7b0d0c16d4f3b8a4e117a79cc62f0b7d3cde059829e9d9f017477787570d8e090400780051d9d3bbe02e86770d423bba79ac05d02a204da37cc7890df13cce34e86ae8daf1d5c36b4f31857e172a797c233046a3cb6106829c8e331bf438c4f2b80a20a5c794c20d04611a1e34380be9db302fc76c81829e4f0d641854e59817e117c72c86849e4b0afc2e74f2381f20ba20f1cef703c53c6e0a88f1a82db05b41854f2180ba038404e80731e3f19cc33f4271811e09c2784c5fb1e113c76169834a9e37017407481b103c604cc78cc69d0d713c5e39b86fd0d051a0636b87570d013c5607c829905d13c4e3cc87029e2301440d446638eae198a309c6131e1f188c3cb87ab0f511b363c786cc9e1b011c0d546158bf6118c30a4f0b9d0614aa784c6090c251d1e3d587469e0f16cc2c247998f361e62782c68d017d3c0e255830a8e771eac39d46678cce188a780c58d1c991ed63db87b51d513bfe07d816100fd3bf622785229df7082c11846d18f461b4277cc0eb0cbd1b0e3c986c29def1ae4339c7930ce53b0603082571d813bd602f81348dcb05440f1465f80be197a369c6d30dca0b5a760c03700e119f63d2867c9c9f3b0416b466d8be2188c72787908c6b19b431a4ef18bf619b47544eeb8f4a1b4a360c0611de119960d780bf013e1a143d1867a8cb31b0436386590cca19bc38b8eea9de71a2405f4eeb9dd601d2389c7930e253bc610282429ddf01c400181328dcb1e943724eed9dda02fa34ec7930d393bb634e87930d11197e05f86890cbe1a7409c46e98cca1ba2775c00707791a663d186989dab017c76a4ee9829601fa773c05f007203a40a88ebf80e202fc75f866e8d631e243584ecb9d961b02772c1b702653b8e16383009dc31e8c3604edf80ca01fa356c7a50d593b763d1870e9db702fc344865f0e260eea76cc6ad0f4a1a1a76bc0c505d13b560848ed3817e3b46344865f0d3a04d234fc69f0f121b12767c13300e23b3634c8ecb8f4619ba764c6b70d271e943494e6b813239aa763c6650d8d3b163dc877d8f561df211cc6c7017e199434642338466007411c4ec3840a0902760c0bf0dc63afe3d18684810b01940424ebd891a04ba75dc6090c663ae672086109d6f007c01782309d6b1834319866d8f6a19b43d3c7a70c453ace32285c10c793a2e10985f88cd713ec745461588fe1d0430a866b0f3d3ac6303862a9d5f050c1804ead815210b2755c60b0b261842754c6091d391bb63d586ec8cd31e64334870306893a7e16683448a5b188c2968e9f0f513a9e73680309d4b077c1a34ea38a523a8639d8e9f8f561d7274ec61d0c6939be27c862a8ddf0bbc3118e6f0ddd3a6e2fd86149d3313b4315473d8f361cf2353c66b0d4d3a5e39c87458f6e1d1274ac0ff05d13a4e3cd86ee9d230b9c17080dc9d1f13ec05481f7034d3a3610a82c504f93a2e0fa80a9034d3a262f98e549d0f0b0413e4e858a523a0e3cc879b0ebd158630285609d03083418a4e7f86220c5473ec097041a0b0c13e4e7b80ca03f403f4e5786ee395a73cc099088a0ddc20546f78f461bda73bc7151ceb1e2434f4e73819e03540184e718c461da4737c79b0f5939b610785f89cd7111c2054e698b9e175c15f8e67889e0372732c4f30851398e07d806502ee01fa730c0fb00ca05e41f880809cbf05bc26347518f461d4272ec4f30859396e03280fd010539663d1872c9caf026422284029c73188c1a287a90f561c02333c7ad0cd21bbc3d486670f2e38e272ac4fb0c55394e31083f709a2394631187451c9f1edc3d345af8c420fdc2d74e4d8bf6184c2ab8e4b8f2e1d9e3d587669c931884723c28b0c461b7c3c787ae9c8b13cc3154e438c420fdc26b4e418f2a38fe3db87b49c7b17ec2cf861688df11b423780309c7717ec71cc6150bc60bb2308c5fb0c21) (ReplayFast.packedGroup 6 0x21b629587610f7d216e327862a9033192c30d47e9a0fa21b4445889b10b6222c44d904909721fa408f881890b712ac42d507d89de222c44d90738c0641ca83dc377079d41e62aa90778ed21dfa83ac0b305410ed617885ed0ab50eae1d5801f076941ce325862aa0e3014c210906f86e20eb2836c7410f5941ae394841ca0d3140429550678e761d9c2aa85eb08f9410e1c4841c913f02cc216488ba0861e5c445889f0bf618743b150658b6618c2831c3a3091d41860a184a4a0bf1e4482ec7810b61416e2fb85630ac201641b983aca0b31dec36c505782860bfa82ac60520a71944315505186320c42827c75d0a5141362a48030a097140426a5049811a0244809904788c61d24822c73d08fd40ce23884ef2065410e445889f2083182474d503f8ca618aa445c645111540f6096848ea07715242a38030a07311f41bf842ca06f063c81ac47109c53d7e16f8f5ea067063c27150318b92171c816853aa05f172406e4f139e260d1a816c1f703da0372813c7810f21225e18c83469117225c30f808d0122023c44590270f5a1e9c3a6877b0b6217ac26b84ef10d9409e0468091011e17fc2ec85db10b616c4275878310da1d3426b488ba04e225c30f87a70ef64084445902b8c0a18aa814c6230bba3a6a813c601103140961629023841a09f2810c091011e405a80fc7990efd40767878e9aa0371d2480cc7991d35405e2a085b0a02b1954315501388c6135a808c0610e2e1c4c7638ef30016090a807c09301ee0372806c01b0461402e27684e69cbb101c20583711cb940261de90079e9a01d2802c03d00be038c04e813320071a6433d50018c0a08d27ffc03b01d6098c1f180749ffb13d40d54ffb80760f5c1de8ff99e9a01ca7fbc5191feb11c42704ff38ad616f235bc09d0d6e079211bc5f91cda00c42a382369fe306f477a4fef81ce010420a80a08da70a043694fed833e3e7a7f5c57b0bf13fa60d08f9e8c9b19343154fe78e320eea76cc08f055e3b62765cecb04853f961ba83ac9fc70d7c3154fe1825e13e40d34fdf8b8e18ea7eec46309a13f6e74082349fb307fc7a08fd79d9609027eac3ef01013f4e3378fd1886a1c7a7e7c06703a203727e6c6470a2e18fa7e5c03507c210540398fc99e3e027a7e3c0fd02e301240b84fc5857e0ba27bac0671ee93f0e324863c86ab011c15e80fd05323c5405a83551ca93f060ea8e669f7f0da41dd4fbd83ca027c35bc67d0d6d3eee1ba83b09f73090c00983bc9f6f0a9c2b685bc9ccf0b2c7334fb58d26048a7d9cf9100e13ec620a809e9f5f0fc4042435186a20c2a7c8cf910cdd3eb61b783ac9f5700bc1d74fa98cea1aec0f24fa7800e0eea78ccf191de905c60b88ede9e673bd479981848d031a0404e4fa58dd20b6a7d1cecb1d853e8633980749f3f14e43154f9d80963b7a7cdc36907793e661658f97889a03727cac39d0ac13e4e738855a8d3f3b0c34f8ee49f231a6409a4f8f86de0ec27c6c67f1f171a7477a46d3854a080436982729eb7188c383834686eb0dd41b985f89eb306ec38f4f558c8e145c31d4f5380e23d0e3378f3d8d323bd279dc0fb02d63ce60248ede9e431eb4778c7610a513b9e39587ac9d7719f404e47b78d8a39d409c47b382a23b923d8c03501391ebe2218f388473018411c46358c3a18d2332c0e30cc9196603186588f5706c477347a981da3d6a3d2c4351e751e8e1548f3c8f370acc7ac47938c3a3bc23c7c08b1e4104ce0d88132826b06c409a478d88663d4a3c5c08b1ea91e2630e8eba80eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c45b18c3e16c22d6c61f0b5916ae30f85aa89b3188426c44d58c421352268c62109a115662fe85588ab717f42ad4183811a060a120c0610481028604580a0814b022c0524273811e09ca0c2c08d03090efe03183be877b018c1de409d811602721fec09107f90eee03183ba8787018c1e143c180c60f02122c06104890926030824884870184121424780c2091a09cc05f027104de02f813687f702441fd409f8116027a051c08b01450bc630082f085df180417742f38c020bca241c5ff090512062ff848088ff17fc23f42ed8c020bb213ac08f04e918c630e863089af188426b44d38c42134a30bc5fb0c2d11f62ff847c8c67187431946378c3a18da2aec5fd0ab915562fe85548aaf17f42ab407f80ce01fa3b8c79b0ee11da63cd87688ec71eac3d447278f561c9a36dc7ab0db519763c9865c8d2b1e4c34a471f8f463d0a32bc7a30cad1c263d1871e8e0f1c2438346f58e121bd2370c7090dc11b3e38486ce8d531c2435447618ec61d823a6c7630e991d063b187408e571d8c39547818f1e1e023b9c78f0ee51ca63c787288e3b1e3c38e476b8f1e1daa2f8c7b70be11dee3db877a8dfb1bf43c647798dfa1de23acc6fd0eb11cde37e87368eaf1d5c3c547778eae1dda3aac7890ea91aee3c486ba8cb71e9432d470d8f4a1c3235fc7a50d7d188e3d986228f5b1ec431147a98f52188a3c8c7af0c4519863d686228be31e442f840158cc2005232ec65d0029196e32d80148caf195c00a41e381d201740f14ec380c23b0a772c10900be3b920aec1af02b93e2607a80471dbd3a3604b8e8c9d0f025c74344038132100a05ac0930169158e3028562880b0264202440981321022127c069049d)) (q (ReplayFast.packedGroup 6 0x3bd4638869b09be1c848be8ccea30305ec0fd517d86da0fea76ac1b71da944763cb8d898dda0bb2425c2250ab920c66a3884b1b1212d425588309de301ac0328cab07b232c2627c06b00ca313a418c0d10186052c0fd806b00ca008400b812f10623bc474c8ffb029a313e62f83d918b120c6010814b002e04bc06880c303f6460c4188807189e1fd2804c013000a4022627c11f189d3fee035806700ca31a41ec8c629de301ac03383e507b635ac0a88d9a9d3301ac0328c8107b231ea6c4c4b9103218644258d891a8e034406187e103f611542eb87d70956034c06182e90042005c097907e9b1312e425a87d09adf10341d94d69871e1c343384d6187b60f846fc4d598cde3b741dd4d47860e447269bc06b00ca34dc71883e5198d34de1ed83d919a934ce08f84829a530da47fd4c7fa20e0bb2630c14d18c1317662e815102a634a262ecd33029e3562425cef122ea12d44258c5c8f6f1edc1244c678042005c097484b81aa034429184ab0c06319c40c8619060e3a640a5806b00d2009400b83ad18fe34dc6ce8d991b2e36248c0856f106220f48b8884a9a6f052c035806702a245f48c14c7f80d6019463e8cd3198a32f41ea918298cf035406885230296180c06181fb0c9e34c262ec4ab103212d47788d691a8e052c0108017025e31746b0814f02a234da62ec06700ca319c62e8c7e9ad3052c06880c3060e07ea6b0c06b00ce35bc6b483dd04b61fd262ec14d18b9351e0a5806900ce01940108017193235840a7812f1a8d3bc625c8ef09137226c3ad518980d2019c1804ef18fc245d43f980170046462c11a918922e21f9c3068ef11d39462e6d187c8a31301a403391868f830d1438387c0994f0944653518786320c0a778cef10f7d4616277818f0349460e41c87d103be20928c0cd9707c636728bfc06b00d217042c4517d9ace35b61ee8d6c9aaf0f746ab517ba2e20ec28bcc06b00d20f7412d8ddc990b0964642517787ba367263bcc7504b231da6a5c25b04c63612698c4ef0c55313e03480651a7234c412d8c4e98a7352c629825b1a8145d6034806706720c0a6d1c06900ca45d48bb8c899b46096c644517780d2019412a8261192d45d6034806519a637941298dba9b57095c1298daaa2e7094c669517180d601a48b7c5450b0d36c603580651956094c6d8516d8cea1c541ed83bb000e01ca8b5cecd026d45a615382388cb319641214fa188b23e843985167808e03d40404faf809a3eba8b2ce73079d458e22683cea2c3363412b8d8a9fbf19147ef515f81b203240b181faa2bb10848adc371080545660838184a2af13340c24f4983820adc7a44f0580be06fc782515588e60df42fc5153837a04e28a8c4ed08023fda799c1b702120534799514f81ea020a8a6c1df1e273c4c30b514b88920df42025149a05a44ca8a3c7910f0216aa8a2c7810e95450e3cb87670aa945062e0863aa27f182c308513d88d217e289dc04901090ed61c383b5090217ac2f7855b220e0bba1dac73f0e861dac37a83b4a2730e1c89bc5410aa944d62f085e321f544ce27a853aa1e70cbc8795131838e424a897c5450ac144b62c7853f0aaa105c395876ca0df158c2b0805920dd44ae28084d0a25302cc14e512787260e840184f7980363de2892c22105a60a42891cc931b920f5c6e551219b8237342d48dd4a23f15141e485869d973b2c03a511d8c9e186a88dd0950a5544663a0847c8033024c0138019012a04bc0d4511789f610a288ac38908f9444e3cb8eaaa223181c81f510f85de1bd43d08e9aa21b024c00c8097005208d414f510b8b363932884c093012e0a72883c76b0de11a3608d81a8887b10f434651058a82155a881c3f70b554406231847ea1ff180c73750fd87ee16c287dc47f21f30bbc37a87429fc3024c0138019012a3f840d150f788d6139a87ac093012e0a7a879c6490c7d43c6800829ea1df1e443b58554a1db15142fc50eb853e43a600c80290469409e81385aca1cf118c2808e52a1cb140426950e3813202547bf50e1806a01cc78f878aa1bf0b8c1b25045a08a198286ed06d08f9436e1608211049d43661f182610aa625da86bcf431e7d435615d90c4a1a7014c05a50d1931e26041c289709d6b18742da8eb4a19f08542fc50cd8c4a432e2fc8215062943263a3875d0a55431e04782a51e094316105824e8caf01840ff8656a18703fc1ac82e8a183101420584ed206942fe1318dd2a17b0acc0e08ef2a177183431950b981fe42de0e380dca16b03fc859c1c901b93e7607d8f9ca163346c01e8d4ca15f012c04047b58f6a1e52856ce4b0c2142ae2a0855aa153424c06e90a7812a0c52425d0a7105e0e1c42550a787120e0c41d50a58822103c67550a38e7a1dfa7fccff907754286226863aa13f03dc6785007a00e0f02369c5a90da5427601a8411013d426e02a812ea1330af417450979e8a116a84ac7610f59424e04b82c301b93e2e082810919b53aee75d86709da7017c76946af836e3e2c3578182a1230164018508f84020a14138508d8a9617e2845c0ab053941ee220856b077934b6222907a9a5734b424b8d2a9ddb06c477681368ebf14a43ae875f0e761e64241847f07aa178430850898b5a421e18c908584da0c3a841c5df0c614206192830ea0ff13ec05981aaa0fb103c294489b9c7e18c2445c53f0aad) (ReplayFast.packedGroup 6 0x15e60358e1b086a03b40ba80671aca15e468f852702a21f822bcc06b00d2375c0338d6501a2030c0fd834f032215e26abc79d0c2d1f163af83d707b60f747124465837e149425884a70fda1f6c30b87970e76120423284631dea142c3ac86a28ebf114c01080170f8a1d7a62dc06900ca325c0788c7498b31c1c1a2475f98b21d7c6ab8c5a86b70d6c3154c5b80ca316a62cc75f00ca0f6c1ec8c5e8ebf01ac032875f18b13bc6244862a9d9f1a3c39b845c8ebf1d7c2294ebd80d6019c2fb84a48faf1bd4179445380ca114c75e87d719593af622983db1de1114e0358e0300ca01ac2298caa9ac303ac12b82a71a6b1c7c769866f000601c2695c205047132be7d480708d830ab43604c6784a63f623f2c1bd1d9d1ed65d3862a8a671ed4784453184a245a222bc025002e181c30283b0841334ac10480651a6a115c6688caf07a605d43f28cbe88af082422b8d2b1a6a358403285310a66319c1e98ebd02ea2e843154ebd8042005c75e80651981384e01080170c0e04ba633cd2b00ca082422b8c671959365e0c783109ac301941ec83d5197a1d7c6564d359a56115c104806500d632ac633c17518cd34ae104806b1a5605d422987d71c05114e03583db08a534ae104845718cf129c6334d1f9b2a0f6c6cb47e5891a319a3afc48d0ebd1f162468175025d1d7e0ba8c6688af08243af8831110a115c3f2887f0b26182c30887970dda1cec68f83d70f8a34d42568851090217bc177880e9a3f1d7c22b87e510fe20c44428593041201946958d528fcb115c3af82090fca20c444280651a56347c6a9ccc107a6334a695c88507a201948c68d1f19611f961e8806b004a005c1ed87e51a5612348bd47c582ea463a22bc20908ae354c41883d100d601942638175195635843e24d539aa61d7c256918e9aa708242458607106201ac0328cab02ea384a22bc2091aa620c41e8806b00ca463422b4d53906208241e8918d0f8935462f182ee84130824035806518b331646a883e51aa5347e2c98d1e841308241ed8d56a31f1f8403787f6a3173e447a04d1f8b3221fc627d17110f508260328c4f18b5081e10482070be11d7e0328525033e347c3af8c5aa3031c543898e751de6002477a475f8a4a20c468f83d100d601943af8ba7195605d4263848b1c2740fc185475f9a3e067c3af83d1106201948c68e1291330f5465e475f9a3e019465883d100ca347c0cf8069192620c4012801707aa15bc654848d076245c444c875f10b138f63e48e3d0fd93e0e2a28562994f329c64d4e13997a0f546694665811a19926bbc2b31d9d347e6bb8d1f033e384c3f2c7e507a220c48c68e851e670f5c7124e8580d638ba3f2c06b07a220c403383e307ba3e0c8c681751aca05448b887e49c2735dc68f819f07a2384c74283e31e663e0e418806b231a05d461a8d95098e122c7584f3387c60f44418806b00ce46340ba8d6502a21fb42c987e69d0b0f440358c3d00ce35ac4188175098e122c7588d9b02a21f9c3f68e85227d384e0cf83d707ba384c7124eb1a07e356a709cd771a3e0f44418918c9aef067c6ab8d769b6f1bb41794d77833e01ac6a847e58fda16643f24d5b81a2030c8c04d378362336269ac3d1106201ac263848d1a5734ac1f183d71c0934ae6fc83dd1c01347e0cf87c50faf0f7470647c580d6380a0cfc06b00ca34dc0cf84579956114e1f28e04833f1f141f08d3707a220c4035806708a6052c22b819f231a35940a88d94833f20c406880c303f6067c1ae8eb1098d15e6709879b1aed115e69b87c508a6019c3eb857902960f444188457098d1f5e0a981511a5515e603580671ab6053c69a44578c0e03440618f8288a71f1469b845508ae114c2bc83e500d601a403380170046377c6b58d5302f604146cd81350d3639d433e86751e823b046db8df3046209fc14c878b1a3d15e61f083e51a6e11541e8883100d61fb43eb86170f2e1e743ca87670ee638fc2bc8f330fc9418e23484f720c53cce70e83a3098d15e62bc87e71e6616cc2e087f30c1218c22bcc60b0a7e15e42ac82530f913cce03580690b1614f42aa44538f8a0f841f28d3708a6115422b883102ea1fb43eb86170f2e1e543cf873b1c7e1d8429587c3023601ac034806700b6120c3ed860709ee12346b28dd719423aa43f98ccb8c8a18aa650c2b31dd91f1622a8d3700ca01ac66387c508a6115c8c5814b02ea05ec62c8c7b00ca01ac0338c63036204140348c9501aa034476982b5055a0acc6658ca1196618e429184c9061a3ccc63647c580ca01ac5d380d501a2024404687c5198631b426f9192a31701ac69b806500d232540338c6308a6115c06880c3231631ec0fd834f196606f4159879b18da064c0c88c4918b2022c082865ea3170f44418806b1a6e0194263806718c6115466483df1972463462c814d0fda1f5c2cc83a30fc934de1e983db07b2114c22a83d1106203540688065004a005c69b8cb1175a33048c783ad098e052c8c591938a4646463228e54a31f0f641ed806510620f441e98cc1231a317c69b8ffb01aa034406184ad231e194c32281fb0a463a640a6918aa31f01941ec83db07a633042448bad0c55462e1ec83db00ca20c41e883d31982463462f8ffb175a34dc06880c323163a640bd84c71f0707ec27c8f82a31b05d424684c6a31706c426481051e66))) (q (q (ReplayFast.packedGroup 6 0x1d640cf84a70fc238f43cf87610a5d1d6611f845307a21d6429287c7098e1224888830a8f8f0f4422b8453004a005c30c84ab19851d66104814d047e1f842588209029a08fc3f083d103620dfc082834f004a005c3f684a707621f6c77a86a30eb230d43e38e9b087e142c3cb84631acd30d630591710fcd1f1e11f8209029a1fb425387db0f8606c40cf837f020a0d3c03580691d361e5c3ce87950e761c7471f85790fe63a7431885b308820adc2c48ed30fce03a42b583e88af301ac0338517094a14c6230847c86bb18c47208e9a833f08241ae814d033e03c40d88578883f07fc298435d869e0f6c1e88453083e3a6422b8025002e0d743e38ef107591f1e22b8e54883f107c1a783d907b60f4422b845300ca1f1c62681f91869107e1a7823f08a6107c253848907a2115c75887c787b63a62211c65306150d761ae8d5a86b70d6c185441f87a2115c1ed80250136108c00b83ad083e1f1c74c85391c891f1e1e884c70c3218aa211c3d1004a005c1d684fb004a005c21483ac847f0d3c1048453047e108c625817b00d201943e38c5b18ea067c032806902f631d40d8814b0af11f1e259834f0412114c11f842318960f64219817b0296041402d84b91d3206c4078819f1dea1f1c442869d19423b4c35c82a703ce19a430b4c95a12a14ba625c17b029604140348065199a325c63e843906da06c477a86a30e320f0c2b78cd28847108c1e88025002e312c25683ac9897108c11f845302f6052c104810500ca10342108c4b1a0631f40d88c949a07082401e823f08a605ec0a580e71d3206c40cf8fbc989708fc1a7806518960f646264c959f1a1ed2624c5f509491a5e11885648caf13ec215457983ca06c40828f188847354c11fc34f07ba0f6c104845302f6052c034823f0af2108c6f2865701d20f6c01b81051b463eca32bc69707a20f5c1ed8d6507ba37d414c8c4888470f6c1ee84231a4e03a401b80170046325434d867d1f0e0272211c3dd07b600dc08280690cae37942118dba8caf03a41ed80691a12462c681457987b645da211c1ff04a6022c0708f410cde1a6477086571dea0ee405d8242847f0d3c22983dd07b605ec0a58d9d069e0f741ed8209020a0f4411f8489084604d40128017075a103401b869b0cfa15e4693423f89f608fa6b3c73b08f908fe1a783d707b601a46ec81b101d2082401b810501aa016c01284ef0806387c048843906da04d4769869b0d46196c38c823f0785359622b8c36998739541d647058ec21c12657c40d07591f9635c81e48847009400b84231ac91a560828ef48d2306d40f244db837e3bd21a7c4db00d60d3c70283e51c050d3e10484db0d2205ec34a806b00d232bc0a781050f861f941a78d5b0a6a330c1f28ddd1be238b476081bf1e85330e0a7806b00d2016c6ef8e2f1be638c415380ed1d8206fc7e947e5995e01ac0348cc31bbe38bc6f98e17054e03b412b87e4998701ac03483e522f237746f88e15054e03ac3f24caf80d6019c657475f89f21d7a34ac6951985358e6b183e107c638ba6b1ce1b07ca3872661c3591ab614dc1ac8f9f1ab530d67f48d5a8d2b0f44035845718691a4626d806b0d22366c03583e51b311a4626d806b00ce1a4434a81b1195f359c1f28d6a8d2b136c104815300d601a403386951bba359c6f88697820a365234ac4db0412054c074806b00d20f940cf81e50d7219cc34a8ec11bbd1a560358df28d23136c0748209006e01ac08d80d300d2019c6eb819f0d22309c6e58d63198606c465784f51ffa36c480a8f148d23375c0cf84db07ca0f84104815301d200dc08d83d101a6030c0358025002e37e408281b10d220d340f286b905d21a5483f812308f60eb470e419f8a4a067a348c4db1bae0f9474282091bf204140a980e9006e046c069806b1e360d047c8847b09f2048c0d586910d2e3c5434c86751fe23d046da4f9187a2082426d8dd707c20f946fc81051e360d0408d80d3018601ac01280171c3a0eb483f82e89d0b01ac0348dde9bf301ac0338d6a9baf136c104806b00ce359c0828dd706823c6a6ebc11b00ce01ac6b3810502a603a401b83d101a6030c012801705d241fc71783e322f2386c03883ad0ce211ec7da4d959f223b026b2c4890759331e27684289987136c1048153023601ac03380651c0605fc0cf87e0994b18a40d54c35986a0f8c61e4c95820a04d2636c4f520a5318e0358017004640046064c4981a6030c1ad82e889b701ac03282091956136c63d8c49198a1494032806b00ce318c0d88105029a3bd434e86b901e20792624c06500d6019c63182091956136c63d81b1020a053477a869d0d72331407881e5033f149c0cf47b5807a15e6071809e89b701ac032806718c604143da8cc51ab60d04032806b00ce318c1a78cb3037a01a464a8359194a0a9c09c86a10df60c8431680f309b6197c3cd808b18da064c62444db80ca01ac5d380d501a210d42188cc71986148c26d85788f6b019403585390a6e1ed23afc469091d08263af82091aa701ac0328d4f197233141ef8cc89a9f22646a94d1f80d601a42c3489987b222623e2c4fb091d082610483e307c21f147424caf82a232ba2bcd0531d61119614380a084131f143af820900d637e46a78c351c360f942bc84651fda3652232c06b1bf2386c21a8d4f02ea019c6b2815108c9) (ReplayFast.packedGroup 6 0x3ec48ed51e1823e44d430a51db9f7a3a6c30591351702047c2c1892b0bee41823c1c4fb20e618041fa91d50f063ec45a14783a37a0fd43c1901709f641cc1fa91d323162dc28e9c46323a547563008fb1170d47468ef82792072180413683f523aa476c8e88fb1165947463048601016609b41fa8fb1154e472c74d82190f2e1e847de82a10dda1c1c2f782cd05de47441a551dfa37a407a8edc60107ea3ec45b051d589f641cc30083f51f622d7a8e7d033237a13ec05991a104f240e4839881307ea473c8ea8b4f169a2d0427d91db23162ce28edc50123b6412c89581810bde06a40d3811b03ae0bbc37991dd8ec214aa8edc7490f323c242cd8992a3ab46f481c918b23a947660c09012a3ab118c27d80b307ea47548eb86092381475e0598b851f7a185c2cd89b4a3ab118c27d907307ea2de45c791d38a0244ac3a487470e7a1d74295847f23a3075c08d907ea39f13ec05991a104f240e48398813165e2d745b48b670c12471c8e551cd8616301a8e5ce9b0f2e3ef437691c98bde0bb28e3c22313391e0e23180b309f60fd43bf87830e7a1d3480981810352046c240837f1c2107a60f480dca0bb29d4541905d14d9468689e8fdf229e0c3420591a10352069c016801f238b07bc097481384f240e440951c19d361e5c39d874708fe404c08d8181035140e627d86050c5602cc81f86511c220e5c81c91bf81aa102a44fc89f14a946ee19c86409f7b13ec7de503989f602641cb83a7081600c406480d9031606a40d3812503f53ef63cb873b2071204e05984fb04da0fd47de85ff237646fc7d8881314ee41cc53a86092382470c8c58a66a387118c27d91970e921cf481c51c187ea16cc2248e5d14ce465c280874d0f7e18c28dfc813237a0fd444f918b8ca2173a44fc4fb23160dfc44f481387ea09b42ff8813013246f43228fdf229e3d7c2ea51bd8892102c1b88e10a37729847d88a5c9bbb1d043b645d99bba17642ed85b12373451426b4ddd8f4e3fec3a28ddca36f0df41b88560a36b08541068562a36718248d8d01b232d46be1ce912e9f673a6c3cb86ed0e763eca8d6c5ef08fd447688e8616a3572e3c5b3861d2339411e8239196a0bb41748cb51a98f32185a8d3c7970c2d469622491a3a2aa102a8d0c40b004a424a8cfd06d090146767289196a33709442bb51999b6e1e5a8cbc46322554656018919388ea17e28c7c4a5027a131a74bc4631d2e404a8c5ca6114d62a048bdc46322563a5e74b847ca2f30bec252517788ea051c252516da0ce1e5a8b0c4750231455e5bc850116cd453e19e913c9eef166c7bb51498e8a1d6a8a1c01f04694506328853aa27b191431f505d8a8241743a5512d8586452242dc60310b5444606b81faa1bf08342b247bd8f021ef431950bd873a0fca85cce9305dd42562fd85ff14ad417e0e180dca03f0b8c3e15009874e10b27fec21905e53bb602f8eec9ff7187c82f4ff58c3a1d8c7f9c7971e11201e02d88069fdb407c89f4fe98c1239327ecc38721553f4e16285d29f970fc40bf4fbd94a229547dac5fd1f61204e409881d1f63187c7d84fb388fe17bc1774fb18a82417a7d0c61d1f23182480e4f8d9e1e185a7c3c61d0c3e2a0278cc0ed1f411ade07186b69db306e476c423f8b1a08fa778c0ed22d9352e6a591609d830e148964eb981e60b6a758c06121790c8e157832290b311047f944658126216201fc03f08c922661ee88989d3306ec8ab4e878c0e44f2742c0e71f61399e15e90b88d5f04243574e598ca2175a722c0e71f9538f615782708f4b03c43d247a381de1e8a3c7c0350f1d38c62778ff49c5b13ac6ca4579839e15e2708c4fb113d37e632990de8267017c099478b81c21e2a6b5c6491ad537d63229140808f011c8a74df38c8618f26f8cdd9016a007400f827d01b610126efc5730cb137762f584d69bb3031c064827d005e10126ebc61d0c4221da6dac225051d36c608d82f29b4707e48994d95831e1fb26b6c4970b0535ae197863c8d971d9c3654d658056006c11a4d5b801a0eea122d0090489354e76680729a9f0d6429a4659a0121962693c44f03aa18e42914d099c1638442d48dea9a070e248554cc387b6358a632c5450b05316e18a82931cfd312e1c4838712dd30d65a483891645216603280f51ccd205e0ff82b304811fce503838913e51fb623584e28fcf17e41ba87db8a9a00c23e3c6091d7218c23e1c6530ba91d661088e868e3b01141ef8553071d15e622384df0a4514d607f8c6d03f5114e15d824e87d30aa40798e58869f1c4c1dd423f8c1614fc8a18610841313ec0d5405b80b6082403380651ff63192104c34f00b6019c1ed8d6c80b70d3c10483d707b60f7402d8e2484130d3c02d80651a9d081e27c848e833f118c23e405b833e0f44229834f041201943ac805b029e081c63e848907a2115c2538eb0840f009400b83b122e201a40328207047e15bc64b423f90b2047c40b420780ca334a02dc05b0956016c3ac819f06fe08fc03580670fb612c43f0883109fa1294230847d0e761d74297405b847e1f0c3ac819f07a20dfc1048105069e009400b87ed0bf61f1c1d884c70fb630d474d87970f3a1e5439d871d0af21fcc30e91710fce0ee42c983e9006e016c0df81bd0a65016e02d8ef50d36196c035806900ce37946ce82070a6a118425247c7847e)) (q (ReplayFast.packedGroup 6 0x39e41fa922723b604745078e8924e6451c2c685b30b062dda08ec4630c3e17fc8a38fb50cc21e9c15887990e7a1d1489f847f09a2404c08e84ff0a0616fc0c186ad0f09476e231861f0bfe13ec33087a70e7a1d1423f90130236047c0c091db0349489e32991d9a4de101a8e7cb6b16c2281411291ff0b3626828e1c65307ea29dc5328a830a82118c8e18a4b1d12473c91f874aa39f29940128e7907ea404c0c0866b062a0c4413687590652424c80b84490efe162c3cc9246a3870e24920873f08f946c6138903307ea473c8ec91c30c3e17fc91e91b124e9470e1fa85ff247a280c93a8225238547668ec861f0bfe489c8ce8a6ca44f187c2ff91b32362299a7decfbd1ff5476630f85ff1f22298a8e7c3f5239e476430f85ff243e3ef48ea521f8c3e17fc3d3920b0e8a177c8098ffb030209b418a51d98c3e17fc5b58b61140a199e1128666a3a7178c17651cf8c3e17fc53b8a6523633ed47dec7a704da1d148ec4271a06609c432982e32426477c20345b98f0644a2138c61f0bfe40cc1fa82711f7a16e48d891cf15662dc45ab84630f06451c3d391290e8a0b3493884d0a39f187c2ff903307ea1e0c059829f043246748e1c61f15561e9c3bd8e9ea36318243c180b3053e08648e545b984fe0fd491e91b116e216e458d51b184fe187c2ff91b1233a16e458a51b18bfe2d7c8738b1e9f7b09c481983f51f7a46c453191d314d946c6304903307ea1e0c059829f043246c48e18a672216254a8d8ca5d12a2442e2a0910a9f7b0fd47de8a75149249ec5314fbd9f7a299c521927b14b53ef63048fbd0a8246c45208389243e166c4a84fbd8c1246c452e42718c3e17fc81983f51f7a09c43c1922722522b0c5b582cd0cc21d8c3d38e930e021d1492991cea44f1e0c059829f043217fc30f866684e3187c2ff83f5080e10bc1388b87165219843b492271a0549ee231927a84e309c493e927f823e3eca138c27f0c3e17fc7da8661228e3a4c3cc82b1227e16fc3c28eeb04e2080471d527d8c3e2d84590892b08c643741c184b715ed3ef681983f514ee2994541846324f6292c059895d0b363ef293dc38908fa1cfc3b587290f02340c20e90170432026c136829ea4f31a5c915840aa4ef060418952758c3e17fc5b8919d16bd49ce11291fea4e318bc71c526f8892173a8ecd1d9062943e61369016a11f43e424146818eee1c5a2dcc3890c3e17fc8a387911f6216e43b587291a06107420b8227211e039c340526da1020c94183926b8eb20bf2934c223128d499e30f92388523150411285ab20ee0a4244bc1d7112d3c063058f00a09b159c2b183a720993a7e30086230e0e1bd417685ed1ff616ac13685b3061e174c18c8e9e90271c1c2d585b310261752932ca59169e27ec5a28b51044a0a443b7876b0dea1e7471d5263a20e0bca930c59b1319497e304920aa4bb166c4cb4f259e4a175a798cf310bad496e0ef8c948a6314c45414f1d8e0e3c72298cf870c0a17fc51e87ad0cc21d043cc8eab14fa15142b085f906fe14c292cc605073a10b42b085670bee014411b50dd8bfe437292bd07317050a462a090ab06fe10b42e785d7013616cc16685ab20b20a428e2c0a9034e47140d4525585e60bbc2f785e30902154c308525383ae0d2a928c5ff249f16647fa524d950616d453d524ba442451a924c5992271491e89f8a7ca48b17f4921c58d0c2549062a0923f8f0248842d5523d8c121874905523b859a174a91cc3890bfe1eb43308fb10e561da420e82851a051f5e3eb8622a46f28749188a16a46b1e443c09230a467192c2e74697805e007c34b522b81b6032491552318a8616d42d5522f864a0c42916c2251a0548ae17492128d2f0df41b88696a453019c2525227844626da911c76d0ede1bd43a0922305e148963cb877d0b5616cc31d513f8b1a44fa7d9d1351f65488e2f78480a44316cc2e7521f8aaa392c784521d894a0bec2c44ff3a0ce3fca90dc5b5228d48661be854ea42f026489385610ace0df41178030a42b0864176521388921752760c4551d81484637986f50e82188c2f38480a41f0e2411f520d867218fa905c6012039482653992078b362562902c377088a1012901c18109a9480619b830ea3ff187c2a08e710aad451e30f8541228d422e7af908b01b947ee2cf8593134d36566ca91faa333466474d51fd824e00c28fdc0b304f2009405884f71c2247e604c8371091a00c40c581a8a3ef17ec7fd853d0ac102c627b83a5016210b28fac5e11d3945362cc914ca3e714ac74186109b2b13dc6ca503d89ee0e9481e51f18bf617f453a51ef8c8618fa8f6c05b1089210e02d8842904b016c41251eb80b620fa8f4c277004a3f7c31f840b067a0dec1be83710bf242a431480ab0859479e06d840a8e0b1c141a551e38e8e413a7decfbd0c2d478656091c31561476e0f8892aa3a3046c17751cf816613ec83f81a70236060417791bf8bde135a8dec39d1c2146868f08932804b00948df464d8c061932409c2cd06951e0e819881304f202cc27d826d07ea40e48d091bd239e47443c191db23c6479c8f4918b166947a630480b309f60fd42808e9b0f2e1e7c3a38761209614ac0c081d7034d479e30091e584da3ec28f1c60901660fd427d91c188c6470230ac11f0c29476e30083f523b63ec45a251db816639e41fa84630c02) (ReplayFast.packedGroup 6 0xfd41a38651127215041488aa5154618241aa8ead153e39542fa85f31d361e5c3be90170b5609b42d9830f22f2162a148c93920660d1c328810b0f7e009404c83f50f0a2d448ec84f322820a445a485cf08921714816429189e619442da923105221dfc4fc8769095e384456d837f0b1e44da3c2c9390a8240cc1a3865107ea0d54279914103ae1e143048e9b0f2e1e843be88128f0b0d1c328903302160d5427983f520ca49921a3c10b0f7e40cc49c8347154a48f455143478a823be4300861f1cf20fd41a38b3116a22cec2808acb1ff6451c3d68b4904da16cc3a6904b22560604230921d062d0d1e84283f516ee1504300861f1ff6451c330826d05621e641a38b3d24c23c221a3c6010f5a1d341a3850120961e4c27fc18109af0c6418943478c021eb43a687630e0219847498569203a17841a384d109fe16fa1a3c7870df21e1435685e10bc6134426b82ef1e9205741a35085966618242a0908b06fe421486fd0ad226d422e70889f1044a3934842c59b131524e608589390f7d3fb616692529df30fd4203840908920dec49c85cf0c4a3be45988b5116761404565908d16913be6312908d16ef180430f8b771f222d2a5bbc61f0c16490a49cc61f168a497c5a147bf8f7e24e4328920c92731efc328810b16ee24e45284b77a0661efc3288b7709e64504937912c9d5b48c42c68fec96ef042c52c9033212a39e41fa8407081211241be921b0b06294a3dfc10b14ae40cc1fa8b770c8a37d45298ead0f7e2942756c543244a44fa5bbd033021629345278e7907ea29642808b771df209c434b8ead08153be673c83f5080e3ab62248c651596294a5bbc10b149e40cc5268a590a02295c30490950c3e0fd452886351f621eb418c826d0e9a480c18b4acba4623b148ed47bfa4f21efc28449398c0a485a44bc387227244643b645b9844a088c49c410ba066042c2dc86db8f7e43cc36d802508160dc48dd85c90c8a18fc8a7874f21511efe3229033004a02647ef913d229e0cec8f4908a8e9f13ec75646db8c8a48aa2dcc10b206614267ef84068a0f39c489b410ba066491c08541f387120e1c565410b8b72487c2dc9033021647da08ec11f08fd042e819811d0b72194436d874f08c619441fa87bf14fe22848998da303ae07cc55f8931023e11fc39c87430e8a1c1c35486f509a20d2c1a3815502b60bbc28485070636042c77c47bf87ea182491e846314e613d474d91c10f2e02cc39d9115148d1d3e32886db14c22d745b38609226607cc48c811f1d361e5c37691c705e51b6e5b48a81171e44cc0f991a08b73047481985b90e9e181434b84091caa39e43a786970812102c2248c6501b60fd43138653112e1b6c2318b7716f22e248cb85010c1a1d243a6873d0f7e3a7418c830f08fa09f41bf90398a92437a5bbc60916ee2ac42e982cd1d360fd43cb87a10e8e1c1c8098345171706048284b7787ea46ca575ca790b2a256236dca0114c226745b3860915523a6c3d087070f2e1b6c10f82d323960d1404d8319210a0a2244bc3f516d22a045c78b8b1582182c7d98e9b02361e5c3d087470e0e404c0c081a5112e0c423a7c3f5207246748e9928115d61d3c5bc4aeb8c1218545bb8b6f1242494425b8aea96ef18245bb51d38c3a17fc7c88b66a33b31645c250398bfe495c62c861d20721d3c7c88b78a0734a0c5304c598bfe2da45408a1b171e199e31086668f071bd48e9474f8bfe46cc8d545b9a0661e0c2dc827123b116e63c19033023a47642dc82e31c221d3c8eb4783a06640e43c1489fa36e10223c1c653206604741fa925724fa4674708874fa0660dc41fa811d113e02cc01280990b721e0c166829f0432359402c80311d020c3c0c08319239647848098c590e9d472e5b38609239549f6819811d07ea495c8ce91d796d22e3c23191d6a33b0fd493e92812506467491e8b78a33b49f430e919ca50748f45b3528194c229fc8d98a6aa4fb2da4593862124f7118c93ac38921b9495e3138b5d170a495c8d98b6e823b0474938d033248d492e2249232a48f192c3018e552483192c8ec521f8c0a31b290bc4f50c5547de328921f06a904768fb811d0ca240cc90b921f89e6450489680db0192484c0fc82e8a25b009404c8e5d03260c548968310a42f0474328903323b147de08e865120660d54832c0b324de39721aac65123b10476819811d0c0a419434b840906aa42f627d903e86ab39e434b840b089231941aa83f50c3e17fc85e91f7242e48d45ba52178c3e46762ff919ca3ef187c91a8b62a17b0fd491e85ff0a623ef48cb850123661d3453d87bf23b53ef630f923514d114c630f923514bd0d5634b840b2456189c73c84490812319430f85ff07ea0d542988b6b171a150c7de453187ea487c30f8b650c16482a1aac605150614c41ce90bd23ee10b42b385d306aa4212832d0650239476e2da860d0c6140e601282712071473e1c191b188c64372832c2712066009481cc409005e00b41be921720dd09c681990390f0602cc116829e823b17fc8198e7907ea09c48d8811d20ca49d48e791db202648fe0c0922ea3b7187c72851cf8ca617fc5019267228e2c542d985b51d12160c5b151c38712419a832c6090c3e17fc80e4b77a32e14043a687bf20ca173a281c2211c99047632985ff07ea470c8e7811d24962e1a08ec6530bfe)))) (q (q (q (ReplayFast.packedGroup 6 0x1f063e08632a37f13e42fb85490a8e47f42474565a42a15928d8ce7f0acd45e60c0826d0bb13ff608d8ffca27b16b484390baa253164c7fa51198a8a3a1a889c1d5062143363028e5489af187c3d387450f221e04280904b225606042f585e10b6218d413684d68e074744247428d8dba1c0c1a2834b0632075c18781ab04da026c1464d958c02365285cc61d0c422da2346c6010cc21e4474986df05e20a3c04d868ca0c7046c0eb81a49d3f0ce41884e4d86720c3a6dbc621236136563b18701069536262a2856498ff0dc42044acb8c8618ea4a0c11b0ccf42e42ee85e9221d14c672687970bda3622242c5e318fd0096085860709e245e401285308523140431a4025a2f2083c0858485128200945308a7f14e647c431087630f2e12a451c85991d563fd453c8df51501009608584f70c0e332c01240b186320a42012c6670166042c8bc80b109ee009430384691c2247e413c8e6d053d199e4a0820f021645e4300848515962e3c5b48b850cce286a565c6071caa180424283f50c3a11a491e8b6716f21e9c3a291d7209606048664941a2f2042c1d18e1120c51efe6db87b8841f49c410744858c96181c72a4355844a088c4a0434785761742107c10b0c0e13c48bc8347080e3f7c8bc834708120dec107810b0c0e0fd41aa8a6314da2a0c2808acb211a29ea1aad179041e0d1c204837106fa0dec00f802f0216181c1fa835509f2123c2b0848504da42343008fb51ff61a5e2a18b7e890b08d4889829e86ab45e41a3820f021610241bd802f0d2e101c06d827d0c0e0fd41aa90810c0e423430f86010f221e0488c9237044a3a7a1aad08d06a90d1e085860709ee332c1079179090a298c536810b09ee009473c860707ea2a0c2808347016218ac6ca80b32252384414f85cd23f2082c565858914f50d1e107848514da45e45318a830a02042c30f83f5159629ec3df846122561d343d6834723e11efe30391c723ad121608584850c0e4642242c10b0f7e44f42428e10a27b1efc8bc913ca29b39c4855513d821602cc05884f7004a181c6ca829f1c2239b48fc47bf8216083c8bc84690c0213dc30f860707ea475c8a691c706aa150433087910f4e3ed43c0874504da48dc1878315044a0c640c0913d237e2d8c3df8b6a86ab2d7c5c38b7106aa2dfa8e3c54d0bf1453627b83a32396123c2169113832e0c5283cc22504462512741ce83208119a6037815a841f45e4107853188120df4743810a841f042c30391910216476429882790166083c14f4531a2f24764017840b0892042c6a8866923ba39e41fa9113229a14c41bf839b20f2471c2fd924f146d14c61fa914d005e102c22484f70bf639e421691df08c247042984fbd8eb20c3a298c61f1f7a14c4728912aa3bf0fd4247819723ca0c528a6ca2b14de3ed4136830f063212b425488e5229a28f2889c02b09ee17ec30f83f5222618248318a5d14ce14043d386350e8a0c6482581810621444e2fd80250c3e026453b834724b229f451e8763222541e62a092310b1a41e28e0c5f72381418e27b83a3239610b418a819720c54766085917909ee00948ec80b1016647e421651d9821645e48ebc4f7004a02643f3818b23ae11bc05783a50859475e27b8099207a00c41b8842d032e123a3f3c31506220b0c13e4669a2f2042c3f38668a29f194c6d147e79aa21f9a85cc5fb2171354630384f7207d13c627890528cd345e433487e70215274e22a85288fcf10241b8837b09f23542334c10b0c0e46443f38551021619a405880b31b2a4762334c6690a82187c27b91d70bf6178c30489d3044a11a48a746698bf6187c1fa91471f6a16cc13685fb061e0c64334493f844a24fa3f3c10b0c0e46443f351dd8c0e194472a51b3a3660c4a8ecc29f046a083e1078e868fcf45e408587e70c12475e30f919c9aa3187c6a851d383be47723f3c4f70bf6009430f86070132474c330879908d212a46a8903d15ee10848fc8eab00561f9c5c051d389ee187c1d184691aa1472e34b91e70a11471e2a691c18496162a8d9c26d1ff5184e2fd86129aa317ec3308e93091e046c6a8920aa33318248cc51a19e163a6a8cec5fb203945e6716810aa29f198489ece930ed20bc480c855aa27308844ae512d8b32393288ccabd0c3e48d456151158bf63e4285cd20b0cc2178c85c415583be0552845c21f1345421693190aaa0cb178c88e50398442254a816d23d1c76185c112859913c140661bf811b091d405e25689289df32df49188b749d5b016402a848e96ef406444fc5010e921eec825827197163aa2085c89f1026042c1388a55169a48f45a789398c8a483244fd033021609c4597840906e20df41bd862114aa227c2b08b40913f227c36d8b4c913f18043308799227e2d1c6fa8785a47a2d3a138c78504e2204e301864b1ca91efe2da92311d8a42ea3c3c601168a49cc4fd4785a066101c92582708db7180c2fc4509a07209f2138c2710db640cc8ef87850892102c0178509064e0b1418747858ca6173a36dc2712066489a284c27d210109c613890330db61422334d23b1c710a46334861084e30a4490f903302161efc148889f07ea0d1c1388b3116a22cec5a483558a022b2a1a3ce790a8a31942b08449072e102a138c601247a187c08590331cf209c434b840b089231945a5860b20390a4608590331cf2) (ReplayFast.packedGroup 6 0x3a4c86e837f247a242c2f1860b16ca15142b2490ba172482a3c2c20d24291426716923d16562cca1c9c2370a120e4c3c28b2b1216118c31086010f5a36dc3a0874d06fe11fc08f91b10302439472184b71265242e23186210c021eb46db87410e9a0dfc23f811f236206044854b7b860a415a485d0e5096e242a3c2cb2b0f092c760c08e9e960f13f431f47858c4218043d6874d0f0a118c942923d1639248675a85b50a8642223c2cb7b0c12185425b892087272cac1c98e2d0f0a180431087ad0e9a0fdc58381812376390a583c601062a09b490585df1ff50e4e1c98e2d0c022c1c5868b2b8c0a492a584c1df06952c1e31087a71c7e2c2430485010c6a476c18c8b07225e0e846b38f82872738b4310860116061eb43d386610e9a1dec7498393167a3a7c726818104da2caa1c9ce2d16720fdc429885124622cdc8978f8307420e4c10c922b1d0206048e48e42a09f118c1c18455251a067c1fb873b24b2413a895c50123c644aa948c46307ee4a361c1845508fa105c92bc7290e7d46ee2f0920a9e1f0dfc2b34eab86fe44ba395cb4d1616477c5a84509846e142471691e7212a1cac74f8e4d030246ec27e9257251a298c7878eaaa51b479c940ce5124d5495e51f8a2f149a295492b8a4e8e5738b428482370e564a0484a928ca32f0fdc8cb528da3ce1eb43b1874d0f2e4a1c7558a62a50f4a1c8c6cdb703020dfc8d84eab948228c41c18eab21ba463452f5287a1ca404c52583f715014a065218a3324f3296c8a4c3831b6d1cae7168a3f14b228bc5268a55149e0fdc280845525064522284c2370e5614225a5c11f11fd14267169281242e18042848e9f1c9a06043d6874d0ec22d2c8dd84fd24d62c544e98ae4a4d7118c26951bba3760b149354b4b963649845ab8e4316f114267169281242e1804284922f24f2060418292870f5a1d043a69289162a2b9448d83831a65142671692810c024a1c5a58759251a1f9c00e802f04f60eb4284528f834a06a407b80b4a51b485c3d6874d03020c349448b1515562b9422a925b12364a2e0a183029697180490b87ad0e9a0c54187818106324a2458a8ae516960e0c876846121b94a26872901316520fdc5c752878c02485c3d6874d1c5a2c6c9308b5716f24a1672192838302294a940d2170c022cc493ecb3b169a2c2c1fb917989ae2d4474f91791c9949e6840875924ef0c9417e527188c6390a935c50904fa499600e802f07591cae302872b249747f49258e4ca4c7188430f8b54a4970ce4322920d0c7a48a6746849f0bf12cae5978b0316562ce41fb85d8a31b1184876472ba31a0dfc39590b90c0240748dac5e121b943b630290ec8e5738b48c6837f2172180411b923d161a2ccc56e8b3d169e1eb422a83f70e5542e630f90b8a31b18042b38219205340a437a82ed0bd2178c80e50e588c64392804d0090b2616544b851658a3640ca11bc237223b13ec6654e3b88fa1d0c3a086f50f3e38ea804cad70b3e2642597c6210c3e2cba75ec4fb015e40226b3cf29061d2d2e3008b6b16ce3ad45b14237846e13ec302903e95f70f342c54237846e294e5298e7f0ac5294e2a487e6885711c427390710352397c0d34237846e0e5c04a818b09f60e9c0c7818924522bec2158e2d236a0e74302830b22ca0c3c18c8335046239b40118b4b0b66294a5a5c17b231a124c925820895f7413475e856294a70dfc30282190abe08c473684610926161c57d909514a62a0c53d8eb514fd294e5298d670c1229f63058a7c94a729545298eb514b12bee3008afb242e43745a88b4d1d6a2d2257dcb4b1ace178c304860b15f626c42cf911c9697498c304860b1695498e74d87950f4238fc3838633154a265c4fd925f85a60d126b3ce9b1ace1e5a914c0950af2148c06a80db089e41342148f150ba510ae11b8397074e02541ce922924be10aa930cb5708c62cea914ce2d021608dc1ce84fb1c5a131c24a8429032e064c023817ea2cb0bd47de442b831602548ee9165245248aa11bd1b109f638b411b8579084908de0c5809509f61814085842b015e15842b385f71d7a08da3e8c05b0fa1492e054907108a203728dad1b52495493e011821704f60372925d24b245500a604a80290fcd46fe08584249c5b46fc71684f91996493a716c4f908d638b40c784e7088e479292fc6051f0645c4736922aa4b32a042808a60a49f13e4302903f237e0ea41cc8469095a3a1c7f091dd0fce48ac0c480d5249d495e1fb84552291494e2238449159546fe27c8ccb237d479e310861f14c14526294914909a946fe8f384f9095a181481f8fe10ac213e4234848f025a049c2a48547237e39cc928c0d1249f148c75e4b7787ee2dda925c0d304f9491e52d8a431c8629aa90dd21b0622071c0d24f8d8bf63e32921c4f9199548de04a809706251cae39584169fc3030406581fb1fc148ae018922783161f9a912c095012606a290ec549042d1bbe30086eea43706940d480f703f5485e310861f16cd40a63d09028a42b0ae413e5203858a18f28fec3391f7a0c0a8fcd1bb067247de1878e8d0bf13b260918ec903c947a63d387451c85332e3028ccaa3cf11ac0c791dd0fcd47961d191e186e210128efc3f709ad477630285490bf14766256891aa27b150c2da913ca3af09b493b51d183ea0d8a8e5d26b21011c0e23085ef0e05)) (q (ReplayFast.packedGroup 6 0x2de45ab8a0d130e2c6a3f9d287215517262e48e9123a203720f9c1f3046e1fcc4da87f303e608dc4098b1725622d4c25a914915d126d62558b348fe707cc3f992b110262c644da84ab167126d6931927b16a91fce40991b103e608dc3f989a98c9643fa3f9c9a913fa27943f98db713e526a62fe861f0f221dac4d489b5130e290c11290ab070e12d456349b594b648b458749a99606293c11284b521560e1456949878c3e48e24c1c2252071250e7de82fc927f00ac9134209815e0822463c18f219507ce93681f290db08942ae484b844624fa2edc86d1d39157693489c889af4acc762863683e74a8411b92b12172204c0f984d70aba176c42588c714e6284430087a70e8a4af413689a9043e0b4c72448c7a3be17fc300929e9097140452291d70972241a2edcb21170a29dc30084b515ee4a445298b45095a24aa2aecb1114ba180425a8adf08aa12e495444d7956e2aec54a8aa723be180451241f390264a8495890b90bfa260c0f987a70f221d143b585db118e477c25a84d7109627744a18385044616742ae484b896a14044c384ab1095261e25a85fd239249ac0c092b92525212e56c83851326167442544d7a17228e426b929c918f17f43d387450c461b844638a4713d64af44c3826d1399231e28089b51376475c46349b58bfa14043c8876b0ec61d7432584b521fe26d41129273215612e4294911b07be077c47849b58bfa3a045168463257d176e2fe92a1256242e440987910ed6273c2ed8a81143612d457f8385109616744da45dba542204c4c192b10bfa42e43c8876b139e176c32584b521fe278494889fa8bb7260c9508813256217f485c87910ed6273c1fb92670c9612d487f85db15ba08941c290aa939f292c59389ef044a192c25a90ab21fe2b3c1c38b0c83e74a849588813130617f485c89cf0a021d8c3ae81f323be12d44e98a8a83e7192c25a90ff03e62a3a4e7c64b096a43fc0f98aa4939b0894169828a933b192c30dc3090c35260e2fe881325424ac485c89cd1306267425a89d914a612e4464499da5624a8485c8813130617f43c8876b139e298411284b515c60e142ae859d1339273e95892a12172204c4e689830c9612d487f84b90bfa42e43c8876b2376340c112904e93072c4c4f18a41096a2b142fe92730b3a260a4e6c5fd14462a4455489cf044a12d43c88a890ed61ca468189cca57f0e1c86e523987ee48e295ec501061e0c5418c81810c6a4aee2f084d2a3af18048954d9594a224440ef8d94a10714042ff876323ae1ee484152b986123abc3ac8314a35b047c33086ef0e7a46b28ebc5010ec61e9c3dc87450ef618dc87285ad0632475a95bc11f0fad4ad61bf855a9137226c295468d844a1a323dec7bd256715042d652af8c0218d42f186ee851f089414792af22094ac60c7860308e2432e86587e68a0f187c28352af8dc21dba956c129015e06a2955c22111554aa648b8b5d0c3e496a500c6210c3e2802953c6210c3e2d72952c05324553e5e0358f96a54712046ee9136a543180c8c6529f8956294294eca4714aa115492d929b895a23824e6c455070a105c85583f5044a27344e790f789f2063c87b529787ee105a0f9d29703e636da94bd297150a4a661c38db6a52f4a441fb926713954a560c7921aa52723f478e897aa5130fdc1c4819f1d2e1cfc0c0878121f20c52943c7450ec94a162fe91fe9ce3187c2ff8e711a05477600e802b23b941ae835874aa507013c097527d8c3e1eb2720ce9b1c8218ca6b6c5451ad949e62d984fd159549662fd8fa09e3b077c78e8622a48f111c203522988e617e2905c3f506fe10928f1c74509a544ae0ef911aa09f413c5199279149d413e85c91e30bb7103426b8a55145e29641fb8e8108aa176c89544d7a09e135c51c51e3949a28c451185ff08aa496c25c88d889af0fdc2ff846309ae4a3451e51dd825e4a3a8e4c38308aa3a8e751819e9c5b44bc7168f82918f12e446351bb95a22434529c45524b508de11b8a53236313bc83951ab87064372831d1270ac138b602c905b23ba08c2529ca53046d11fe23f90632235359e17a830e94a738b483984fb14a646ac014818b22e2359c87651aba0e613ec7169233096a206482d86db0a8e3a348b1830f1a4e0bdc252441d850a1072787c2191e1d4636321833923fa393490692291be541f62d992329acf1514897856320b6449c1e4820b0b0d08de6b382369df31d8c3dc86309d6b0cac1884eab8c3a187c5c74d67831e294a595c44708090e4e27e9032846f38b41c99095046e298c302924b12433e8453242379c5a0e4c4908a57046e29248f3909514fe0fdc3d6874d1acd248659589209acf46348094921846e0e4c71690951242359c71682370726425474091e70f5a1d349434e81947e477c52c4d679f422a02490ce2d149e118c8f387ad0e9a4a0c9234509823e44021c9c237072614245958e2d1662485c5b38b6b0c0224825b2c4b7123524863d3877b12422d8c87684611d564372485c14323f9159650c831106323a742f1856505d9142659585088acb087c4d945098a12180490b87ad1b6e0dfc3d3877b0e9a15944859289030246c2485cb1b07ee44bc77c45659b6e485c3d6876116f22e3c59291ab0a0241f2284ce2d242e180493e439387261424302924b0c0242e42b285e12039159630090b90cc2) (ReplayFast.packedGroup 6 0x1e9c3c887b90ef61dac89e90ab16ea0e1c8408aed04da1d642d683c90b661622194c1f302ba2834536822516f205545be81590bfa3aac559832916ae26d48ff87630c461e9c3c88e7109f61ee437087450ef61dac89e90ab06fe0e1c1c5877504da0c540c0901307ea1092194c1f302ba2834536822516f2056436f8e71163505760f9815902aa0fe40ae89c703e628741948a03245e060487287490e7a14244678325060a250a194c1f3100a07c60c783151cfe1f9c3ac818f062a08540178311065213bc81984710a32139c927866b080905761fc815903e617f40aa8eab09ae07c40ae8b670f4e1d1491f90e482bb07cc0f88eab046e1504840826d0eb20d8442a815c86c348bc0c0908104da0c94531905d21ca0fdc3a58a490f0216b42d9924d217a0c0c2f9849b0b15057611285fd0f221dac855838b07020e1c3d3877b0e8a188c37a86e10a823ec42d68db5051616dc072809f0cf61a0c35587090e6e0fec22d850121ca14b40ae82f283e317f47558a8316d6089431186610dc21cf4284893503e24204192830504da0d84166828a89af063c18a87590fce39fc277802909ae47740f881a71be23dfa26bc18f062a0854188832909de19ac927840109ce17d485e43f982b207cc2fe81551d560fe426b8a1d138e28644028a0323be1e9c330908313da1d1439e85b30b6a13ec8728509142e06044678311062a39fc3f392ad127e0cdc3ac8215238a162c1e6924e89af07cc2fe81551d5605643d387450c461bd43b187b907f2135c5c78a7f16ce140487281810ac9135e2fe81f302aa3aac0ac87a70ef61d143b187b907f2135c89e88550d1a2c5459188cba106439495e85b303021d642c282150fcd1a360f9815902aa0fe426b88550bfa3aac3d3877b0ec61ee489e87910ed61d1431186e10e021a340c090e514c62aac112927321560e1c1c58ae50eea09b418783191d4a2d923bac225139a36d414585a501ca027c33e87748d1b07cc0aa815907f2135c49f80291d560c5473f87e70eb21a3242ac5fd23be1cae738822514c51a362a085fd0f4e1dec18a826d0b5a16cc3b187b906220c6410a801d227a13ec8e28337249e1cac28086350bc61a3457d924c8e572bec5b144d78bfa3aac3c8876b0f4e1d1431186e115062b0c5b58225130e42ac594837f09f6135c0c0926b09fa46fa26bc31504da27344db43f983e617f40c784ef062a0fe41368a191f620fd47bf43f983e6055475585fd0c461b840c7831504da0fe453f8abf139a26ca1fcc18f062a1f9c10a801d0eb209b4188831903e617f40aa8eab02b2198439e84ef046e0fe436f9033251e13f408d84d70b6616d439583890c6a1784240472b8b0a2c8a36fc029127e063c18883150fce007410a87591cfe13bc8e2833722a2493a1fcc18f150608948ea8e7107ea2ca4238900a85ab140448d41598bfa07cc0aa8eab046e2cec4fc8b4d02b2295c1129081245e09b43ac818f16621cac93986230466265437090bd05160964601415983e62d3459d815516a217f47558aa314ae0b54598850124fa05643a691d712264af40a18759061a0c0a16ac1f302aa3aac5a8818f02b32d342fe87630f4e1ee43bd83150fce44f41368759042a2d2478392b282ab055411b815911962cd45338b6f0c3e17ec8b28b5308c60ce474f8e4d12160604136891f0dbe177c30a41598b92232c11b815502b2459416a8a731f66047c485892685ab4a9c2fd87a70ef60ce474f91fd1c9a250c0c082f904da40742ef85e10c1616b436f85b316b61904251858882b327d45a0861f153a215c42a85fb24fa19843b186a70ec21e643809165165a3a7c8fe8e4d030204c413685d907ee0fe448589111b2a077c92d8ea505aa0b4429581590c2e07041f28684919705540f98237168608dc0f98a751706187c2ff87ad0e8245945af8509121624a2438c2d3135505564e1887122ca055493185fd13d627043d687630cc21d043cb8e9324aa047c48588ca93d745940aa887124c617f43b18797140244fc4f54a018bfa2a3a4f5c9dd14d1270e0aa8b390a8227cc4388a4f044a0ce47598f01166d21c68b2815524c607cc5ab9261067207cc5bc85410bfa3a7c726818104da1b7e93e87a70e9a1dec26989eb0b5905568b286df02aa21c419c8a0113863ecc08f8a5f121623224e1c9bf138a118c74f8e4d030209b45208797227e3acc4e14a5f8bfa40a43b18db70aa6469a43ac0f308b521c636f81550bfa0ce454791650bfa479c3d6874d10e217f48f387630f2e44fc7598a5e82ab0ce40f99165242e1b7c2fe81550f5a1d34438c6450c7e13f4554831082ab07cc8b292170bfa298c4388aab0ec6242c8fe86a5123604c408f815490e3459443a88711d6a19244f149dd8c8a2772554c18124d52a463b58d5693ef406c93546dfa2ca27dc36f45c9a1e6147c19586490c7a3ad40c4809522ea17224fbcb2f0bfa0ce454887630f2e44fc75989f695232cbc2fe8e4d04da1e9c3bd8a8b0b664acc52a8a8f844a40a2545c6450c79273e4e7861694831d1c3be84d3256627ae27e85b30c811b7e8b28b2f03e627e45a68b310dbe295a4f1d0f3031218f428f85c88dbf08942fe86610f221da436f90ab06fe39348bc826d07ea0fdc6da8b0b0136195a4f0c58d0b3626924c1c9531306442a4eec5c10b9d273e7259104936b))) (q (q (ReplayFast.packedGroup 6 0x12cc2578adb0ca2295c138809b015e02a4097828d0b3a2652146c22510be441414787650ed209b471f877b051a0c3c900913d059a0cd48548b490b8617521b0c4b102a900a60aa80290a2e12bc258884302b90cee0c4911284e3399410784471cb908de0148155031e1f9c747802301ba10042888e3083e70cf40c4831083bb0e1c566415d8c8e13d4818863a82b30cec901830e82ab057411b815503e62dc42fd81dd1f422dca0aac23702ba05640aa843d16ba13e430381f3170612b44938271170a18242808e9b207e1e7c8e98ab684e30d840aac23703e605740ac8b8302aa2d045c2860909ae2d74231827087f7194c1b1415983ba05640ae823707f509c6280827087f7187c2fd8f910bf629dc50a9029043e26b20eec36102a905660ae81f3046e07745c38a750c020564303888f1126187c49f843d16be477c3b18791163e1ee43c0913d08d211fc5bf41dd846e05740f9888f11260fec32481dc87f708dc0ae81f314ea18040ac86070c3e2ae480b84a915ea294c8c88b1e86cb18247bb893c8657194c748836483e316ac8a284d483bb0cac4f18eb482bb140c27c81f102ba10f41fd926303ba282a1fdc66b0a0610f40f8815d09f2181c01485fd08d2157430485b713fa1ffc34685ef2196060435e89e5095240f44ed912907f6282235ec61f23d11a36234868c8b6f16dc0f8455d8a0605742ae8361141d1a3634684a913b51a362cc90df2032443a2aec5030cd615040f8815d044a15743464485890a155a346c36109522bba335c1f102ba07cc50685b78c3e140c27c81dc8a3b152c3ed450382ba07c40ac8155247a17f45478a0e88ff40f4233d08d238e00c221ec60708d6231a0f8c15d14d605744e081f1087a18244c1443d887a05741b08a6e887b05740aa8a6e83e305740f98a6c83b30bb40c085ef09a505760ec81f1247a0572194c7370d7909c61388e9a83bb11a423f415d82ba0764281862103e217f40ee86611d261e64254902c83bb0d840ae41d98a0607c411b85b7087a14040ec88e1095a482452a8f0908c609c20ecc5010c12206c40f851d0f2a1e7c3cc82711c7e1d8444f84671d5218c4295852908620adc0ee81d90d1e1c9437e83288a3b482478442718f2e1e543a38e3f04e2134a21ec51d0b6e057421e8a808b6f147428181f10b6e19ac2808653126e166c91087c68cd714740ae89c9087b181c234843c8b6f16dc28e850303e219ac30482d11aa22ddc4a6466b8b6e15040f8836112ba08842cd85648b6f147428181f102ba182428082d1245e16dc4a742d18a820b4228ec5030c4207c42fe8f910a3a11a425686070a0618842fe8361145623943b181df0e023d6c1a58319059a47dc2e945b7830227da2b2ca910aad14b630384f9207d14760f8851d02b9140e0f885fd0a06181c23490cb031e0d8485c8f910a0611a430390cb031e0d840f8852d1d0e14f4502822509522b9c2aed12d0b324192296c4690c0e432c0c785fd12420d8630383608a0707c40aa815d09ae48f4281451d8bfa3e82281c5fd1241135e49f818f08e240cc27783110fce139c28e8519066a0074011802f080a471485443fba11a471c91541f183e608dc0ac860709f207c4264862108d2135c21e9081245e08cc3ac8189219e09f406d82b90a46468c281850107f611fc4a282231b4a36b412c8dbc88ff17f423f43fb94fe271c4ad822107f636e2281c62102b213e40f985fd1506287423fc22508fe198226bc15908d212b40f8862109f2181c0f980290bfa432c0c0818909ae140428186610f5a3a4c3a692bd09a61d64867830d0bde0c0c13e8067018e1c0c17781fb06ea046c95281aa8a0714043108a292256238a26bc60709ae181c2fe866108fe08949258a1c89af492c541447f8ed23a4c17982ed023617b495a848e87f70fdc6a88a4883e305640f985fd07f607c45318a0316ce08944cf84a915ca16748ff443d865647dc7e143fb82b213e430381f30bfa0fec30e84692196063c5318a0316ce2aac8ec822503be10f408d848f06fe453221ed08505e61bc4379876b0d4e12a4882815b07c62b921fdc15903e612b418581590c0e07cc23490cb1286063c19c8b6a87171d641814361a3fa11a424c91f886530ff4207823f0b7905760ac85fb02aa05741b0838b21720c941948b691502198439e850923960c14499432987f60ca42ae89ce87f717ec1fd92732272273a1fdc5fb0b3642e44d08463251226243d38db709f60fe63a2837f07010e2e0ae81f1805207c21b0c15902aa08dc5a78a5924ba1e1a168c59b0a0505760ac85fb02aa07cc0ae90b905a231643d3874506c2118c52f8db725120dfc52584fb070346fc21284fd07ea13421b0ca0514022992194c59b128d0b462fd89fb169e296492e927282bb05642fd815502ba076e50d8a8f150105760ac815502ba063c18a826d09de17ec30f86611f621cf41fa84e71c62118427e847e82bb063c18a826d06220c64552886513f6218c5a78a590c3e17ec9398fb50f4e3d6c71c858d0ef607840ed82d1087a4aca0acc15903e608dc0aa8eab170e2dc45a185ff170649f43b187a70e9a1ee43bd913d16fe05744658b5e82bb24fc447818f09de0c4418a87e7003a00bc8198471222614642739093238a10120acc32903e605745068a6d044a2de42a0815516fa05642fe8eab0ec6) (ReplayFast.packedGroup 6 0x3fdc0e780dc81ab223c08580d509f20e8c216412b88de17e206ac9c301aa3e0c116810b225e0ea41cc854514061814636812b1a3e058a095c4f9244a04ac7f040d594061814636810b09f2270c50c893f01aa159c2b08219045e17dc2a38163091e47b440388430236466206ac9c3127e28643028c6d0216280c1cc83a901aa058c01088c682c713e423781630061035608583a90732270c49f860518da280c44782e505be05b425680d101aa016c8c1830b03f647944178d8f19fa10446c8493f8a9208b42b1416d94322aa42378337127e42a2085c9c314fa18140b6810b225d29f60b6912f13863e0c11783ad20b618148464987818e44420b6c16d0c0a31b426348058356069c088909a8857189c2eb416d82da223c27d842d13861814085c39718da13ec3c3810b1cd615e4215416d900a2a440b689c3111e29f4546829c82db270c116822f0c0a280c4478fe502da063c4c3829d21b62a3a4c3ca190c0a31b462d85610316151c4c34a91900a270c447829f21b6158c2b38547075a04a40d48a8f861a4a2a402c9c3100a2a44117822d0ac213d42778547151e28644c34aa98062062c1884a91900a159a547c5f7143b062c5204805943a189c40285d714fb43547574805900a29f2546d0db1d5d29f64e1888f075a08bc14f90db1d5e28763028a53143a159c4e1822d045e2864302905b028613d427785f9130e05d40c5811894a7151c9144a41824a1a2a50ec9c3111e18141ba83ad045e04a414f90db143928ae527819f14b52876945817b061a068a50dcc5d18f2318462a4a19812a025c18a441788aa4a3420b85e71dcd27ae04c89ea82db069c0b681a8941f030406682e88acb0bf4945830a831b06342b24a0d88e217e2272cf8109c9282606d8a089417035c76b47ff8ffe3f12504c0c905d1280e3028c6d13ed27ee0208e8493f300ac80649f782aa24f6171893c93df01642b049eb86e200c24f2c5fb1fe9278e77a89db80121c7a447c88f0c0a40fc0d089db1bf2270a4edc88f0c0a40fc0cd8311139b0d3449ec6530bad232e1bd8402911f232c2b3893d053208b4028888f09f2232c89780930ac217dc2a3848f024e231a49ec0511279270e30281da9377180484a49b5858e093a4abc2cb0b95253622583ce830f061c0d281c50231223e4ab8051111e24f646582310a921582447c60518da25342a4893d015a02cc049888f128e00c48f68807247a210a463ce730062034c463488f8166253449e8549015a232c897809312ae0a642eb8627130610242fb8987231e223c2e949879ce649440184983a2c6174a4abc8cb0acd251e2778946929b232c2b0494788f206344a38b2b09cd251e277868d09c610140c68e72927b232c2a385609197181463688cb02aa3e0c05382970532174c2e285c3062a0c3c0c491712151232e3028c6d02aa24f41cc8053119608b414b82990ba60c54187818b066a39cc2e548cb814e181449e839918da014c04985630bee152449f894705360c3c16f8fcf049e232c1804947852a09dc463493f89f239cc0b1c127031604640d28163243524f63028c6d02aa014c05983ad0c0a0dd23dfc7bf0c6524de01b80728eeb1dd46438dab1b4124ce1ec83e51955249e2488e6c911f223c22781cf12430634291490b892a17e2465c4ad06151ffe06380c90b951dd63ff8774918f172c2e9489f8592093a449c6091c81223e2278f8101ae172a1aec60906b9218e0308d6090bf15242b14855875a20162a385628fff09741288c928fe712b483847db996237bc12b8dd28c931924559459392ae164c4a547878166445a384d061098d192638486488eeb370c6d58ca28e57015c097472582921292384caab0a022aca381c1130bf11b8606480d903f51b7e0bd81aa83d307bc0f445118a22370c12d8ca28d1b13bc270466b8fee165443f4649952e2aac55191c9151916de05381a68acb11e4271455d8c223c2453e451184b2098c649450f814e0a721ffce651cba0ffc7354503870e141a21ec26d0879135e0c784e6805300a430381da88ff1fcc721443d87ea16c21fcca17044a29ea1c0c30b06010a362a085aa83b731b40aa402987f200a414684d72172076c1b2c5fd1f210a361fc802906ca135c1468381251210f44dd923d13dd10f60aa84d70702187c21e4381940a48f44df428d80520d942fe8155051a118c944927d1b6e1d341bf838714020e042578a2c8703055427a8380851b00a41fc84d70c3e17f47c8854114ca08942b28599051a2b9a1b2c54107f200a423f89fb06ca26f223fc0290bfa2a3c2fe8fa114b1107627e913287f305541dac3391f990e2e138815483b717f40ed41dd87120772147c5171be900a62fe815500520d84138828f242e0e2c5928b67071241b40cf438b80520d841478155095e0554138838b25124a64566438b94061cac58a428f80520d840aa89f916162d341388b3107ee150430f85fd095e2b6c1c287911ff61dac394841d215509c6287903280530d8401440af823e0ed2014c02902aa19546d1849921020c941c5402980523aac2fe815509ea135c057827116ce118c1fc42718052135c057815504e20a3c755843d89ea118c2fe83f98f4e0fe46db428f81362aac5018a63044a0a34572838721561dbc3709125133d0a362578154815f135c5a88aa3169a27e449f815509ea)) (q (ReplayFast.packedGroup 6 0xe4217806d005a006c30286250c0e0f4477880730cf21cdc22d840d07660fca778c44d0b9d2e96301830b17b104ee17182e500363b9c09d801b08af12dc041413b9752181c3028ba51ef2103400d84571de20b8c1728ee702762e540a581030042009c31285cf06662eac21a81bf1dea1a8c39b845b01ce02cc5c84ba59de20b8c172801b1dce04ec5ca805f0c0a35945cd814b02060084013802b0c4a09fc5d28045175a173c2a98333175606fc77a869b0cfa1afc7f78b91052a2e7c04782010cb608ac1b48255174e2c445ce4ef188ae0b8c1728ef1003604947734ef185c60b9476a8b9901e2006c773814b17561e9429387330d231aec3484ee79dbe367a76ac021004e18942fa8e6903a6073c08c4c3b9e2e116a503c2e507a2115c5038ed5187e30dc61d83dd1d3a2ea276bd0db21aa0a7a76aca19140e115c1e886290c0a189430382e505be173c61b83ab1a823b542144dc586160bfa503c457140e0f8c61f4a0788ae281c5d44d9f8c060c2c5d04d4b805e007c8784a0787a20b9404180870092011c31481790355115e1e8845707be0f845d68eb9185d115e1e88457008e281c6a08c3907ca2e926a0c0531b89281e50383d907ca2e9a22bc6250b9e0f4431486050c0e0b946a583ab1a8210a414f84570892367c7b14ed580d6113406e8d9f867600926a5c3d118720f945d28eb91849350631486050c0e0eac02c842919230dc41d84c8f80220eea643c7db1b66374c1298cb08fb71f6c12d8255190d1f6e6d082611925144628887da98ef352c63b8c80991b095412d8c8e98eb314c639cd7f04b631ca629c26104aa31d2272c52309ca0372628cc5318a2317c12b8d4898a3350412c8c50990732346488d9f19053b264a485b912cd3246646825f04c20954648470583be1c142954ec587b60f4c6604eb981fa05f40434eb581fa3a76026808289cb033c0658099012a1392747c2af1da5350612d82631a813a162fe91469d0300d42d38cfd0ef219e26b1c3dd1ac5367e12d826304c2367a73fc67f0e26219a737c6b10309399666f855319d5392e32285ce9c8705f476f4c85812e025419c8316990732146414e41891a0ec271ac713077935b62cd8d6c8c8f191c31d4e2d8a3618ea715c6051c55281e5d68c3f07b630f24e0c95314ce08844e0435586aa422c5034e2b853208ca714c5ed05d937e67a688669be310841d94de3837a1a526f0c0ed156d377e10688889bb7147c7ef4dc58c0a181c7c74db981b218947344daf91c608944944dad925a047c53d4dab8c5207a406e80f9035516be2e285d083e307c41fb85af0bd646e20f8c3f703e1369e92991b70809368e3038e6e9b2b433c13e4485844a12126c8c01d1f5535b61118484959735b45654333889e0cca290c5210c7d363e1c185991fe5232e23888ca994f13b42704c8d9b1e329c6464d8f9b1e095c1298dae9b1f369c12e8dc48c9b193418543518c320d4264dc25f04a2326a5aac0eb04c62d526b4c10503623b226b0d0ad2491355e2ff860111ad044e088811309c5354631481a49a3f15bc4f6493b8882377a1b5c03b06d6104c6b48cfc850b0a14209893a99fb038403a4ca3836603c43474ca18a0238fc3a292bb0c61176630f85d898f30e142aa4c6198c2378471485731c6931866308ddb0ad6378a630c56f0ada38aa4a2c9ab12b608944a24c5d843e088453a4c5b84c601e262cc03900e53156745824e989f111c26f915a96fb1324223915a96ef00d40394b5d80362d725b2c61d255d2d7601683ae96af05346734b55854a0b6a5a0c04b0ac208d2597c049025d2c8607d81fa93db40441de8239801a004c11c49d586e22caa298c443086e14a2242c5310bbe1212298c5310c2124ee4ea893a93d310c422d49d5964227b42ca859b0b3e27a44f389d5079215148978b2f1f052c8649d89a9096a2c82597c3a11df6161a590c9d50b2e16744f48e2d13cd0df62fb84e309ce0df45954b19888e100a589c4f7085919ae2a0876b0f0219ac2ab4b0785c60fea444c05913d5221628d8e30802b0dac02280148d1301743444163806e041c074818502c601ca440c40f0e3921fe0df869490f7025c16080dc90cf10e41b683ba90a30d5c31547ed837e04e2275c4eb0fd920e618c8b06901f03ac03a434b81e60d2a3fbc4ef25291f860a7814d190118563fb8615110a016c25a88388cd74acc10c826d053518568ba887b0cd601a403388890c2a13f48c385328c2b21ec43f860b00b620e4254885100ce01ac25b87e1094a11c44338615101d21ee43d859b189d21ee03580690b1245fc2d9888911023c243c4879706321df4034806b0b1216cc8b8887b061e09b495945cd8b9a0a82588c581113d198e0ff8663102d2c3e2198ef0961b0aac75c432383720c8a581c64502b1195e059865689af13bc26b446583aa119201fc0e5007d0636277818c95f718048f84aef8c8a40c23d7c2b70f5d2b660308ca0958f017c8c04ab787c200ec039413582a23bc41ed8e75026a00440018ff89567023476a4aab80963a9a548c5fd0ec52a3e0248080951b171c8174333857e42d2198c3330662037253ecf310b9d231e0268084911f014c42ac057034520be0a383008d1717142e943a3806204940c584750d150e662a383990ac1042e277810a82db21542b341638d5a19c2085c68d09ce) (q (ReplayFast.packedGroup 6 0xc2c0a581b1140e45ac62c422b85c6180c0c1830b02d205d40c3814b09820a5409e803917c62f5c5fb813301d208aa114c14b007209fc71e86d50ce608a2115ce750cea08a6503807283c7023c74741878306180c171817b0615060e26086b3098204f40c185250452052c5fc81e301d230ac5f281b10166079477b818683c7019c0c186290452052c2608295027a01743128c2117f208040748c2b0a76074c092842f089e112c6188c2703c60f6c3378c588453181c01384c125060b8c5fc8ba5027a35440c185250c52189429d81cf09322f940d8822900b61454092422982a603a47d48c588307130409e80270c06181c1718bf901d2060c9418ba502a6131c1e88c2b18b208a433c86990e6e08ac3d28c2c845712640998be4845300e4396866f01d2180c30384c707a201cc3d28151185a12645f24183827a1b7c0c141e38562023c13f86d10e3e09cc0d681b50b52049461684471851061e302860718b22adc1e883ab1849060e0a58bf901d204f4260829518420804049803905ca0b3413f80710cde19c433c86d10d561afc39b822b0452061c567811b032e2fbc71e81af03c60d1438086ed05de04340c14acf8072052c5fc80e900e219e439b806d02fe019c6a881cb176e2b3c6124bb78c0a189430383ab07a230ac3d28e691859061e2068acf184a061c6148c2b0862116c1e883db1a82309a567c553185d1e3e50380768dbf098461744c1940e04f401c860305c609fc260814b061630140708c2f04c23aec67e44c1940e0b8c13f84c10f1e3012260ca0704fe13043c78175177d1306503862904fe1b7c3c78bbe827b281c5dd80ed159e13041498d4b0c0a43a409e82df05c62f24602814b178a2edc5e18ab70cf21cdc22d842f086a10cc5e58c6321692ede5e486250b9e2b3c260860500b208d41058bbd177618a430382931a960ecc214802305c630140a580ed21d204f417282df08922f347ba81251cce096c5db81ad1aee2f025e2c6050c0e10345e28bc780b20eca5e2c40d029603b45e1840f156e2f1c3378bc5179f11242024bc59dba2f3c90284371f7e2f125e4cbbb159e13041498d4b0c0a43a409e802705ca0b7c171827f181e2f2420a8beb17ff180c5ff4bc981da180c30390e10f16052c341830b21362f22607c0ed0c0a180c303805907661034870878b02961a0c185872b17932e9439b814f08b62f942178f749777281c5678bbb17913016301830b177d2eee171827f17752ffe1858c2497fb180c1858c289777180c3c7814b061630aa260cacf05c609fc5dd8a0709812fae0a5878e9773180c8e64acf827a1ace14a81930629139e31285ce830f014c3028607030d058e0128450827b0b7c171813d01d203845f98f15177104f65038163004e181430382df05c609fc09e8c11186e2ffc78a829300b239bc5e48d4b1ade438209ec163004e0b8c13f813d09ce1acc5fe8ef117851ace1498d4b0c0a180c30382e304fe01641d9840d0d662ee456790e08d67181402c82350416008c149802705c639bc30286071a960ecc206862904fe069c3c78bbd0d661cc4339807904b62f32359c7a508b62f2c21781cf0249139e5dd84c19df61e3a09ec1630c0a181c14c8c0b00a604f40c3c3711be104f60b182991816014c14a8c05011e0b8c5f98efb00ba009c31486050c0e17d416f8c0f086235940398003006e2f4c395819701662fac2738ed9075604f41d981af181213041b781870d661a3c0c282b1099a305c6938c12830f303438c87371ea21e942b48c13049e349c0c34d65886219bc33c8edd0e6e1e9422d8c13081a125c09e8c0d1ea230542b4856f049e300a0b1c2df05c609fc1bf803b1aca3c0414c8c1107c23bec03986730cf21cc40b189e9181d058e17182991df6304401387370f4a304c22381631c22101a0b1c4c909be058c5f54efb8c063bea0b1c1af0c0e01cc0b1866f17a61aac027812f030a04240af8bde9e0309fc17182df1aca00ec1bf80270c5210b47808bc917760f841498e6f1a9601cc33c87370f4a2f2c783844f13d22f1c20184df034d27a620789e89e0f2f3c21b8b2b08b6103c5e34f01804e0b8c13f8a070076180c7788c111fde19fc33980731df7052c8e64ef18f1e39be303814b02a6426c5d24d658076180c5f98bff1e2a0f845dc8fef0cfe19cc0398acf82960c2c5fc493b8c5e2b3a0c3cc15182e303460182b504b624ea09ec6050c0e00747b9413b856a096c7b041258c0a0b947af8f63012643aa013c60305c604f401381250615009e09e813b004e03a40708bf9033a2efa013c021004e061c7af813d022204ec3028d65180e00e431482e505c609fc7378efb034d39be016801b024a10bc3028607033a07ec5df8525013a30ac341873708be0f441f083b11849061e06c813d021e2f940888bef036e18146b28c0702760174081802d0036008401386290bea0bfc0ea8e67185a138c5f7808d0c52181430381a7052a02cc61083b3080608046128c29002a1334737413d8042009c31485f505ca0b7c09e818701b904f6780813b05c6180c09e830b0c0a35946038c2b01da00b400d86071de20ec461290d9185d3c0609d82e30c0604f41858ba50c52053c5f2811503523bee14a83149dab2c442e7413d827a17d43148186827b04f42fa8021004e3d7c31282e51daa3d9c2e74ef18276) (ReplayFast.packedGroup 6 0x1d541c7840d027a2cac2048cf309923daa2d0c0ff1ee905de02282d919ca03f40bb804d1d3a3f2c76f417799d60da436a4045808a339c0bb8ced19ea398c66f85a119e105de07d8ce702ee0fbc043478f99c21e3c6728cf504b2011667a80fb02f2021c7ce8cf107de337c0228cec8f1f33d407d8179010e33c41f78a4519d90116022878e8cbf0f441f183cf06de33aa160ca190ade15b46768f9919ed092667b843701e615a4151849b19b2017c0de800f19c20b0467190c70eae16fc3178520801f06f402f87b71de6197c361800f04911ede004800b0f6d2ec60d881b3175f336417d8ce897573b3479a4ba9886a3d1a5d3c56d19e9278e398872d0d3a278a5d2c06501fa03725d1c08f055e3bca5cfcce705f233825cec37521212e5e6738b9185f23362586c3bd20f615a42b78cf719c2227c00e8ede960b03cc1e9873113d12b3e75c8ce691030f4c675804d07a21a7c04247778ade33d238ec21104160a7a2d1cbb30426060a26ec1c70a6901161b4885908660eec2a9804506d21c4438688810e3a33bc20684dc8b43098412f8c41148a339226ec7190cf21c5c3bb8859156e31042d08a450892339426e85a2956f03b403a44dd8ad633dc2b78ce1059201a438c86790e262864219806301e63ffc26e8c4101f603740d681c71de60aa467446818d020ef2522ce6119d605e47bd8cdf0b42019450c833306d2216421983bb0e221c34440802519dd16867308ceb06d205e442c8cf705b215ac83d8ce50e2e3dec3bb8e650b42183c7938ce6940f03cc22f485987b60f4c620878f9cc233aa26ec569011a336c0488cef011e338c5d982d919ee0b1422485cb080e191426e862a8dcb0be467346df88820f0236ac56b19d639941ea907b0d031a042d146d185ea339a35fc08f1a551ace16c8cf4884b1094398469f82fa339a0dcc56d04b21b0436486fd0d3e16a40dc8cee8d3f3edc2d2c441088633b4290c49719e51456047808d08af338c1868cda827715b422b813a837333c416c8ced1cf206e428a8ce8837307040dc8cf309be336a28accf105b233b428a8cdb036e06ec251ccd9094633ca28ac4df19e606fc66c84c185ee339a22bc00100163b2a1f4c09108623d8216cc2ab01e610cc03183d908ae1304586826304b2097c6208ce719c2337c73182f519ba33a40d982d920f60d9c006836d07d21a146778527081a2cac67942d988ae1304586825f19be098c6208ce71cc6337412c8ce105ea33a40d980f305560b6413f843300c61c4c779808f0eb2338a260c4c104c6096412f8c4119ce338466f8e6305ea33741a18ce8898315ac1ec82ab01e610cc0318bb1176a13041de87170e261ddc3ab87310b46169442c85bf08be2a443d387b90ef64084779831d0a0a3aa2260c2ab01e615ac1ec843300c600341e087170e261ddc3ab87311de616942df845f063a14143c944578ad60f6421986e7084b1c4c1e04273893233ca0b2c08702ca339a114c645151a175203fc07f0b020b24226833f0b95061e0b585ca8307124c2fc417f81d21b920b8c4b7061505ae322852082c313ec212413d827a35542098cf0827b10542078cee80ff1604164844d00fe19142e5407f8592160422685210b95009e171813d00fe009c6cf8b9902f604f45d0802785c608a4013807f0c52181430382e317f22f640b08c0702f239847c48c0517fe30bc615842d0aa610545828907023e29120b0cf7b009608ac0b08300804f01fc013860705ca05c4597816b17f1049633f869d026501fe0eb813d05c609fc0c1807f030e367c5ca812502fe2e4c17a900502662e8c5c8869b052a0a647758b9f09822e6a092c2e3027a061c6cf814b00fe2e545d4818300d2189417282df02ea0bfc09284571dae093c139802f085e12dc1e7445784963b52092c07f05c604f40c38d9f02ea0bfc0a58b951752060c03482e5174e10cc13981831dae01a431281250b9d09ce0d880f101260a540cb8b9f172e023c0848ee51da61a7415886b9175e07947e085271755061e0138607030e0b8c0eb813d0c520b947868272824b170c19b812484e7115c773407f827a0b94171807f04e513061008e3c845718147b84183827a0b8c0c18b9d0452306a0c1c18304560b8c09e82738286367a115c18305ca01fe03f81d70c52059c7c481aa8453180c1144183830604f430182e304fe0c04185822b172a2e448028175172508ae1718603060208a60be830a830f05cc597418383ae060c18086250606173c09e8299030e180c171830b029601ac14a844d024a07341148b95173e2eb45cb82550d3d08a67e38d50830f2e6c1f780468307281c14c8295027a180c17183010616052c0c1818704aa05f45cd418782fa2e545cf8ba9174e06c415680f10866347a0c1cbad18462fa461f8c3d1f8e023c15681b101e210cc5ed81051da504f60c380e903060b8c301822905ee0bd4185814b09820a5409e8a0718b219bc34c8ee10456319c05d82531d8604dc5f1422b97c204cc3d98bd5032e2fb20c3c18305c6180c11482f5030e0c2c0a584c1052a04f401c8bf717ea094c7618ee10cde1e3a114c18705c6180c0c1830b029604f401c816902ea08a45fd8bd117ba06f40828ef51cea19d45038c0104c201da114c22b0306180c171830b02d209cc5f380e9027a0804114427381d204f417186030306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33b4678807f19c2036406283cf1a5a007c1b7837919de109c0408091214a052c0a08cd915b233a40e681d519b613a467984cd1589032e2b4817d19da33c403f8ce100c206b406c80cb02760f3c696836f19de02448528684819701fc67082b3047a032a09dc56902fa33b403f8ce1035a036406b83eb19ea33ac12d813b007633dc344808d19b607340c3417d80fe33840be8cd903a233a415981ad0396336c0468cf1038a337407881d319e601841238c4107b62ea2123c17d19b20abc0b38246862f0f4c7df42af99e205f466c81cb19b602340d6807f19c201840e28cdd01e2074467482b303a633cc1e88ba8848f0314043417d99e2091c66e80f1086601fc6708061035a031409a8c41055e33a40e68cdb011a0c5c1908ab31de61c4c1e083d102f90c8618b8cf1048e33741578ce903aa33cc293843301e201fc67082a719ca0c841e8870f07810c86678824719ba10cc0788135159e310218bc07f0eee3382157ccf1048e337421980f100fe33841598777001d091e678843300fe33843c781c3038e310466d8ce901da1e6a0bec14b010d04fe15980cb99d204fc0658ecd00f104fe0e381d119ba054466c413b84b60ad409d40eb81de03ac084ccdd008a3102065c1ad03a207341578cd880ff1b94084807f19ee032c0628cf502fa33b42b58317027d05f603f80d70b46093c36a857f19ca339c67b82ab008a337406581ad17660bd467485f906861e8c37186f7064218bc24e8cf2827f33d40228cdd00fe33dc66c813f0daa339407787ab02ef1b44674413f80fe33dc06580c5003a082c76f817d02ee33c2084c07f19ee3364620824702120c8a03fccd90196031406b807f049e04fc588856919da0c5c620815119ba339c0e181c9038e3e2c6798ce9077e1fb218bccf502963b7c043804b009a0f446758e6506d233c4219868080ff031400e807f0d3e3b7a03fc317188233640a8807e877f1a6c3518eeb0e320efc0fe820b0422337c6718e3d04fe0a048618ce4877f093c588856919da33d421f83dd07810c8e66e81c719d2072467981c319b6032c06b8317049e04fc2b48cf71dca1a843ab87ae862f33740e381c304220c5a157cf8b1de904266208151066e0422065cb9701ae0abc62080cb048e05440378cf719ba16fc0e181c9041643147c58cf3162215a467687ed087e0c8a157c2af018a092c0988cf50daa339412f8ce719be012c72142af818a035c862824f19be007476f8cf504be339c67283050e3a0ba2065ccf5035a2ecc1df8cf319ce0be417a8cd919d2032c66e81c319b63e2c772869b0d421ab437d8e99030a3d2467784c9234a33da09fc0d7049e33d45888ced0ad206b4062813f055e31041ee83bf19e610fc3728cd9148a0f021dfc1d303aa072466c80cb19b90abe67a8edf1f5e012c6c48e65117104fe06b813f19b233d41278569035a04dc3518e750e3219d434f8c4107ba01dc00383be80ff31040d6820b19be00e42df807f19d2071c0e881cd19ba33647c580e91ea501fe108831900fe33740e1831680ff084467182af0632310410585bf011e337c01c805d035a03a475f807f19e633d40e980cb19b101fe21f807f19d916fe66f826119e90c8e35187190781091e67a8ce70b4a091c67083231721091e2b6825b056a06b41238cd9038a3374074813b07ba110e24d8cec848f0ad40a88cdd0392071c6798ce9048e1b2437e87ae8647054466e805f064603b46784323838e33a415b81c919e618bc22181c319b602340d68f6d0d1e1be437e85bf0ad2436c1918ce28f5706b415b8441158e3bb4047800d19c60f0c160c56921b5042667a80cb988203a40658cf702120b041308cdf21aa2edc2b48ced07ba2ed467981cf19b61ecc3518e750e3219d403980070f1a33c2160cc4101d206b41608cdf00722eac03842c1819633dc62080e9176e33b41ee8bb500f233cc33781cf0d321ecc66d4109988203a467481ad19ca0aa41a182631f4a3bba065cc4101d233a40d682c10212336c0e78cf30c5e032c5dd8ce481973104074810919b6073c6798443058206b406880cb00ba2ecc3d5826119be082c5da90d519da15fc2fc8117173a33ac79f90d713b619ba3d5cce919e618bc22185b301d206b477787570f5e15a432090d50ffa1eac66f4bbb81d20d0c1318f7d06412ede06b858121892ed6074843f026a33c2084c2c118821694084808d035a3b42160c2b7066e33a20dcc06b1432037484982c7057a338c6708ce5011e081416080eb037245a23dbc2b504b610bc22584450b7e33cc6788cef07ca03b41f4850508bd078e076868882d301b4031843301da078c33786731dba3b845da816919b2091467082f521b633a43db8ce2848b0f7412d856f0489078e1ed80ed0296316c03c8c5919ca096c66f8ce104160be40f18cd8976b10cc62085691e95078e07682bb07b22864034814b08660bd41278ce90ad206f46948ceb03c6337c62c866f1dba1a643c68b0d80223bd20f1c1bd17662e7402c823102060a4c0f18ce28f6f06f45d146d599b2011466e8bb101fa0aec12785690daa3b7c041814b07a21edc7e583ef19d633c4676836908660ef4522c7151cea04da3dbc0fd1c851b560228cdd176233d400f8033009601347328ce702fa33ac67a8cf107be011466e80fd010e0fbc676843306d22c3438887150e1a) (ReplayFast.packedGroup 6 0x2e467689db19ee33d450c8065001e10cc1ec82430592037422486a319de1cc41b68e34808b03bc2b480b919da276c67b8cf5143201941df8bb301fa3394678843307b205f4670804504be337c025820b00620c845ce836706f633ac1de8cef0e262c12022c0ef19ea03f46728cf1017233b41ec84330ad2011466c87b70501011667a80fd19ca33c405c8ced07b210cc0778569008a0a062128a06808b03bc4ed8cf702fa33842be8cf101fa339406f8569017233b467a804519ba2ecc292852719e60a041548ce905b72834693428183620f64219806305023b7438f800d07790a060d883d908661b8c16d81df158e0f020bec0b919da33d467883d9086603f467280df0192031c07785691432011466e850b054e0a043fe40ef817233b467a8a19008a33740778ce10ade05f406380c901be03f42858ce519e21ff4153843307b20a063db8d3713d905f605c8ced19ea03bc670856f13b633dc50c804519ba0194007824319ca0afc3f68cf101ba33bc21983d9089e0db40be8cf28487338405c8cf5143201940078259048603741918cf0848733d412c80b919da15bc4ed8cf7008a337416282cb19c633a43d186c083cf013476f40ef93b633dc50c804519ba019400782c921b6227c8628bb119c6007466f80ef01ba3b7c041814b07a21c740228cdd13b633dc678844f19e6149c084842f011e02e4676806308be2ea439982a50d7633940f38341141103be04780b919da018c67a80df01fa339467882a50502097c2198e4e8173276c67b80b901de33842d1889e81df33d44ed8cf701de33943738cdf04be090c39886c3054e07fc12046e7817233d44ed8cf701de33945228cf1018e03ac0228cdd009643146708061054e096412187350dd2203c66c81b107de34b40428cef029610c44f14243817233d44ed8cf701de339467880eb089a1c3c1f783ce817333d44ed8cf701de339467880eb143201941df85690b023384153825901721b9c37586c30e6e090c0fe81ff19be012c018870f86de0ddc6758cef07be27a205cc70f19c6276c67b80ef19ca33d42c08ce104b20a9c2b48cf101d6011466e880f05ae336413f8ab30172337a559c04b1e511c3e4ed8cf701de339467a858119c20964153856901d6011466e86c10d861b9c4078cd903621c3c35f4a4593b633dc2268a1900ca003c52280dc8f471b0c37387a2948b011466e89db19ee0b2c67482c519c603bc6728cf50592338412c87a30dce1b0c76149db808a16cc2e788818c4e06aa407c04519ba1e8c26047fd854e10cc1ec856f140e1cc438986c31f711fb622482bf17491ede0228cdd0a4e09ca359c43307a63e6a351c04519ba10cc2278cf31102149c503432399da33841538063021210bc3598cf70892113c6778cf301220db41918edb036a33740228c4110ce1c5c38c8ec70cf21a8a3d9c1b519b91b4e67280eb089a111467b8cef049e082c1088cdf19c6097c36947af837e07045d747ab9766124c62a478f801e1e3c7ae479b82a22e5a3c7c0ff19ba1d5e67881cd99ce0be417a8cd9039a33a23aacedd10cd0efe1df818b19b508e63bb901104720f0a1dfc3bf03024582387c4970df733c421a8cf28def0c3467146d582a2337234fc69f19d51a8e3518074835b095c0d686a3800a0902350cc410d3f3ffc67a468f8d623a62340cce10b7f142c67a43bf877e13062608ce88a17003c12c825b19ca2e94620449d8816101427684e2883f042467843bf822a41421bcc57f0bf104e609c8e7710cd0c8e1ed888118810c862be85f8855f070417b8ce8848f06d45d4423d8ada0ad412d82430d921cdc37e87b683a747048e341d1837a19cc02f81091746338c3378edd02620024008871f05660aa46708ce503a2310486d85690b021e3467641d184221b520e6c1bd02a2070c5d58109030e01ca0e1c1bd00be04240008007000600e477a8cdf0d461a7486a87190ad21e34676858119ee10dc15b8ef2835b095c407417d877a059638987310f4904fe22c840d00fe395a077c44d001e0afc50c8ba481730a9c07781b103fe090c3628ec70eaa125c67984351e0a149c0488cef1cf201fe264850a801f04fc0d68c4101720f4467880c5001e052c040804d19d60f7c67a400f835a310405c83d1018a003c0b28cd8801f33c421a81ad1882011466e80b907a204240be8ced00fe33840e181cd19d20acc00785691a5a33bc0488eec838706b462080b907a201fc67081c3054e2b3c67241c399b633c421a8109156506b605c8cf1030f0f9467a40b999e202e421a813f99e605f4065c49719d902e66788109035a032c0c38cdd027e31040e18ce903a207340ea8cd91f1633cc05c8ef50d461cdc3d240b9817233c4084817d19da01fc67081ad018a052c5ab83ef215e3ae466f841f19c9070e6788109019602e40c38cdd00fe338403081ad0566003c66c81d3175233ca007c07f19c233c408482b3001d02e6678810900fe338404680b919b6072c0e68cd9001e33a209fc18719ba33c4084813f011a00040048cdb0396073466c8ce902a2354c7f8413f99e20424065807f19c206b467a825b027e3d820c3ccf10212032c03f8ce1035a1e3c0e181c71882336c674808d05663d8409dc25b19e9042607680f10211032e2b4817d19da032c62083ef02750506106829304f904ee0228cdd02fa)) (q (ReplayFast.packedGroup 6 0x33c40848ced086a1482002c009000a02e63688ce0801f06c40bf4005800a337c0ff800f1fae001466f8045188200e4007800b19b2000c06f807100ea054466e8187213d0016007800b19b2000c061804518820efc05c815119ba427c065866f050233ac00286c91d8e1c64075808f0122338c6ef8cee81d701146208003001633640a88cdd213e037c7828cf3092e33b41ed8fa702d100160078003001633640228c410172054466e909f019619bc1408ceb00b209040228c41050233ac00180c301820efc0fe8005006205a41b78cec819700240228c4100163364007800301be017477085150e3e06dc76184568173003c004800b19b2145405c81b719b6032c3378ee11d861bda065c003001633640d88cdd213e06fc67980df008a310403c8859019502e605c8ce5001633640228863188102e600780090a2a002c66c800301fe33740d880df008a310402e8d34801f000c06480c7018216fa004cce9001e3384075813919d633c41df808f19c608440488cef0006030c4448cdf001200040058cd90172339409d866f0d32454a09dc0451882097400180df030e01d209cc0eb001200040058cd9037a000c06f8045188204e467280ff19e233741f081511e8601ca09cc0eb012233bc0478ce30012002c66c8003008a310409c909f19ba0d0c78d41398006037c0228c4107c204e433b86790dd21cdc67a826308b60b5c206827f1bb104e602286a081d7002c66c81bd0006037c0228c4100ba1c7c3378cf1017203ac34f8ce481d7002c66c81bd008a310400180df018603041df8bb3017233940778cdf007209740c386888173000c0228c4101fe05f2007c00b04760c0a006c5270a19002e5cf8045188204ec001800b01fe3374678849b093233b46798433036a003415984c08017110c007866f19ca1b9467082a70eee12640058cf2801f33943728ce104e60a9c0228c4104ae000c21f800d036a337484f885902d206b40038fe70d91003600180df0471002e21f8edd0006037c0228c4100ba0f041e183db001a427c3d9871e80070734676800b0006112c09c8cf2800703ac674800b04860734676806b008a310405c800319c2095c007823d19b206dc0df8cdb19e602547e081b919ed03ae00581cd048a33b2005ccf1048602e40018ce1054e0114620825701d60814675803b07c20a04344866f00163b841204205840a338c04b8cf104860734676806b0172000c67082a7008a3104075805d001e0dbc13a8ef3012233bc222909301ba33a41628cf70492000c6708ba70fd109d61028ce3012e33c40e68ced00d602e400782af04ea0f3c84980dd19d20b1412442758172000c67082a701d60114620805d04860734676844519de024412b8e4f04fe036c1028ce31766124c6ca420599e2090c0e68ced0172000c67082a7008a310412b80eb00ba023c10286bf218e3bcc2b486d70ce60a04675836f055e34b48b18cef19ee16a413a42af808a310405c800319c2095c6788673050233ac0e683eb19d90a0601d83e1156d09160de81c1094506e60dc8cf484871bec0e680ca847b110c0e6ccf10172000c67082a7008a310412b80eb07b610cc3bb86588007000c164923b0171000e0018cf082730734673400380d202e416680451882003c67a8a1904c60f9406e823d0da633b416c8cf7089e11246798cef0f5e2e5c09c886700061c6433c8168847b33d405c82cd047a33b42c085d2847b15a4217804518820f9405c826301d6003c16c8cf7089e11246798cef1ea21c5c38987190dd21cc433c8a070f4a316c2928cdd029607ec1a08b5505ba338c13f87588173339405c8cf4839b0abc0df8cd882fb073466e416987b62ada09ecdf900e902e60228c41143202e42b4817d027a33843c790d5083e337c01c816919da15ac1ee8cf700ea1124337875519dd05a615d87aa827b02e450c800f0ada15bc67b8ced057e3e5a05cc045188202e40348ce104b6019c180813d00ce33640228c41001e2ecc12187c8827b01ac0348067060233b40228c4102d233c2084c43319e102e650c804518820efc0078bb30172042412d826102fa338466f8ce71eba082c17a842f083e2e7467583e3027a33b4694814b0f36353c66e413d99d633a467b844b088a0f1c6798641084e04f449d4109817233dc50c800f048a04246708589047a3d8c06e8ce3083e0af404786c119d21b0c24b85a51d6233ca084c2451432003c7ae83cd19da33c40228c4107ba28641df8bb302120a0466f820b173a33ac359803b0e3219e455b424594320114620824519c21e3c15d90d519be107c14087ab19d90a060228c4107ba00e42179006848b02e467b80451882003c15a823d1ec6338c20f86c11dc219bc1408ced08820912140c0451882197c0228c4100ea00ec675836f07d60f3a11ec2b5008a3104217841f048a33b4225844519e233cc67783e507d208f40dd81c1040a336c37b8ce8848b0f7432c40b99432003c15f80b901b905f60228c4104b6098467090d519bd02e60078a1919e20114620844919de11346768f510e3219e438b8ec7085e0f940848bb3017233840be86e500e633640a58ce70487353c36a417d808a31041df8bb3007600e46758cdf01df082c5ce40b9808a09146204045801e019450c89db19ee03bc02280b919ca0afc2e180dc817333c402280ef0ad2) (ReplayFast.packedGroup 6 0x114c351c89f0ba51a861058c6504691a7e21b845e8d1302347ac468190da25741108223139119de04782a51de5197e28a8f6510cd17962f2893f224d19662c7853f18f1193628091c88a0f17f428346479d4241a228fc36f0a3e0f3a320c63d113e4a2a318c60b0b2a1842295c75d0e02077c75288390a5504ee224813a8bcb158481d822f0acd16fe49f90628b7b3b8c17f45a986320bfa2d2ce3f2175168e69c87e11ab9155e2ff8601144114ee54f85b5154114c618582c68a3f147c85040e3835e038a294c3d91d89097612e8c9a8a4310dc43a44258056109212bc257217d145621c917c83ef0f940fb42c580ca0b1218bc433062d002e0b9800a8a1b03845bb450b806a33f2278c06910f5128e0328aaa882f17fc20b445b89ea2bba085c471021510be3108a5e884f17fc90844258036251a1fdc59923f50ade02a8ea681c7038c0f242998fe6459a022c29900890ad614187b083ef00e41308ab683db170c1e38c6482c317ec084c4630f5a36dc3a682b509a104060808109084a29fc4ee8aea820307b45358a810202140453084ef03da29ac2128a7f056e2a040808501206e2982080ca81020207b4535852b084a3a0c53f4109884a29fc0848319020210bc0fb410982122a043228101084a29fc0f68a6b1d6618fc53c84fd0c1647ca084c42514fe07b4535862d056e0fec2128a7f020207b45358f0b1e1104060848a73084a29fc90381ed02c229540848a73084a29fc22d837f071204045234161885e289c0f68a6b03be4a6a084c4270e8e1cec2178a2703da29ac0ef88e103ae10942568a5509e229e425187a10e0e142c322850d147204245308463033e44041bf83830236291c83f89c502c213f431f831924be25620b0c4d107ea0582286c1ed14d610bc51381df096e2382285c1ed14d610bc51381df11c2109426044f183da29ac2178a2703be238421289dd098312dc06a4427884a29fc3cb84a314f2277421344a3884a29fc3058e9a88b745b430b44258c9607b4535845b148e109422a84b51471109687f8a5503da29ac22d8a470c0610bc5138d3114c2118c25a8a39070611f439d875d09721094297445b8c06395222bc24f21aa217a221c65305ce175a1fdc50120662982160c5c11ad50406708815480fb01f40538100856f13f4540860907f6238425c8a7f07f623840f68a6b1502206c40f904106ba1e4c3cf82b706321d8429585290a62328c94586fd061e0b042de43fb87f610be49e81ed02a90fee0f68a6b144e2a041fd82710eb638fc83e863087f7289c0f68a6b03be468453f43e9a1b60c3a138c1df0a55085e125821683ef3c4c51341ed87d207b440e882102b907b632881ed1b4629520f6ca8103da291c2578a3909620fec53f41ed8ca212c453f81ed1b4609c20f6c3e90816207441081f703da2a343234271950229542578a390c1e03545398599070e3c243cb873b033e09c45304427a0822a02212c1df11c1107e30384f088171944279853a87f7363c06a8a7287d319442e784b114fe13f42d9851706ba2a021e5c5fd0bfe2b521dfc0571c810ef607f81fa858f0bfc18082c718a90e966c38d5f02a2324a1cac5ff20890cae19290568647088c16ec6010f22188c3b586f51c52155a16dc601256d0a1630091ac83ab3a441fd4111889e075416e81a7012a0a140d5811106460b6c1ca86071d220cac0808175165d0e5616e903f05090c8e0ea863905ba069c191818f1df90c8e16e81ab06460b7480a828486f7016c421878910890c8e2598e12826b10cc09a428585ba069c0c78d27089e06ac186818b18da12bc72e86070c0a12cc214909b07560a7c5dc864d180a2ff45ff8c2f050a308216ec4ef09ea349a16dc1d5089e3f0484990a682d70cc40b58a8c85af0e742b342c985920b5c4c242d9945a0e2451742d7a1a20b241c189768593312c86842c581f644c215ac40f1e410abe0d3804f034909d602a8f1084e7060427e84cd09d22362124c6610bca1552122c3892545090e7b78957061d08f64bf859b15ed08e6280889a8423140486484d2840b11248ae41878446061c1794085809602120ffc6011c7107460e88de91b7e094c66b41d1991a32741308da8839b07340e88c7303fe149c64441ff9b4a096c64541d198a6098412a8c990a4e325a0e6c1cd1b0636f42938dba839b07340e882531b16149c6f341d19902149c66a41cda2e637920e1d22f21020c9408a90db060506e61c48554835b0e943e24187a20e15620bfc6cb220905f62a583cb0b0505de24d8300828310a409dc371081504e604c8447216503be03480ee8213459406a40eb85123e1417640cb8632224a05ec395040d02e631085ff250101c621a81c10e3d012616590b6808b03e402880b509f640fc78a400b80923f52004c0f11fa1001602989ea800700240758ce102ee000c67880eb19c2032c0058cd9008a310405c8cdd02a2001405e80bb01be0adc0e18cf700e219bc0e88f3c81d7002c66c8045188202e466e81510006037c0758cdf1e8219e439b8005055a338c1598ce9056a33dc67882a719ca02f45d982e519ea3a341f287a508be33cc29282da81d700141538ce5055a338c00180c70281032e00180c9018e030434080b919ba00140228c410da233a4154875719c902e600180ff0013339400282a919d20a9c05c4005800a))) (q (q (ReplayFast.packedGroup 6 0x37d4065860f14321fb412585810afa1c2423085f508e21b0c263842f11260c640f48129059110be3e487c5051e2b9c2178af6851f167c14742c9a0821e5c39d8311061e05540c0826d20fe17242cf8599059211f44c747ed8fea17142e185b31bea032c3078a19100e0c04181830b0632224c3e487c51f6607a408d87ed0e1217dc2c347ed9432124c19b81550fda03740538ca4900f050c26347f58196183c26381430d421ff42c1849309ce17e23dec02714151a86065860f098e050c50c858906060f342e9840b866e18c40aa428f8b3226b2065c4b3231616cc14780cb09fa0d743fa87c8819712cc307830b231616cc20582ff01961ef2205d18b0966183c18588070b8a170c3288a190292125406e86a10bae03fc20546a187561a841648bff0641201e25985b30f7a1fe6449831905f91ef614787c90ff21ef23fec5f70afe1292374c1770b111a862cd859f11f21ba456a45c98b922bcc2cd897a8b9317ec350859b0b923ed2350c6a115bd1fd63fa87bc8ff3129c3fad27f0f891fce2fb84a10b0d1fb67f587088fa3170c1e385888f9328f42cc8a768f8b2b742cc8b448f7b24ac2cc89008f6f049c01847b38c3a187c5c247b1a0ea1e1c7088059192111ce23984668f5f05346b447ab816613ec0d347a38caa07e41b141cf839e0c423cdc5fd21dd00663228da300311e3e3228da28d83165457841ad823206b4018441388261b04208840f1a251b066fd84151a2d104e68c8e09082637f235fd07f1fda41d22e4c6c112dd00662e4801887970b9c0b5cddb02d5006600c8a870f1e2b4c35f864507961ddc295899d11e51e3e25886bf8796006456a8adb0d7e1e5c3bbc0d30ec51afe89f89dd15ad006635f80190dcf180c8c846bf803245943bb80d30d7e0a1425c86e711e11dde8b28adf08c62b7c56483cb15e62c7435e46bf945a28c41bd8100802f005c35f4477802e11da361c0170d850ade00b82b68bcb005c2f245bf802e16fa09cc0170271147600b851c88cf005c23341d5802e07520b5c01702d5001600b80048eb7005c5ce4757802e2222024c017009108a600b82288eab005c81d44e5802e13923a7c0171b551cd600b8db88e67005c5464333802e0cca38ec01715510e8e00b83a283d3005c0f4410b802e042a38bc01720991c3e00b91268dfb005c89846fb802e3d8a37bc01721691bae00b8e668c63005c7af4615802e403a22dc01708b511be00b8fc082c3005c748415d802e39a206ec01701b900c600b80308283005c2374019803202a40ee8db722ca2b9200cc01902ba02a600b8b031bb6459427d8a1903e6037405481410e9d05761e5815d22ca034c3308799227e24e427e83391d3e3acc0c080b915c105765748ac922ca2b7c069816109fa24e200cc4b1096618c427a80190c2a057414786eb11fe23c490788fa8dd718c43758a3b15ca047c23186f68c2b057430a80288def0f2c06981dd233d057600b815c8dd7034c93f8a370c164912318caf50c621ba693f8a348dcf23f41bd88f48d833da44bd4513871223c20aec51302b918c625988f88c2b191472a80b30f0e009c9098e5c8ae70bd42c444dd8b3616344bc44d187ee1b021bdc3f70712118c0cf873f0e721e043a2828d24f213421a9d1c3234d0cbe7138e21099a35ea069c61f0c3a034c57f41dd95b6077457a40d3a2ca188430f8ae281a302a488b40c381c2319c7a080bb1e8502c61a984dc80d3092c2c2406786d20e3200bc01700d2019c035c325060501960c7922e80b705440a68b9280470cbc18140218b6a1ef200bc023002e008402d806900ca030c06982e90462320a010c6e700b6034c058863101a2009c29a85730c2a00841bd883109fa3c544408da320fe019c0358017004608d425a905b09490086058918900423c0c84d461580d201942dbcc751b0632041298d8a8ae716dc2b981df0c2a1b9e31886e5804e31b2318c05b00d2019400b8023190618c48008c6c8c6315cc02d80b10b6e0344061806900ca18540fd81df18ed15ce8c480b10fa212d4185425d88660eea02dc05b0fea097425a87f886f702c4185918884bb4624307830b016312dc8c4830900b6210c3fa880706f6016c111883b043216dc034806700ca09747c1883d0606165430580b086f7462440383091086016c3fa86e5107a1654318860b0f2e1e74376877305da17b48ba88450ae615d41bd85768ae716d441f437b80b645d441e80690ae60dec18c928a8dcb016c8b8883b23d6166c94240b7816e01ca371c48d0e5516de8c48825096a05c20fac1f50b6d1b5e36b86e316fe167457c46e38b2e164457a46d792fa26ac2c789ae8a5314a46698f331c5d14a6661852919911b5686d82fc884f109c17785e90bde467a198c5490416158a0b5c16b06622a2a369c4110f151b0689b907705190d561aa89c08d7f025482f46a18d7a2b22115cb5f0a022dc2095c0650096082c11586c10106030406390c5025615fc35f836f232904ae032804b041608ac36080830182031c86286a10afa1afc0958fe500ca012c105822b0d82020c06080c7218a1a842be82350d7e0e5c8ca46a180961b0404180c70d424312368c08b012233ea365c5fd0bfe2d0a050c4310822116478b80a08d8748a48ca46c187e2082c35f847984161aca23bc5f908f211dc01846bf809608d42a28b408d67) (ReplayFast.packedGroup 6 0x1ec0ae80d108d218143078a1903da39b401186050752157c361402380f618140ae860f01a207b41cc84691cda446450c84ad0046051c1c041eda23211a4302856307f615240a384ad0045034615c80d102ba01ec3078a1903e6376c58180dd088607b41d0845702e20c820f6c07b02ba034458182b90c8a28640f985d71bb6037407e860f04c503460ae807b0c0a28640f98ddb160603740f683470abe01645068fe5234603420f6c1ed02ba0ae4322807b0496183c2b385630a920cc4164814305ee231c6438592859319142b185490bee159c28f84a50a2e0b220f6c15d0572191403d86050c7e07b4196855f2326116c1058e6d093e0c0a196c15d0c8a18fc03d856109320e5a0f6c15d057219145818ddb03e601ec30785630a9207b4320830b02ba2c0c50c80dd0c8a0cda011c5310046227c6b5424b84960cb40ae807b0c1e286432281f31bb62c0c06e84430bae03f413183a108ae0c841e4830a88af181450c81470eaa242a1e4c24b02ba2c0c322807b0bae115c19c928a84c715842b383f30bee12dc24d826284970cb403d8605143215141e4919322de092c217c70f225d0cb615c815d00f618143078a190c8a0cb423484ad085e0ea474385490eaa0cc40a38022885f01ec15c832d095a11a40ae86450c0a183c2b38e6d0662008c0a3842e8047008c298442f80f6181419684690ace0e6450c8381856e081a196c15d143210bc15c815d0c8a0d1c28f807b0c1e0e04932905b0659116e03d860514321d6a1c0c2b902ba19141a3851f06fe4024581807b0c0a183c2eb8457070208642af85f908c238ea1c0c6450b9e0e048bb84c70c724a2a1a3c15d14320d1c217cf550a2e116a1a3c07b057205746ed85610a8e0f3c2a485f70c1e0cb638482c9898e1914198928b0c72173a15cc9dd02b907ae017802d003e07aa157c24f05760a6a0aec15d095e0b2213ec27d05723f4a0f5ca190e1e1d542b0415d8c1e01ec16481eb085e28640ae830b0642051c2f2815482bb183c03d82c903d610bc0ae832d0ca629f20aec1eb0c1e01ec16482af028e0c840b88563028e0c842fb86050ca60c140ae8a7c84c718141318530865b28641e2834706160c840a384950bca3adc1964347878a24f44fc8eb704c61254196415d81b2032450c83c5028e45dc298865302b90cc6127889f068d0cb63028a191cda128c38783f2855f28642b3885f0e1d098e19889cd064107b62a4824f05f907ae217807b059244bc7c1860f04c644bc1d081ed1f06110c157832d03d62c1c7949080885f12dc164424d8b8a09342c2440b96560092198c653072e158402c833106050fee50c85670ac60ea43aa43b5810a231c2b343318662227c80f8230872f1524181889f21aa17421c9c3970ac10e0650c835d8ace0e5c38b432186020c8417f43498c1e035219ac2bb18a90c8619889b48593183c06a807a84c715143028a1921da464c07787f30701073e1fb923480f7073c1da807b03aa073c63684e702c6009c3ff41cf84c60ce4322920d1516113c0e7815514320f1a131c07b07f60754190840b06ba0b2419a904103be1e7c3d086a70ec21c1c83483930b2a2d6c6cb87f70632046c1a4826302b50e4e03d840b05920fec1ae81d5066a077c19090410f3e1d8483483931331102e03d832107f607542c6859b13c222ec4b481df20821e7c3b0906913360e4e6cb831907261e4a1f4c3e925150fee03d84b7051d0f1e31885d6866b2ad42ca896683ab0c949178a1913ee462c8a7818903f2113c0ea432186420cd2164c2c913450d7645c859512490cde0b091d0866b26b42ca8b80864316342cd89b0859316545b6428f87f613741fd86c112ed01ee03d82c921020c9449e8759051e0c0a164c9f700f50abe3298a1902c216bc06e428f8932453a0f4c4610d19074e425895082fb03140648522825311bc2e940cb8c0e11ac2fc407b80f612a4065407d83d20374318807c80f7032c25b80cb143204a403d817d0192170c1e387350ba6074c2c1854b0b9e126431380c914121b84223860f06160bfc1478e731dbe0fcc3c38f78851f0abc18680ad100a0a7a0bec0cb07920a3c03d81290592160c24c860f14320c2c17f8d2708e2102c0be42c980f62864147857d0ba61264094860f0616102c17f428f80f6183c24c8380847b0cd419b80dc80f704a403d80ca82fb0c840b1c6250bad01ee1e4807b0b86058a03dc3c922ee37d43078a19061605f4126824b047a15f414782fb066e129406e85f50d8601ec1f9805301de055420582a0851f0bfc24a83210c4a175c0138942847b0f2450c85830bee1ff439282fb0ba618c44a1417d8c1e0c2c50c85890b0e0bf418085b30b8a147418c8fcf112601ec1f980590fb625744cb927f118104a625780cb819611a430381290642032c09485b30b8208f430784ad06161fe2094c0cb095a0a3c307830b025213f43c984990b5104a6065817d094e1ba4125824d08d228640949177094a00c450c84f9025a123c02980591b46055444082a10dc21682094c6070afe060a065c12909fa032c2d985c106ba08f2065c28f025213f43c983190592050c350824b02fa032c50c82ff02f605d438e84fd0f260c643168a19039e055421780ad019222040ae442f839e461429142c98196183c263428f93ba08f6147823c82531fd42e285c30b66)) (q (ReplayFast.packedGroup 6 0x12ec57c46878c023d6c0ff862303ae0b3437a907f1ffa41d2220c651064a11022c9c5e501a9109e591850114f618045c48e530bc20a421b1c5ff084d0c963728e5885e309dc14e428b89f20e7c164421585e2488c379855b03871d042c940d1a10209b491783250ca626bc86d9277060a29ec34380d1160e0d8c50b82cd0d960a2c10a86dd1d0e3a4c5a48dad05e50346068832516f6420486d927706b248bc0e189af0ca6368c5a48dad0fc2426c7ce8c508fc3064c15046878ca6087c1118a1716fe2c1c0ca902a888343340148b7e8807137c58c4107807a041c046806308820aac7b686870d6219f40c2809f0992103420145c58bfa1f82232c5c508ca0f741ec8c7c88cb36641f28c7a82231194088484b88de024c0884845928a211462e9079138d0b5616a8934908b26ac62e8a12908709b472447838c461e0c309452b823e14ac08ec6ed0e7604722d2c5b50b49047617785ef023920fe8438e46907b008c7f4483b845e08b401845c58b8a320241cd20507e51d7e031809108723bca22dc45b1d92289410f89d08493008c093c12706fe0922243c1df20d1049e3af8607025a049c24388319432119a412d1630b9d20862fe8507250a1e441bf82190f020e623ebc18f06291ea62ff87908d1f18043eb449f893e39b2218c431081e1ea200ac68f002910fe34c8edd087e323c26d481f87ca0f64659402d803600b240ecf890dae021a40dc05d00c632aa407cdaf119d201e6e5843f1ba11c3e13c921c842f09e410b45bd8b7a1c3a1cfc39f08db11b42b04805936a227c6f947ff8c2a0a823fec6050bee151c163c2c7006116f60a3882f0b7a093a3fcd0691d4244020f4c3f509fa07a216dc6010f5a1d0416d8f0f1a651fde2ff8601145d1fd630e862116c11fce51281df11b91fb62b0856300b21b0a3f0c5ff0c0229423edc083190d091623182448f93088c4d747c5936e16445c645df89de063c18a85df1efd1e7e23182108c8f191c284479b9c221e1c1bf83f522f51e6611282da8f27088c94245eba1ba17ac3cd41d383a6212c11089be8f0b22c41c488b28eb31d64454822311851d965a58a3a8ec3052417f4409a2aa10223adc387147d1d6611292aa88b7154422d473583e6376c32283c68b534a140804209876216a4104471d83160c5215bc2b70e2f00bc8a1466b9b222d7400245df87ea43e22eec2e30cd5169644585a50ec912061c48480849317ec12485df0bba43ba2a6ca5906a6292a289c90712220e0c47c435786ae144a10bc54d042d073e30f81ce835b02f40d6424781e2091a022ce2b00891b5619a830286930d2411186d5139e2c9a36ac223139e0d4c5a7466ba03e16cc3354349932e0d4c4c441ed870607b2195cf830692270c501860f0ac617dc87a85e50c0a062c520832a86930d24501860f0e2e0c2c36a42c7828e0b1a050c0e701410cae0a3830b06551b5619c86d51c9907b62fd81ed0f2e18442ee91b483db1cec0f6471786720fa2236c5f708da081a195c5f7058d0506182832a823313e40a08031091a046237eca4f148628cc1c18a2a8dd3146c87946d781fa0a820f6c1ed0ec5090e12186310ba51b4686d8d668d9748541a6830e8d83351462b82531a79084e1098755019a093a19fc75508ed051619f814506051a9e01186168d43242c181469f963e2d7c1fb8b8283bb13a40ee46978bfa3e4a23fc38908fd05a66c883750a9d00e601c81688cc70e6c58945af95fa2b341fb8ae48b47168c2d78c5e8a2723cc28988f88c832d345a485b516a1007e00f802f013211dc20346398c3a3be22d5ccb71c320f6c70b44e989d22d0c1c18387163d13a61c2838716151276274926f09390a3614686970b550d7e313835f034d128625083008ba32634280898a8b1714742c545c9899a333a2e2cd9d07b6366a2d1c5a302a605446974473a32611cc018402d805a0ec22d7c7e118d115b62d78c928ad715ac2b6856f1c0d15ae6e5856b1ba916e67068e01082a346a2d7cdcb07b6373a2d4c057076114a61498784855f0abc294426384c632c470683db1c09140e2fe85028b4326d418045558bfe1e443b583870aaa17ac86e459b89de40aa2ccc7670efa44dc905828c849318443cb87990ece09222c9c5eb09010df6277818f06f916160128471194d15fe0238c9289bb13ec26e82c88a73187c30945319bb607cc581851f045e08b43028a530745147e87a86311e9e037228bc5e5059113767ca82d70a923af411884fb237a0b22257c5fb0ec5123e735802488db04b4093875488d7187c7c6445b8b723b2411089b8851f0a3c36b40f381e61a7a15ac0e10569003621a800c826b03a409a40698a9a01a21d4c0c907511096016842488af006457b43938a8e0e4a221c08d0da110f62fd86ca817b11b405e44178c3e409a124c5fd04910fee030866284e70fd413943c98706105a004c1b5001100360da800c802b024400a43a9819e1cd21cccf37087a195a1cbce011c0a0f4c70643819ac2178444b4357870e0e14481415da1c605721a3c39f0acd0cde318829324010cb61fb8c6083530154018411983161c740d48315034a0464053853906ae457c37e42c99996035215cc60901a64672157cd63113232e41ef8cc484c724cc65683dd1c05092e304863283db179c23e415d88e2119a068c1f902a901ee86d82ae8047) (ReplayFast.packedGroup 6 0x361c37b8dc301760032079c7310e260c5a05fc67304ad02ee20680010142341c6e784111b9a10544ea8dc88157324c03f8dce814735c46278dcc8143373c00080091b9603d464980f71b0e01fe24c81351abd007e76e83168013125c000cdcf019203140638dd1086a00042938d8701f6185407f8c931a0e370c004800d8dca373c06f909704ad002600080091b96031406380c91b9e37442938d870c2a341c2068411240a3732004c0c5018e03246e78dd10a4e361c30a8d07001a373403f80c5018e03246e785271b0e185468380ff1b86002406280c70192373c2938d870c2a341c07d8c93086a1b9406f8c3b0f1500366e785271b0e03fc6e180c5018e032430a8d0701f6324c372800d1cfe1b4a006c0c7001309fc14382831b42408c6e040019b9e374421a86e50002372c0048d07003e361c07d80ff1926370c01a800d1b9a104436e80a1059e3c62006c0fb192600d407f8dc3001a373c21a86e501be01fc22c8f190e5e1dd433e878b04fe0a0c298407f9b9e0324206841523c2372200fc08b00c6373c3728247001a373c21a86e5003e324c07e8dc3054a370405f87310e5e1c4c33e807f10ce373203fcdcf01be031c01c803f1b42408c13f80a28073103420a8bcf06e2372200fc1b51b9e10d437280df0192007c398875308b2103420884151b9a372403f915a803f01b40eb86e51b9e1c4c339850d02960e940a98d43021e0c5c3718dc8801b375400f8dc301fe361c03186e51b9e00e43d287310e5a02ac3a885bb001902ae37287130dbd00e66c3808b1b9e1b94123401f8116018c6e784350dca037c0648c1b059a0aac07982470e621cbc3968d870ce619f438f868901f600e40df8d7119261b746af80351b9a045404f840d082a37244658e6d0ead00260008dcb1ba200246e88dcd06da03dc6c381b501f2370c0318dcf086a1b9406f801f1b820d3c33b401f9b9a03e407a8dcf018e007c01c805f852e408a01ccc930eea00e46d0401f86da373c21a86e51ab1002607c8dc31b9e10d437280df001219bc33c8edd0e6e007c22c80f306ce10345e78dd48013373c21a86e501be002422f401f8dca373c21a83ba801303dc6c380631b9e10d437287310e5a1c4c00f8d5b0011007e07c8dc30192306c1558dd500be10148a5801e80bf03e46e182a51b820aac6ea80f5192602ac6e740019b9e374421a800100be37341bb80bb1a0e03d407c8c931b860aac15280bf1baa37043988bcf0ce602ae0558421204a37243ba8280817737446e7843501761a0c39b80be81773744000805f1b9a0ddc06080bb192603f407d8dc31b0e0aac1528dd51b822f3c2068e79007e1ed42768da11a86044c10681a88177017c6e68dcf086a04fc6e180ff017504fe1bb86e5055602fc6ea8731179e19cc206850b059e1e2a05dc05f1b9a02ec6e784350dca037c0fb866f0cf21d4439b813e83ef01b437283ce80bf373c21a86e500be1cc439786730cfa07dc6e180f901fe03f46838c93079f13fc28641f78dca373c60d82a905560a946e38dd51b8207dc6838411007e368410689fb1b92016412b8c9301f60f3c2208d86879f0324060836f07da00c41e7857b0e05095e12b850a83ef37046e780f51926374c0fb8da1052e39f202fc6e51b9e037c22c84111a0e03e45038dc28003373c6e8843500be341c07a80f7017e324c6c38dcf0dca037c27f805d0e621cb43398009000201ca05fc6e51b9e037c22f405f9b9e374421a86e501be022c24d8d5f00be06fc05f46dd992600d402e8dc30116373c21a86e501be1044050845905061cb46e0868900e235c41868dc6817f1c7c05f872d0992116420684110db91b961e88dcf0192306c3658dd307ca0f7c6498dc901fa03d407d836f092e370c6838d87079e126c2498dd10a4e06d46af805f0dca0aac7f58dd48dcb373c21a808b01be3b3c05f840d0822132436ece571b991b2e6e78dcb07b2374a331cdc907c6374a298d0251b81147e24c83a489ff126c1d244dd861a3702220c7b51a85109e5ed862a87f309fc0aa43e9a35e035219fc22d045e0cfa192cd3f18be094c6a4415989f641cc26e40d188c6225a03ec1590c4e0c940aa8b8900fa2e3430e8b75113a034459183e9169217fc3d3874507f22dfc16485e5084a465c5b143f99712034459183e9169239c43e48a7a87d32e240688b2300fa2e3430e889d05162dfc2fe87a70e8a0fa47da826d17122c8c1f4807d171a0fe43eb8b6287f30c945ba842709fe412a1f4c3f507ee43dc5b140d1864a05545c4807d171a187426e8b7f01a22d2405986630a821374147882081a30c940aa807d14f603445c6861d157a1a1c142831907d224b20acc325171201f45c68da3169205640aa802702c505661928b750bfe39546988b2321ce2d8a03ec325113a191453d8da3169201f45bf86051a622d8c3108155050a14c4496407d83e60c943228da3169229ec300889d1712055430f82850f2224b43b583f9004e056411480c900fa147c57c82191fb10fe65c486451b462d2453d86010c3e198439e8e551a6230d40cf8b62864b29ec192844107f22d8a220c3191b2d0c961fc8b6309ea034455e832520aa285c5bf82250882187c5c444418c023d6c31181d70dea36c48c243f98c0218842208b23243e2dfc31186610dea1da419283f905da17b42ad8c35070a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1b88099003e0004045800d07a20fac1f88dcb1926206c6e78dd301da143421980070cde1cc476e83bb078200442b580a30892357c24c8dd10016361c0248f74801b0dc40048d43003e00340438497093637446af81bf0d2a1a6c73a867d0cea1434649804d1cc23ebc6c384ad195e1ed2006cdcf00e2324c00684ad1f5d01c6073809d1b9610cc0048d43007a0dc400f8b0f00e61ac433786710cf23b7433e8737077600440518d5f093237440058d8700e235c40dd9159013e13242068c7e8017149c005407186e2372c04e80e7003e00246a1803d00e619e439b84330cde3b741dd80110146357c0e584991ba2018c0458099000202ec22480dd0093012415180711b8d02ee6e58433003e00246a1803d01ce01cc3378edd078215ac6e940a3803e2c3c73a84331dca136c6b88dd11eae100a006d0711a0e02741b88dcb086600040268081075a10340048d43003e39840b38d871abe1ed40d8800d0cf502761b880091a860f442b6804d053239847d784ad075a341c6c38167081a1ed40928d5e810f125c6e88087240a0f442228001081a10846e78d0701ce10d40518d5f1d3a0272051c08b0012350c00f8001020a06fc769869505461a6c00b867d0f6a361a043c49706e21114860407990fe357a036c40d08220eb40298d0680cf0fbc0bc8086809f37847a284308013306c63680088017038400f850d001619d43488dd0805b14340708fc8801b3b7434c8b0d0775002e078801f006a143433886750cfa1aec04f909d01c610340514009801612dc00440079ba60edc649801f0e2619cc286807300f2341c0038511190e1e342b582bf008900266e78001001a013c00f802d1b92378433a86bb1b0e03c47228d07032e35c40d781e50a4e00246e8402d9b0e00b40208d5e805b002c1f58dcb07e204d4649400d9b9e002c1e8800d1b920fc41f58dcf192603b46e5801f033a06446838d71006a143433786710d5619f404f909d081a373437180410206357c0db843f030a2df46e8400d801a3cec649400d803e0674006400b9032002a006ce451a0d002e0068dc90016007c2638e5f02e6361c64980e90076019c03986790e6e00b46e740678016131c0b98c93001a198a016c0090f4a3742006c0671b960034649802d02de057c6c380bb1abd00b6005872b021e357c005802d00ce372c03684c71cbe05cc6c38c93017704d46e7406d803e000460d84b9151e1c0c649855f1ba6321c1ee88ae80cf002c02b8f8f06de05641d6400b8952002a027cf391925002e6e7800b095612b4027400b895a373c2468dc9001611ec00f800111ee2a3c649803b1bc219bc33886990e1a019c1c683911b9600442a88019092e240424d8dd10a0a3bd46af400b80020f4c1f08dcb0016324a027c48d1b92046c00f84151a0e459c64983e111a6199c47f401f9b9e01b46e58433003e013c6c3814b000206740c981a11a8635c405d8c930ada053c01b8d5f038a02fc0fd80c1037612646e840c19926023460d88511fc6371c6e182a90a22078a05fc01f009e361c0d08c1b1f3d02ee774801e8143372c43383c11b9a08142b5406d803e052c7c4801f009e361c036819d1a8501b6649814f0071007e00f804f1b0e052c60d80b105f9007e000814b003e37240f380a11abe01b404ec49b0ad901b668380010296007c6e481e7192600d46e1806d1b421dd43638f1f156d01b668380010296007c6e481e7192600d46e180e700b2095c338867d056a01b404e40a19a0e00040a5801f1b92079c64980351b86039c0a78d4300ae374c28883e5156e19c433e86c7056a02746d0806d9b8209fc7944041821e1b8a01fc0e71876027a00fc14b0002007c1e883e1010e324a00fcd07009e361c0a58c1b003e00fc0589236807f013c6c3807f082a039c61d89fa803f007c6498dc31a0e02fc20a867f0e621e2c01f852104fe0a0c6d085311ba9007e68380a1009636846e985530082007c1f78dca8083052c036401f882a01041b4838f003e1c2a050c14b014102ae352815a80ff10dc21a8dd506663742027c14b0002013c649807f1abe053479c8d428143000476f407f9ba6052c0278c931b9e126c7d784991b9637246e883d502ca0c5a03acf891a0d01b60008086809f075c03683a5093601b40eb851f100e372c0a98d43074a043c074814b0002306c24a890b00fe341c049804f0eaa4a0c37184a91b92448c01d8fbf0e3219e403a82b70fb501fe4038dcb021e1b8c03f8dc91f7e1c4433e89fb1b9d01fe08786e300da126c89140398936357a006c3f102e644ea004c49700fe372a000c0010012372c0508d07001a00e46e480fd0ba6018c6e78433082a02ec6e386e501be02ac693852501e6116205dc0fb1b0e03f46e1808b0dca373c06f82a903661a12055cdcf082a10cc03186e5099202ac6b884df0cbe3732055c0411b9e105407d8d8701fa370c33282a90222371a01cc00d01f6361c07e8dc30142341c6e780091b96000406f80c9009a0fc4055840d082237341b88403075a35c424681af1a86041c01c8dd48157003407e8dc30142341c6e780091b9610cc37280df0156368461d803e8157003400086e5019203140608c1b07e2013424c8491124e0dd425185f90abe00647dd83af077e129c49081ac801b02846838dcf0012372c21980010192031c0608c930156) (ReplayFast.packedGroup 6 0x8c2a883d11d0100462508e6c801b005c0048001000e0f4465880110026346c0068dea802f00240028a19105e1814028875512160c02009c011000e32c4004911f000a2864000855107a2083479585bd1a36380401a850b0a520dac33786711bde382c770870d054e0904009838f081a20e2008c009000a001c28885290022050c00480070a2232c488f800514320004030882f0c0a0f446f5808f055a0bf425482bd0162426c0228d931a9a383468d90b102a6091c0168e0f0b72127c2de401180120c02006cfa30a15002650c860500121514002820b232610ba004c479000b001c2b385631f060e840048005190e0c840a38212800b00242b185491f06001c00286a319050016002800d001212d41958f8300fa158c2fb80070c0a0cd400880cd019e228c2e585b503a100462b1856707421d5425a8f830ac617dc3028335028e0c0c1a68170800b159c1d0856305ae0cac25a800d114e1d545948b8f1f0601f42a485f7028e004406d83c5049e12944ea844f0a320012008c5671f06158c1d0832b096a003445385490ffa29f43298170801b00242b185491f06001c25a8ddb0c8a0cc46438c8303e632140b08170801728640b54009896a0cac1a389951366187c4ad82db096e22fa003c00707e2159a003ca19000e012c30287550b7e076a003c12b105e051c25b812b096a01ac1854005865a2daa000c00107a20044649800b000a373400f83eb1b9e37240768de10cf21cdc4f44001800e37440008dc90022324c005801f001a39d433a8de11b9d001e24b800a8003373c0058039003e00446498dd307ca00246a1803701da01cc33786990ce62864005836f000e361c00086951dca06fc6b88dd10896253402480168023002c0038d870002019a005c6cb000e361c0088d071b9e002c01f80ed007900fe0028dcd1b96219c38c8679000e361c0088d07001600246a1801f126e00f677f8c928017002c0048d431abe04140028dcd1b960db421c8063000e361c04880470d361c8433e851507fa00fc6e884cd1ae2064c683803d013e0394052865b1b8609fc0fe826f242a370201fcd5f0016011c34d867d007e01340218d70809b001c6c380091a8602540c983331a0e370c01e80e5013d010e00f86ae807f372c0028dcd06da10e46af800b009a0f0c023869b0e420ff42a1851510ce0f4401f80091a86041403180910002306460e8dd50ae219b46d080430cb6080c02784cf1ae1013e03180051b9a02440048d43020a0db4021865b0012350c02186930cfa001c6c3801f03260484683821d0149011e0028dcd1b96357c005804d10ce0f441b68439007e00246a1810500c6024400f800109b63b946f18dd11ae2371c3368da10086011c1fe87230cba080426e4047800202542378005008d01360048d43020a00146e6836d0872007c00087110e2a1c8473a83fd09b63b946f18dd11ae2371c04a846f008f0c34890403f9abe372c0028dcd0012350c00f8c93006e15b401f88668017357c0058dce807f1c5438c8e750cf202dc34a400b881a00146e680071b0e0004208840f1a0e372486981931ae2002c0768e611925002e0db80091a8604146e580071b0e00146e6800b0d361a74356875f030a0a8c2668dd1039218542278dd505560ac46e182951b81002e0db80091a86007c34a40078012350c00f800b036a373c078852703ca1ae434e8007008e01e2003c00b1b9e149c07880111a0e00fc6e48001009a103402980b5000e024c0eb80051b9a00246a1836f00da0ebc23d84f9205606940278d5f0f5e00dc2bf404f822a046441d870e809b002c6e7852701e200146e6843b036a007c22e832903c9011e00380111a0e372c023856d02ce459a023c0051b9a0db4389825d1b9d00fe00380111a0e002c6e78527000a373400f804f0afd001e0058dcf0a4e00146e6801f000e372c01f8dc9009e0fbc649403f800e0fac6e5400787a200fc0038dc8807f00146e6836d0016373c29380f10876103c22c87310e260972003c3d10016373c29380f1036a007c1f880070fc9002e6e88497007e002c008856d008e341a005cdd1092e372c0028dcd0012002c6a1403f892e372c0028dcd0012350c1e8800b8932219c0268d5e800b373c0058d87000a37240048d43007e125c24c8dcb1abe10cc1e98fbf009b39dc099403f8016361c6e780f1003e37440da852703ca00fc35a400b8016373a024c0d71b9e324c076805d000201246e381bd0d1601fc37d8ba31b81012616586eb0ba5002e0028dc9003e00fc3378de1192605e4005403f800a372476e8699062e00fc6e5400b802201d2002c0050016341a01fc497001a3742008cdcf01ce00246a1803d002201246e5803f1b9239847d7800b1b0e059c6e68d5f082204cc801809e807f10cc01f404981ce00246a1803d003e0fbc24b849b1ba2357c00681050d3619f434989fb013e048c6e4840d08f601347d6403f882a0f4c01f40119b9e00246a1803d003e324c7228dc9002200b4208800b1b9900466e7801f192639146e480e70ada021c24b8dcd1ba2427433f869d001b00246a1801f093601e2002c421240a108400290710cd612ac24482c8800b372c02984210002434c1b880091a86007c1e883f10952324c6e78dd3076600dc0768433127e01cc00380050cde1cc40818edd014602846af84990319)) (q (ReplayFast.packedGroup 6 0x26204ecd47012502560498095097222ba04ac0930132252c04a89750126047c04e89732066146c27e897f1a8e257c0ef91350bb502764a580930a121d0c6a387071d4a257a04cc4ab12e1025625880939296025410c809312f902564be80d30656006403f836512fd024e0698023010f17ec3c1407f80fe267451a88f901a60a142558ad480ff2bd415c845680ef0a4c2eb40738a86440a023c9f7008e28cc03b8a6d004601fc521807303da004a039c07700e629a4408808714ce277403a408780ee29b4039824914d101fe03b8a6d0046011c080807314d228cc0ac8a6704920e040094077808e28cc03b81592362299c52d84ab2532004a03cc59d0a0501de8d8807f0202290c52d80471466187c8e74047820201dc533854102aa01cc53489dd14de12d4536860900463c2441e80470f2e08641bf87670efa01e41cc8a4280f306e4124801280ef12d40b8800080e701cc03b8a6d12a6165c03c40778b2a254a039c56900e601dc536855d0f2e1df453781010a8616d42d690870f1101ce32584b50c0601dc537810121fe39546988a430dfa296c1fb807280ef01dc3738101148601dc32281550ad220444a98087246624fc6d3861b0b8e201400a809314660ed40378ccf07ee166c52d40938c8a17940a283c6810f0404521807714ce1e3c009837b2362296a03bc07714d901fe255801280f312d45194075873e0352022c2df05e1010e18585a0807b088c4cf4039844622fa01ac055091d005601e8043007a011446e801511c600d43218038808b011403a803d13ba237c47180778c1614e4080407580ea011601e8645243e00e687f8038807b239401e8079008a01fc03b88dc80ff00544718039002a12c44714077a43e00e201ec8e500ee235403c803c80ef12ac3e788e3008a00541cd846d11b9011647180d5002a237201ec40d11ca00f446e89a901a900e646b810111b6180c325804511ca12d401c88d3010e23549488d3111b1011646b810111b6010c46a91b111b24a4403b4039896a040403f88dd008a00e203fc10100fe2364325859a80ff236c25a88d30c96235c28091c911aa01fc46e912f0726159c4128085055d021e03f88dd11ae181402188e511b61f3c1bf805511b214040cf87391c7e476c46f85451f0648cc2d986370632464c07786a080ff010c4728079008b005447188d3115616740224079896a238c304861d0c2601d601188e2807b154401cc8dd002a238c01c84ab11ad00e646e801511c6235425888dd007a00e4469403d802a01d201cc8db0072193446c4039802a46c447140158c1e0054307803911be040401182c111ca00f478485dd0f3900d603c88df097a170401a407980f2234c25f807911a62354471823f071212ec46b407991aa19643b5879d096244fc4714077896a234a00ac8e30072005446f403982021504471913f0f2e1e543be8e3f00ee23942da803880ef182c023804311aa0e243c788d6807b238c304803d118501d625a88e280e7428c918407191ea23f41fb88f080db27bc2b1406b84aa3112034cd051a16094c62640618c1a1f0202ac0610ca201540aa406180c21f5a033c681135a285410f8a768083057c0204063908a301a004c75900110186030805500c61f9c13d8025067608da031c4df00490186276862b0bea135a02ac0550166331a02ac5850802137c04c84ed02b202cc3d581c90c6241d413a8f2e80a31464819404f853a0c340d3404d8b56207c70a83dd1969012e0f0834b0a5d012613b83270625011e080802321bd011683984f709da235c06888d88087010c32285d680871b9c47187cf13ba237c30580230c221e5c3d087070796234408082cd0c8a0d1418c8a8b09f616cc2cc90cd11b900fe6ed8630807b040416888aa806b2b2c46e88d70c8612d446983871c5a36dc46c4015820200d47c188dd0046183c1858db30a8227744728f090f2e1df43ca8e3f007216cc30490df1156086c30f85fb0f9a00f418c853309fa083c7058d09061a35d4139801508c204342f8403d93ba23946fb82ff0c5e12647074039a112092a01ac101043200d446e8541107a277447240358c1e008c1858c2f0f9e151489789dd00b2239478487951c7e00d42d9824b06320bf41058472806b44bc02c854500d2160c118836f0bf211d441d4017815a0a72009ca4f00720fe44f98017166a1804009860310a600d459b86d10c9624fc01e8319061e0c0c3f68499167209b429e863f167a16d420b403d802e2cd40098035166e00e4184890f131a00f425a8ad3076a01bc2cb8cb6807b004c3258035166e007c54d8339167a183459c85b50f820b342eb403587f227cc00b8b3510a643b48978f8306e600d441d8293022e0c5201cc8190025005e00b898d04462b4c2ce9285167100de042881c806b004c016c64b0bad007e1fc893d13e5005e25a80139676008c2358b38802316cc20b400d91161dbc37a82ed0bd20b72004c8cd11ba087c45c40018012447c0028007096a18141e8882f0002286400b800d004607ac03e856f003e00b44ad80131a1a311c68a8ec300223b84018866f0066015403b84a90006047c4ca402d801a002400084b5223e008c03e856f000e096c0bb8caa803f00244178005143207ac41d8e7d05f9004e0048007001a008c000855107a2004c64f8ec30d921de42d34013801a) (ReplayFast.packedGroup 6 0x6ac67f84f9016a348c04e87df01721f7205ac08d0122022c0478d210a4e21a42ec8882809f012404580910886023c687830d1a3a06248d880890a46348c3258da320e618c402781951a2233fc1a188290a0220aa053c4430c060234048808b011e190c8f78df309fa16cc315819519fe02743ef87d903e21faa04ec0910116053424c8cf88103012405a8443033241ca024c0490c9602cc0468091011e02d46b982950bad013e6eb808d012221dc43285ff1ca2404a024c19b20e5007e00f84b10102012400f84f503f21954171804f014e44cc42587c28103200c4508823003e020490f88908103022c047902120b236d2024c823003e07e4583801f0f460b340fc8655011a0244045808f10061fec10f828901d61b642f787451b2e21cc20e84d8803f012400f8081013a05043f7409d803e01240408873104602742968860810312e404080bd0122023406384d5209613f425590f310c9031e32786030122022c3a58729096a12ac4198e55108e115420d40bd817a031c40584fb10b5031e048808d1d2e0e0c25a8808817b024404690130e921cf474b864f0c06142472a87d9070612d43e940818972193c301880d0fbe12ac25a884f106e047c0408e5510910206048808b0101007e024888710d212ac25c8047003e1f8c04ec11f2091020622a83830906495c20c404989de1ba4046809102aa063c02481f5207e40d45f8833b088e139203dc8912042228201dcf2d054100c627c8607006211a473680c71d5a08d2018c4ad095224f40188469040e13e401d80c708d2181c03d82a100a6423483a83ae80f701ec01d80c700a611a4303908d01660eba03dc469006200ec4d48607053e423431580350b9a01ec1bc830b1f5e0b94131807101020bfc0a4849908a213c2040c2fb0162286a03dc58909360324180403b8062031c2348607007602f474380810a9d00ee0188469040e031c30381691d0d00c609690f508d2181c01d80311d161eda018c03106060c04303848b06a218aa01dce870062181c017854b091618ac01d80cd060100ee743854b005e01ea018d0f5018e11a430381470076015c1ba83af006202068678f368077129c0a390f5018e26a4234860709f204b424d84990196033c2338da300760a7c15090cf0d660d6c04e830d05f900ee0408657033a065c211828f1c0a0e5c6ba8e011962382c7078d9300fe00ec07485af099a04f46b68a30819f181c06780b30811033e0a380c708d2181c14f8e87106209e490c40cb825a13e40a380c708d2181c065815d09c213ac90c8197219e0a7a066c07b01930d4418140c7895213e44d482c8813b0a540d3835f013a0ef2040d1670dae0202021c1470056010c6e2406b9c9a277432290db0672483424c830280d301a40358c4304b63402035c26100d5031611183890429030639980dd0c7a0af42ea40bf817e03046c2825f1b15030612a82511b1902fe6c08d7f04b2360a05dc6f51c5102de08f8362816b41cc01284ef248d028e11182f3030e070c379409f81420052038c8fd013e180c0388c6d11ed01c60518019120201fc04f864b0c0643fc47988131a620d5c47a807122f5029629281548147027c051921f0c960294897837f120223dc04f859b02b223d403890ff22f623ca052c0a31202027c32588fb0b36056447a90ff11e2355c0e740a38faa028c39a88c4814709fc1b0809e8143088c039409f91fe027c0698019222a240204fc8ff0046034c06a89dd11f6182c3094073814612ac03988b9014612d4049809f0c3a02842aa88b2813f028c46080a100e622e404f88b1096a12c404984ab116e0e1422a88b320ce1c6c1f383b7014a22ec40c85c10ae63aca052c07311720e1432c8ec10eda0fd43a08885033e22d2050c0a30c9612c425a90ff116e024c45980a11182187405240a180e622e425a80930b1e0282052c09f1162115403988b90bfa19341e491ab1e4207a445a40a3917e027c03988b924b223043228da30f0a08fc050c9dd1175027e00a8813117e250404f88ad102622fc03988b90046185c3d08707002a121445486bf04324a1445e409f80e622e40148073117222f42a0861f104213ec011885b117d01ce90f8007800e192c3028e55116e001c04f88c1117a12d40498073116622c46d39291110a22d204fc0a10146001c325809f096a15840498073116611f41c18e891161028e45e8073116617fc3a0927c813f22dc30e80070c9612d4049807311661f2c1bf809f0bee151c2a2855f1176209445e80a108fa1ce471f91db09fa140425288b5093a04541ae91ab1161028603988b308c622d48d88006813f001c32580731166027c0cf859b1169027e39d875d000e22dc25a809300e6027c458905b20de274c27e85010d1a22d204fc0070c964332039c9a9000f001c0399243118101ce31680070f9601d2003c8bf000e22c4302809f118219144ee88bb0c163a6c3cb877d1a6222d472585b300e622f204fd259117d001e45f911d118241043ce87730c12131c8d7839d1176008c7ca800707e614f445e83b70b6a15d201ac035081502760e38760813305643d840958a8a181449f806d08e5024e0498099115d024e04a831901260c2482b4099812612c404e895f012a0c64049897503be02644bf8d9712e612ac4ba894b0c8e25c204cc09d12be024c4a586430a56))) (q (q (ReplayFast.packedGroup 6 0x6e1c58a3b0c022bf4000807f01a61e9c3bd85de800f18c42878228800b270c000c93d00d6001450c80950676001c121844f24660c2c00080d4800f12e403584c0800b01ac49f893d0c0a28643f685f70a8e15143598005045e20ec1639177028e0c0c00384b90069001e0218351096a2092002c93f0c0a28643f685450d66151c2fb921f00620094035893d04fe00142b3837f011e0b9416f8091015a00cc02983a700ae006c03b90610e4a129438481fb0262206417b83110302013400385b700d207340d980470d6e047c69983250e861aa40ab825b04c234ea003c091243e024c00380b10e721d1405e846503be042c4b690e512c502f605b8046816334cc0cf810b12a10136002921f0162013404940b18d8201340e68071023e011a03bc00500ed02b6002803102b205b2047c5670a8a151c150898300a645dc3aa4077904a192c06a4035943217dc06a8a1d0bc900b68aa80348037006c50c8605016a01ac90f8013031e062c2f2893f20b6035436d90730c9620642a386b30856066c30d883b059a3ae414f80c90189006e047831506220c6474f801b0f2e1a9c3dc8605016a487c00980ad017a192c01680770c360a54058856710aa031a05ec07d0c8242ea056c7970d4e1c045a8864b1d4a186c48a401b8c0a006c1be8a0c80370304117801b015a0a7a00dc01b0a7a03041178562803709b4060822f0656006c00e808f0efa286430280b5017a01ac05684b10542004c16690730ac6192c19885e50ace186c04880c501920c44058888e819317dc18681950daa12640e640c5802622cc4cb85d10e0903060628a1901821d5429e877d03160c5413680bd018f192c03b84b502d9031650c80c10eaa151c2a4808f0c1e0e8c02140c19432181449f86c2811f023c1178f82811f023c2a28a190c0a11ca05ecb0b169a43f459840b580d602d45519259154902d655280bd002602d428091b1153102d605a8a9f154a14ec2ab860d0c7102f64b0921f153a02f41118a20817b12c455186a70f2e1d9c90f8a9d016a2a7c2c680c4816b02d455180bd243e2a745108aa100461a9c3cb876701824412062d105154102d605e84c311d2288425f8a871542487c54e896100de167411191050ede1b3c133823b016902f64ee8aa1154a187405e9115154502f605e89608183088c4b040bd82aa12d45438827012a2a742ce80bc816b2a8430180b5153a02f63c98a20816b15140c1916e814f1bbc2f78394813b376c32280c08123396c75a8566811f08b410b40038006091a046c00307f5022e001868481130e2411180c50bda17bc2ad8ddd0901021e16c83850eb502060e980ae80eb01ac02a405f897201c202ac05f16d6015425a8ae680bf299402f8b610c1e0154573887900ea2ccc93f84b71239017e02f8a011409017e011805f16c20cac10c90b9010d017e02f8031166501564d0805516d6167c30b87970ece02045b08a6504460222040c05507a2035202aca65010201545b04089a20a2da202ac64b00aa368c5994081897212ac599921f16b224744d08d47155a299403dc1df023e01b4352866880db047c08e405f94ca268402a8a651ada2daa02ac9a10c9612d457383870b3a028c08f861b123900e60368039127a23ba024c38920d649c201cc01500f624a4040804909f60154322803900bd015600a807b00aa01b40248e110f0e04ec2e7408180da01543288081121202cc3c383ff00490206498807b1252015448d83f724423a1203dc07b02b2242203dc0551236487c49189310c42005430087f107ee1eb43a6828b12263f7403582d480db00a44e1892880bf015448d8621002a0d04300892305aa1a3c31187ad02361bd43a681d92435015602a91651269015602f89c300aa017c31687f1084a164a02fc05500920052027d14521f9012648489291262013c0248912809f24a449889090c3e1504018880f0d2e0e1425488fe809300e4738400380be0204036884d00921e5c3938003009e2172001c76700f6017c040806d109a000c01184bb1082196409387e880f7017c040806d109a000c01183f910020d4c03d406d80be000c011806c8103017c0018023010201b60369020810302041fc880100f6000c01186170f2e1d1c046809120260154437408181021e5c02440818e8e13cc046809100aa21bc82990130c0e217203dc03110b9017e03d805f011a01ac452800320821e5c3a3888d0122487c02a8883209621ba03dc00300be023403588a520821e5c3a3888d0c0a0224048832b243e220c825886f084a0cfc0ed405f8006008c02f806da3521dfa02fc00300d601ec3f4861f0bf6020402f8f911129017e00180230122022c04786050a8a3e0c126806d081237b402f8d2480db1514036912f1f061814001802301120244047837508ee102c1068dec8103000c035807b0fd2020444a809d0f2e410204ec08d01221d1c02a886b2026412c42b841f10f90206001860f07d101ee048808f0a8616c2027c0910116410a024c6a70005007e2fe86228007000c027801f0db21dec90f807a803f000c0248803009e007c416808b243e224489287fa809f000c1fc88030093000c044808d0122023c4508fb5112205642ec887309de109428b4003803e12c40aa8813097246c492080490116020400191b1011a02440478d0f08860c34053804f0dc2) (ReplayFast.packedGroup 6 0xa649e802880af008c2ff806b16f22e3c755800f22ae0422014c023014a2de490f80230052000a021c58f0031008e021802300020552021d21f004701ac01186a70f2e1ecc2574023804600c4014403b86fa015a011c06b0046010c4f28349004601ac2a64033838e1bac3ff402787060062001c00303aa2ae2001c027009a000c0078621007600e453a8285006500ee2568b430006003c23186210c8a02a458f8afb17061a7c72987a909fa1e044ee863b0b660a32001c0651572000c3228027970e013c013403380622d0a013c0330c3a05540188027087a3d6a013cb7103be24a453a84ad087a075c03880330682009c01d87aa804f2e0c58f863516ca178408d8e53004d00ce0198319062206046cb800f16e201c405c8b4280772dc455c84fb0302063c0c58071001e01ec1a282cd00f2284c0599075085a00ec3ab842880f71c0437f87471c7e47d4269407990e22ae203bc61d0a020a443d385e123c501d630087a680e3149427e9033045501a6002823280c731ac2668cba80bf365c0074003800634c202ec00308e5016e001837880af000c5064055800614d2025c00306e900f6001862a805f000c2fc402b8bfa3c72013d185001d00760c7800f807a351c0078055144600644b1802b11d60074255803c803b02d4013802e801f0074007804f02aa00740808951007a12d4018801900f2293200ec01d005712e401e401d809e0fe4015804b0062007401e84b5003201d430e859d0645007600e80750c3a0a144c5404b809627fc00e803d096a12ac00c808113e1012e2a8802a803b012c014801c809700f413f804b10262412025c8c9081a246401889050c3e243430086610ed200ac0508d028057013c0258057000a00ac01e89990c9627fc018861b165a01ec48b402b805600f202bc9fd00022d4a02ac4b50079012e002899900961fd4029c21f05a6180441f8e388097000c01e827f231900f601e806b24b2015201eca63000a2d7c01e804a803f187434b80bb003d012e5b3800516be01340258b151ce200c4598404f800631b2026c00303b5012e0ac8b5f008700a4016c003016613ec01684288083000c72a4035870e0062017c005154d00ae25a8018804f088c057401d800a245a007c00514b9000e0018162801705fc1324003801e002c00185f30936161a005c00f00160c041a68302801f08ec0058341059a180c00e834d06b20c1417c8027186630045f481b3005600e403981370d4e1a743ce86b90d9a003c134402b8c5218940a8814d175a3f1c2134027803a0be4005830506b2181430180230072009c119884517e62f7c0a8814d17363f1c5e9401d985e008c01386050c0608cc031400b8f7a180c00582bd05761592005c0271d2a283c5048ba5001612dc00e8a0f141205d43a7401d803218143038c2b17420f841ed8c25184e0eac1b782088017181411986290c060c2c6cf8bb917f2116c01a80088007286400180fd001600740158ba50df60af4187402b87520104624401d800603f4013862502ce39ec792801d05d209f4840400b800603f40138a0b02d603643128a7c800700ac01780030015010622684e68017180c01386290c0a08cc5dc8d9f0616002422d800b01fe2fe401ac15103be2f941aa84992281002e84c82fc80070b9c0058603005e1814013823305c200ac3148607006a01f401c88451736300c603805d21860d345f983031812054c0a382b317a6010494184990936302c2168c13181a13a4001856f187d00d601386050466008c60a80270c0a019c0118bad004600ac60f834104a600d43e3889303820acc40b86c50df20c7a01ac5b309cd00be013802b25160af475783051e46181411981430296181430184b702ea0a3c60f8bad17b630545e68be9020a030a015c027006a435415d86050c0e093c00e802b005e010c25b812f00962e6c5d0800905f2430c5ca805b1731012e25b8027009a008c025404d804e1814301884500722ee46038bd302a6053c1ac82f917b9012e15d8605185e305417c90c30b460022021c6050c4a180c3038019051e0ec461c8bad104a0f5c61e403588a603f400e8083096e39ea00dc04f21c9006600d84b1006a0064009801b008e034c0254019800a006400d80d3008628f456e804b933a0a1403840438096006c0218ad10a02351c05a87f70036034c0294043800a01fc025801b01a6015c026883500be2a244ce809315c601c4111804280bf351c00d404d80ae0134002807f003620644ce8093060e01c408f90470ff202241fa81df0f0e2a1202bc04b0fee28c402b80d30a02006c029c76300a5015e02f801a809b0014025801b009a28c402b805f9a8e287a02bc50100fe006c0698a9100a71d74138805e809b01fc3fb80d3009a275c56882250a02188c3d386f50e8a0bb42f785e309a62e2c148404d80fe034c0268071023e1e644ec87f903be006c6a389ca809b12e400d404ba362006a021c1df0bfa1d8c7ad8c95225639c4380875d063a0c6c21a804b011500d6255801b80361a9c3cb85fb0eed00ce0188154803700cc90f807f1476006c4ef822501a6129c56d868f09661d9200dc033243e01fc00d8ae501a6107c56d846318da009c04c9275159900ce0aa801b15ca2bb451d860101a6000400c8b010a021eb43a6803307ea1e1c2d7403380362b947ee803115b5)) (q (ReplayFast.packedGroup 6 0x174c2c080be805701fc002801500d629dc306803300f200540358a770162008e11c8080802b00f40278045005601ac7c3800300c6011c01180150296077c02580371901008e005807113790056005808304320054011806b008a04047c385fd00c61d8c28387010d7e021a041c0450b5100ae080822100560114942402b80d63e1c03180010106011c015801480df14047514063800a002c0498101012a00f402280a3006a44dc3b687410016028c0cf808080af011402b4051814e179c2f490fa807f02a42e7403381524882014ceb900c5009617a8062804705d4031400380c605ec02780b30006430c04485d6800f0fcc011400380c605ec027806b0156022402080ad0166001403784f9004a06540038311062a00cc01482c50e2e2f1c01e8002803b06043cf801c800f02b40034023807e008a01dc00b0755008e028803b0045014665e8e2500a2386a05ac06b00b9009e0518035004e0272059c1d5130d02c60ea87f2815f075422d40ad83aa1b82000c4bf000102ae0ea8fe08153192c00040a583aa259a051c1d5016902860ea8a92813b075454a409b83aa2aba04cc1d511cd025e0ea88ec812b07544a4409383aa2892048c1d51561023e0ea8964811b075455d408b83aa2b02044c6190001020e262800081030004012907280ff013c023407989720002031c8190001017602e800100c641ca037d0730001018e27d802513121884231927500c5019600b8ea280c700144d6405d8016265a02cc005131d003e010800e80af00d4051400f89fa1404012800e80ab204c000403d896a000201dc03b007a331201fc05700aa00fc0328cb880af0164660806f1991008e717805d19a5000e011805700c601e401d800318dd01e670f84cd1af1018e02a803f00c5015e02b8055007e32fa02bccd10076388a011c079065e015c011405980ae016470e407d80021804188801d16de01ac4098b73039e2c5a03dc11f00da02aa03ac04b04d501c601a85ea80730bac046403180e21cfa016c027033d003e00e800e804735f471b84cd1c65002e4d48000800f072401c4003999a13346684001809e0554035804f010201f40c08001005a000c0498501006202e405240038002008c30e80030e8a01d4005400387ee412c93880310025000600080030bfa00b403f80070046150404083f723660604011803100f61af2040c01d00fb001c188407b88c601ea008c0110a2501e666a85c918e101de03b8d991b3a014463e407780ee01640328c8080ef31ec02a8d9a80e31ca494b401987720062037c3d3003101961ec801880bb0f5c00c405987b6006202bc3e1003101561f2801880a30f7400c404b80de0062024c597003101162ce8018807f0f7c00c403d87aa006201dc3e3003100e6264852280531324203400f89c6003a012c4ef001d0086238800e803701ac5a240118aa20d5a005c007061e09b4003800b1b2e003c035804f0062023c02380230002000c2a0807906221e1c0c0801b0141002e003804f00d600942bc8310800f00c449e800b000e0a6c14f809b059a26ec016804f0632008c000861f000600443eb800f062a0604014803b07ee0122008c00b000e0a6c87a833d007d001e0058011067a00048868ddb000d005e22a80188023013c10c802d00160c6401180010152000c008807d062a06040c7800f005200e4049807f014201d42da8ca08023002c3eb800b127a0c64027802d0432008c00080a90e3a000c4dd800f004206040088017059a00a401c803b9c72025201cc46308fd00a64dd801300ee01ea010c00b062900460058001221a147402e820b002208f419b850e8023170c1e6858a8017002c18687ab00220a5416680230c3e0c340058319127a000400181a7034613e4277811b001e008401480a1048a023a014c1ff00ca025404480b480430044000800305ca008c04b826d063200a401c807d0166183401040398016004414a830d034e025c1728627047a170c2e7402180fa00840594029867a0272008c0230002000c2a08afb04da00442e9400b80160ce449e81d70632000457d809101523d6a005c1c700520b7c1728a1901ba0ce449e8055059a0c640278001000602a400581ff00ca167425b801880170004001893d004602a401880570f0e07fc04080650446002c2d2823b00a201f43e880ac805300a449e830b02f600a601e91090052071c49e8045007207ec37080f7006601ac011861f000200c40168071009600ec0be404b804a104c02c804b076501c60528285014101160f78001005a0114011803100ae01c4718800f096e000c00c80b1075637f46fd8ca91bfe0f9426583f7112e0292038d1090251015e09c820e808b071c014893d02f22c8201ec0010586011414d801703263f6a014c6510a6e00f2011c04d006200a4011838b001d00a6011800f1b2e0c64014808b020201ac05486870075008e041804f02aa01ac03884c9015e040405c818120a200a4045806b01521a1c02b80988007008c0014039804600e203ec02300f902ce01187c48163008c0ee40af8046455a056c0230c9102a60118eaa814b008c58540a18046292204cc023164902560118a968127008c58d4091804628a2047c02314ad022e0118abe8107008c5a6408180462b0a03fc023165101ee0118b5080f3008c541407180462e3a032c02312d5) (q (ReplayFast.packedGroup 5 0x1e401d8001006e00fc003857b092600ba000c0010012003c001800d008a1e4c005400980d6000c0008079002200d4004892f013e007a004c0810006047c00880090002015c036805d0eba013c24389a4802301e40018009000224944d3804b00f6077c0278b6c8017002c5a3400f80162cfa006c00b132100260548041007a013c0058009014600d4001800d0022005c005800f0145004600580a9014600d405080910b9e023c04085b3008a1342006c00b0012028c01a800d014202440408031033d00360058009014600d4006800b0146000c007c079016e0262006c00900d6002c05180350102002c051802d0e7e1ca494b806f011500060068001000a002601e80a90016028c0358081011a013c020809b013a009c00b806e800301e400580030012003403580050002013c008801b16e6077c007807a8023002c30680330022004c0ef8022802300cc036875d0f7242ec18c807d090e0202000c00500d60004006892b009e00f4005891f122202043cd8501120e0044032400f807a012a004c00d0006005405a807900e60014052808100da1d74027848713450006005800d0006002405a807900d6001450a892b00360234033811f05a60bcc37886ed0d9a1c045848b730002012403a40098006003c004807900e6047c0284009800a0074001800d001e01e401083190012047c00c400980f2000c006860100122334169805f10860c3a00cc01d00060034007807900420c6400c80a9003a000c006800f00f2008418c8601043e010402f89e7039e2842010c0330c1a018431982d30f721eec46686ed0ee2047c17782f30bda097c8cd401d801e00cc306800d0006007418c8005015e01e404b811f0f7d0076002800d000602bc0078079012e047c00cc2f30de61d04880805e801f003c00ac00b001a0162007c00d0006002c051861d000a014c4fa400d801a000c00785910c3a0c8a007c00b00aa003c00680030c02260404081cf13250036001800f001a002c0358996801f000c007800d84461644006400f800601e4039806b00ba00f408f80330c1a14fc02180351a661cfc39c876b0ee638fc2ac85750aee089c00c908f007218ca001c04f0016018c035800300ba18744a7803d000a255401a85c5008e01e403981df223636dc0074003807a01fc02d8079002a001400180b1003a01dc0148085017d00760158015000a29c403c805b003a02c40358a770afa0094188802f030211841088020803b002c0028015016200ac538806b14ee29442c48025003a0c4202dc079005600540028a71000620540278493079a011c058807100b631dc2db833700d101c60018029010a) (ReplayFast.packedGroup 0 0xf4002804d00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31513 : (runProg 6 (evenMask 217) (s31513,get4 s31513 0) p31513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h90 h91 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31513 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4239 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5288 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z6342 u116 116),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7746 u28 28) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z189,(R Z4658 u117 117),Z189,Z189⟩,⟨Z1077,(R (R Z5414 u90 90) u117 117),Z1077,Z1077⟩,⟨(R Z2161 u46 46),(R Z6791 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3378⟩,⟨⟨(R Z386 u104 104),Z4848,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z5707,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨Z2404,Z6946,Z2404,Z2404⟩,Z3615⟩,⟨⟨Z599,(R Z5138 u84 84),Z599,Z599⟩,⟨Z1720,Z5856,Z1720,Z1720⟩,⟨Z2658,Z7400,Z2658,Z2658⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4300 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z5342 u90 90),Z877,Z877⟩,⟨Z1957,(R Z6454 u28 28),Z1957,Z1957⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7806 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z270,(R Z4715 u117 117),Z270,Z270⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5613 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 Z2230 107),Z6822,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3428⟩,⟨⟨(R Z461 u14 14),(R Z4885 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1578 u27 27),Z5742,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2446 107),(R Z7022 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3663⟩,⟨⟨(R u78 Z693 78),(R Z5171 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1754,(R Z5990 u28 28),Z1754,Z1754⟩,⟨(R Z2687 u56 56),(R Z7491 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4499 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u27 27),(R Z5365 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4767 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5649 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2286 108),(R Z6861 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3498⟩,⟨⟨(R u107 Z526 107),(R Z5066 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1606,(R Z5775 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z7096,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u7 Z725 7),(R Z5201 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z6066,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 Z2856 120),(R Z7568 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R (R Z5393 u90 90) u117 117),Z986,Z986⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,Z3323⟩,⟨⟨(R u7 Z335 7),(R (R Z4795 u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),Z5682,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2342 u125 125),Z6888,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3534⟩,⟨⟨Z577,(R Z5117 u84 84),Z577,Z577⟩,⟨(R Z1653 u94 94),Z5827,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7224,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3762⟩,⟨⟨Z778,Z5257,Z778,Z778⟩,⟨Z1831,Z6182,Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R Z7621 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4267 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z5293,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1922 u117 117),Z6366,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),(R (R Z7754 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z194,Z4670,Z194,Z194⟩,⟨(R Z1097 u30 30),Z5590,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z2173 108),(R Z6801 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),Z4857,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1430 91),(R Z5713 u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2417,(R Z6966 u104 104),Z2417,Z2417⟩,Z3620⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5147 u84 84),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1729,(R Z5864 u117 117),Z1729,Z1729⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7418 u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R Z5350 u90 90),Z885,Z885⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6546 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 Z3205 126),(R Z7821 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4751 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1137 7),(R Z5628 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3439⟩,⟨⟨(R u78 Z477 78),Z4892,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u93 Z1582 93),Z5752,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7043 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5179 u84 84) u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1758,(R Z6010 u104 104),Z1758,Z1758⟩,⟨Z2735,Z7500,Z2735,Z2735⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4523,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u27 27),(R Z5371 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2019 71),Z6724,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z322 71),Z4776,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5657,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z6867 u116 116),Z2295,Z2295⟩,Z3506⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5075 u84 84) u90 90),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5781,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7105 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨(R u71 Z740 71),(R Z5207 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1799 107),(R Z6082 u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2860 120),(R Z7589 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z995 u28 28),(R Z5398 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6762 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3333⟩,⟨⟨(R u7 Z339 7),Z4828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z5687,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2347 u125 125),Z6892,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩,⟨⟨(R u108 Z582 108),(R Z5122 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u1 Z1663 1),(R Z5834 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7275,Z2613,Z2613⟩,Z3778⟩,⟨⟨(R u78 Z785 78),Z5263,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1844 u44 44),(R Z6226 u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2944 57),(R Z7632 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4288 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5299 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z6382 u104 104),Z1928,Z1928⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5600,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6807,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3412⟩,⟨⟨(R u65 Z418 65),Z4862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5726,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2429,Z6986,Z2429,Z2429⟩,Z3644⟩,⟨⟨(R u78 Z679 78),(R Z5152 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1738,Z5954,Z1738,Z1738⟩,⟨Z2670,(R (R Z7448 u28 28) u104 104),Z2670,Z2670⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4474,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5355 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6566 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3232 u64 64),(R Z7830 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z292,(R Z4757 u84 84),Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5634 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z6846 u28 28) u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3446⟩,⟨⟨Z493,(R Z4899 u117 117),Z493,Z493⟩,⟨Z1588,Z5766,Z1588,Z1588⟩,⟨(R u108 Z2481 108),Z7069,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3691⟩,⟨⟨(R u7 Z710 7),(R Z5186 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z6029,Z1762,Z1762⟩,⟨(R Z2744 u54 54),(R Z7524 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5376 u90 90),Z971,Z971⟩,⟨(R Z2024 u104 104),Z6735,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z327 71),(R Z4786 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,Z5664,Z1184,Z1184⟩,⟨(R Z2316 u46 46),(R Z6875 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3517⟩,⟨⟨Z551,(R (R Z5080 u84 84) u90 90),Z551,Z551⟩,⟨Z1639,Z5788,Z1639,Z1639⟩,⟨Z2560,(R Z7153 u104 104),Z2560,Z2560⟩,Z3750⟩,⟨⟨(R u71 Z748 71),Z5241,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7594 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4002⟩⟩,⟨⟨⟨Z162,Z4642,Z162,Z162⟩,⟨(R Z1044 u29 29),(R Z5403 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6777 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3352⟩,⟨⟨(R u7 Z343 7),Z4838,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),Z5693,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6896 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568⟩,⟨⟨Z586,(R Z5128 u84 84),Z586,Z586⟩,⟨(R u65 Z1692 65),Z5841,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z7322 u28 28),Z2630,Z2630⟩,Z3787⟩,⟨⟨(R u78 Z796 78),Z5269,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u108 Z1859 108),Z6270,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2948 57),(R Z7713 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4295 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5308 u117 117),Z864,Z864⟩,⟨(R Z1946 u46 46),(R Z6409 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u108 Z3116 108),(R (R Z7789 u104 104) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4702,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5609,Z1114,Z1114⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6815,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3422⟩,⟨⟨(R Z436 u89 89),(R Z4879 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨(R u107 Z2438 107),(R (R Z6996 u28 28) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3651⟩,⟨⟨(R u78 Z685 78),(R Z5166 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1746,Z5970,Z1746,Z1746⟩,⟨Z2680,(R Z7469 u104 104),Z2680,Z2680⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4486,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6622 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3257⟩,⟨⟨(R u7 Z309 7),(R Z4762 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z5641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6856,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3471⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5060 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5770 u117 117),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u108 Z2499 108),(R Z7080 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R Z5195 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,Z6042,Z1768,Z1768⟩,⟨Z2840,Z7554,Z2840,Z2840⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,(R Z5381 u90 90),Z977,Z977⟩,⟨Z2052,Z6741,Z2052,Z2052⟩,Z3318⟩,⟨⟨(R u71 Z331 71),(R Z4791 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R Z5668 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2321,Z6884,Z2321,Z2321⟩,Z3527⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1649,Z5822,Z1649,Z1649⟩,⟨Z2584,(R Z7192 u28 28),Z2584,Z2584⟩,Z3757⟩,⟨⟨Z765,Z5250,Z765,Z765⟩,⟨Z1824,(R Z6130 u28 28),Z1824,Z1824⟩,⟨(R u57 Z2935 57),(R Z7607 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4007⟩⟩,⟨⟨⟨Z166,Z4648,Z166,Z166⟩,⟨(R u93 Z1054 93),(R (R Z5408 u90 90) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2128 121),(R Z6783 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359⟩,⟨⟨(R u71 Z363 71),Z4843,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1375 91),Z5700,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6911,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3610⟩,⟨⟨(R u108 Z590 108),(R Z5133 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1700 65),(R Z5848 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R Z7372 u104 104),Z2637,Z2637⟩,Z3800⟩,⟨⟨(R u78 Z800 78),Z5275,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1885,(R Z6310 u28 28),Z1885,Z1885⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R Z7741 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩,(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4247,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z5290,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1919,Z6350,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7749 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4659 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R Z5417 u90 90),Z1079,Z1079⟩,⟨(R (R Z2162 u44 44) u46 46),Z6793,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3380⟩,⟨⟨Z387,Z4849,Z387,Z387⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5710,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2405,(R Z6954 u104 104),Z2405,Z2405⟩,Z3616⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5140 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1723,(R Z5858 u117 117),Z1723,Z1723⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7409 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4307 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z5344 u90 90),Z879,Z879⟩,⟨Z1968,(R Z6486 u116 116),Z1968,Z1968⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7809 u104 104),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4716 u117 117),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1129,Z5615,Z1129,Z1129⟩,⟨(R u107 Z2233 107),(R Z6829 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3430⟩,⟨⟨(R Z462 u14 14),Z4887,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5745,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2451,Z7024,Z2451,Z2451⟩,Z3665⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5172 u84 84),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,⟨(R Z2689 u56 56),(R Z7496 u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R Z5366 u90 90),Z940,Z940⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z319 71),(R Z4768 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5652,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2287 108),Z6863,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3501⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5069 u84 84) u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1614,Z5777,Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z7097 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u71 Z733 71),(R Z5203 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1791 u43 43),Z6070,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2857 120),(R Z7578 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4585,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R Z5395 u90 90),Z989,Z989⟩,⟨(R u57 Z2089 57),Z6757,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325⟩,⟨⟨(R u7 Z336 7),(R Z4797 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1223 120),(R Z5683 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2344 u125 125),Z6889,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨(R u108 Z579 108),(R Z5119 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1656 u94 94),Z5830,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7250 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3763⟩,⟨⟨(R Z779 u14 14),Z5260,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1834,Z6186,Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z7622,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4271 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5294 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),Z6370,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z7757 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5594 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2175 108),Z6803,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3386⟩,⟨⟨(R u1 Z401 1),Z4858,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5715,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2423 u43 43),(R Z6969 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3632⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5149 u84 84),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1732,(R Z5865 u117 117),Z1732,Z1732⟩,⟨(R Z2665 u123 123),(R Z7421 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R Z5351 u90 90),Z887,Z887⟩,⟨(R Z1975 u118 118),(R (R Z6550 u28 28) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7822,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z289,(R (R Z4752 u84 84) u90 90),Z289,Z289⟩,⟨(R u7 Z1139 7),Z5630,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3441⟩,⟨⟨(R u78 Z479 78),Z4893,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u93 Z1583 93),Z5761,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7046,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5181 u84 84),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1759,Z6018,Z1759,Z1759⟩,⟨(R Z2740 u54 54),(R Z7512 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z958 91),(R Z5372 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2021 71),(R Z6726 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z324 71),Z4777,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5659 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,Z6868,Z2306,Z2306⟩,Z3509⟩,⟨⟨Z546,(R (R Z5076 u84 84) u90 90),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5782,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7126 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨(R u71 Z742 71),Z5235,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1805 107),Z6090,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2877 u117 117),(R Z7590 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4627,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u28 28),(R (R Z5399 u90 90) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2115 121),Z6771,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337⟩,⟨⟨(R u7 Z340 7),Z4830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5689 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2380 126),Z6893,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3551⟩,⟨⟨Z583,(R Z5125 u84 84),Z583,Z583⟩,⟨(R u1 Z1666 1),Z5837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z7276 u116 116),Z2619,Z2619⟩,Z3780⟩,⟨⟨(R u78 Z787 78),(R Z5264 u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u108 Z1846 108),Z6238,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2945 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4290 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z6390,Z1931,Z1931⟩,⟨(R (R Z3093 u28 28) u64 64),Z7769,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4688,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5601,Z1103,Z1103⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3413⟩,⟨⟨(R u65 Z422 65),Z4866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5728 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2430,(R Z6993 u28 28),Z2430,Z2430⟩,Z3645⟩,⟨⟨(R u78 Z680 78),(R (R Z5153 u84 84) u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1741,Z5958,Z1741,Z1741⟩,⟨Z2674,(R (R Z7451 u28 28) u116 116),Z2674,Z2674⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4475,Z35,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5356 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z6594 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3233 u64 64),(R (R Z7835 u104 104) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4758 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1146 7),Z5636,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6849,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3449⟩,⟨⟨(R Z514 u27 27),(R Z4900 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1589,Z5767,Z1589,Z1589⟩,⟨(R u108 Z2486 108),(R Z7072 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3692⟩,⟨⟨(R u7 Z713 7),(R (R Z5188 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,⟨Z2825,(R (R Z7529 u28 28) u116 116),Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5377 u90 90),Z973,Z973⟩,⟨Z2035,Z6737,Z2035,Z2035⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 Z328 71),(R Z4787 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,Z5665,Z1193,Z1193⟩,⟨(R Z2318 u46 46),(R (R Z6876 u104 104) u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3519⟩,⟨⟨Z557,(R (R Z5081 u84 84) u90 90),Z557,Z557⟩,⟨Z1640,Z5817,Z1640,Z1640⟩,⟨Z2576,(R Z7156 u116 116),Z2576,Z2576⟩,Z3753⟩,⟨⟨(R u71 Z749 71),Z5246,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6114,Z1819,Z1819⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z7595 u28 28) u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z4003⟩⟩,⟨⟨⟨Z163,Z4643,Z163,Z163⟩,⟨Z1046,(R (R Z5404 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6779,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3353⟩,⟨⟨(R u7 Z344 7),Z4839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5694 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z6898,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨(R u108 Z587 108),(R Z5130 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1694 65),Z5842,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7337,Z2632,Z2632⟩,Z3789⟩,⟨⟨(R u78 Z797 78),Z5270,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6294,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2951 121),(R Z7716 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4297 u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,(R Z5309 u117 117),Z868,Z868⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6410 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7798 u104 104),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z247,Z4703,Z247,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),Z5610,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6816 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3424⟩,⟨⟨Z440,Z4881,Z440,Z440⟩,⟨Z1562,Z5736,Z1562,Z1562⟩,⟨(R u107 Z2439 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3653⟩,⟨⟨(R u78 Z687 78),(R Z5167 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨Z2681,(R Z7472 u116 116),Z2681,Z2681⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4490,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5361 u90 90),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z6634 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z314 7),(R Z4763 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5642,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2279 108),Z6857,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3472⟩,⟨⟨(R u91 Z522 91),(R Z5062 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u93 Z1594 93),Z5772,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2504 u104 104),Z7082,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R Z5197 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),Z6046,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2843,(R (R Z7559 u104 104) u116 116),Z2843,Z2843⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4571,Z88,Z88⟩,⟨Z980,(R Z5390 u90 90),Z980,Z980⟩,⟨(R Z2053 u56 56),(R Z6743 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3319⟩,⟨⟨(R u71 Z332 71),(R Z4792 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),Z5670,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2323,Z6885,Z2323,Z2323⟩,Z3528⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5086 u84 84) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1650,Z5823,Z1650,Z1650⟩,⟨(R Z2585 u54 54),Z7195,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3758⟩,⟨⟨Z768,Z5251,Z768,Z768⟩,⟨Z1825,(R Z6162 u116 116),Z1825,Z1825⟩,⟨(R u57 Z2936 57),Z7612,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4010⟩⟩,⟨⟨⟨Z180,Z4650,Z180,Z180⟩,⟨(R u93 Z1060 93),(R Z5410 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2136,Z6786,Z2136,Z2136⟩,Z3372⟩,⟨⟨(R u71 Z365 71),Z4844,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1384 91),Z5701,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6926,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3611⟩,⟨⟨(R u108 Z591 108),(R (R Z5134 u84 84) u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1703 65),(R Z5849 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7375 u116 116),Z2651,Z2651⟩,Z3801⟩,⟨⟨Z809,Z5276,Z809,Z809⟩,⟨Z1893,Z6314,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5291,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),Z6354,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4666,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1082,Z5587,Z1082,Z1082⟩,⟨(R u108 Z2164 108),Z6795,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),Z4851,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1426 91),Z5711,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R Z6957 u116 116),Z2411,Z2411⟩,Z3618⟩,⟨⟨(R Z625 u29 29),(R Z5142 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1724,(R Z5859 u117 117),Z1724,Z1724⟩,⟨(R (R Z2661 u116 116) u123 123),Z7412,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5346 u90 90),Z882,Z882⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6538 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 Z3200 126),(R (R Z7810 u104 104) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4719 u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1132 7),Z5616,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6832,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3433⟩,⟨⟨(R u78 Z467 78),Z4889,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5748 u117 117),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2454,(R Z7025 u116 116),Z2454,Z2454⟩,Z3670⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5173 u84 84),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1756,Z5998,Z1756,Z1756⟩,⟨(R Z2691 u56 56),Z7498,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u27 27),(R Z5367 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2016 71),Z6718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u71 Z320 71),Z4772,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5655,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2288 108),(R Z6864 u104 104),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3503⟩,⟨⟨(R u91 Z531 91),(R Z5071 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5778,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z7098,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u71 Z736 71),(R (R Z5204 u90 90) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1796 107),Z6074,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 Z2858 120),(R Z7586 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4587,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u28 28),(R Z5396 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2093 57),(R Z6759 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3326⟩,⟨⟨(R u7 Z337 7),(R Z4798 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),Z5685,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2345 u125 125),Z6890,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨Z580,(R Z5120 u84 84),Z580,Z580⟩,⟨(R Z1658 u94 94),Z5831,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2611 u118 118),Z7265,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3775⟩,⟨⟨(R Z780 u14 14),Z5261,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1837,(R Z6194 u28 28),Z1837,Z1837⟩,⟨(R u57 Z2942 57),(R (R Z7625 u104 104) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5296,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z6374,Z1924,Z1924⟩,⟨(R u57 Z3029 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5596,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2177 108),(R Z6804 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3388⟩,⟨⟨(R u1 Z404 1),Z4860,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u93 Z1487 93),Z5716,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2426 u43 43),(R Z6972 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3633⟩,⟨⟨(R u78 Z632 78),(R Z5150 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1734,Z5868,Z1734,Z1734⟩,⟨Z2668,(R Z7442 u116 116),Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5352 u90 90),Z897,Z897⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6558 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3211,(R Z7824 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z290 78),(R Z4755 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1141 7),Z5631,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z6843 u28 28) u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3443⟩,⟨⟨(R u78 Z484 78),Z4896,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u91 Z1585 91),Z5762,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7050,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨Z705,(R Z5182 u84 84),Z705,Z705⟩,⟨Z1760,(R Z6022 u116 116),Z1760,Z1760⟩,⟨(R Z2741 u54 54),Z7519,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4539 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z961 91),(R Z5374 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2022 71),(R Z6729 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z325 71),Z4778,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5661,Z1182,Z1182⟩,⟨Z2310,(R Z6869 u104 104),Z2310,Z2310⟩,Z3512⟩,⟨⟨Z547,(R (R Z5077 u84 84) u90 90),Z547,Z547⟩,⟨Z1637,(R Z5784 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u71 Z745 71),Z5237,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),(R Z6094 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2913 120),(R Z7591 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z3985 u90 90)⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨Z1023,(R Z5401 u90 90),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨(R u7 Z341 7),Z4832,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5691,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z6894,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨Z584,(R Z5126 u84 84),Z584,Z584⟩,⟨(R u1 Z1672 1),Z5838,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R (R Z7285 u104 104) u116 116),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u78 Z788 78),Z5266,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1848,Z6242,Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z7676 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4292 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5302,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z6394 u116 116),Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7777 u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4691,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5602,Z1105,Z1105⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6811,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3415⟩,⟨⟨(R u65 Z424 65),Z4867,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5730,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2432 107),(R Z6994 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3647⟩,⟨⟨(R u78 Z682 78),(R Z5155 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1743,Z5962,Z1743,Z1743⟩,⟨Z2675,Z7461,Z2675,Z2675⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4481,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5357 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6602,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3234 u64 64),(R Z7842 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z296,(R Z4760 u84 84),Z296,Z296⟩,⟨(R u7 Z1148 7),Z5638,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6851 u104 104),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3469⟩,⟨⟨(R Z515 u43 43),Z4903,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5768,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u108 Z2487 108),Z7075,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3694⟩,⟨⟨(R u7 Z714 7),(R (R Z5189 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z6031,Z1764,Z1764⟩,⟨Z2836,Z7532,Z2836,Z2836⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4565,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R (R Z5378 u90 90) u117 117),Z974,Z974⟩,⟨Z2041,(R Z6738 u28 28),Z2041,Z2041⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z329 71),(R Z4788 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,Z5666,Z1196,Z1196⟩,⟨(R Z2319 u46 46),(R Z6881 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3521⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5082 u84 84) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1641,(R Z5819 u117 117),Z1641,Z1641⟩,⟨(R Z2581 u54 54),(R Z7158 u104 104),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3754⟩,⟨⟨(R u71 Z751 71),Z5247,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7596 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z4004⟩⟩,⟨⟨⟨Z164,Z4644,Z164,Z164⟩,⟨(R Z1049 u29 29),(R Z5406 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6780,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3355⟩,⟨⟨(R u71 Z361 71),Z4841,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1372 91),Z5696,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6899 u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3570⟩,⟨⟨(R u108 Z588 108),(R Z5131 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1695 65),Z5845,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R (R Z7360 u28 28) u116 116),Z2634,Z2634⟩,Z3794⟩,⟨⟨(R u78 Z798 78),Z5271,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4298 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,Z5312,Z869,Z869⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6411 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7801 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4704,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5611,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2226 107),Z6817,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3425⟩,⟨⟨Z450,Z4882,Z450,Z450⟩,⟨Z1563,Z5737,Z1563,Z1563⟩,⟨(R u107 Z2440 107),Z7003,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3656⟩,⟨⟨(R u78 Z689 78),(R (R Z5168 u84 84) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1750,Z5978,Z1750,Z1750⟩,⟨Z2682,(R (R Z7481 u104 104) u116 116),Z2682,Z2682⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4494,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z5362 u90 90),Z924,Z924⟩,⟨(R u7 Z1993 7),(R Z6646 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4764 u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5645,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2280 108),(R Z6858 u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3475⟩,⟨⟨(R u107 Z523 107),(R Z5063 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1595 93),Z5773,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2507,Z7086,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u7 Z722 7),(R Z5198 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R Z2848 u56 56),(R Z7564 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z5391 u90 90),Z982,Z982⟩,⟨(R Z2054 u56 56),Z6745,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3321⟩,⟨⟨(R u71 Z333 71),(R Z4793 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1208 u56 56),Z5671,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2330,Z6886,Z2330,Z2330⟩,Z3530⟩,⟨⟨Z574,(R (R Z5087 u84 84) u90 90),Z574,Z574⟩,⟨Z1651,(R Z5824 u117 117),Z1651,Z1651⟩,⟨(R Z2586 u54 54),(R Z7200 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3759⟩,⟨⟨Z776,(R Z5254 u117 117),Z776,Z776⟩,⟨Z1828,Z6174,Z1828,Z1828⟩,⟨(R u57 Z2938 57),(R Z7613 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4011⟩⟩,⟨⟨⟨Z185,Z4651,Z185,Z185⟩,⟨(R Z1072 u117 117),(R Z5411 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6788 u104 104),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3373⟩,⟨⟨(R u71 Z366 71),(R Z4845 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z5703 u117 117),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2401,(R Z6936 u28 28),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u108 Z592 108),(R Z5136 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1704 65),Z5852,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R (R Z7390 u104 104) u116 116),Z2652,Z2652⟩,Z3803⟩,⟨⟨Z811,Z5285,Z811,Z811⟩,⟨Z1894,Z6318,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7743 u28 28) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z5292,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1921 u117 117),(R Z6362 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z192 u84 84),Z4667,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1088,Z5588,Z1088,Z1088⟩,⟨(R u108 Z2166 108),(R Z6796 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3384⟩,⟨⟨(R u1 Z392 1),Z4853,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1427 91),Z5712,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z6961 u28 28),Z2415,Z2415⟩,Z3619⟩,⟨⟨(R u78 Z626 78),(R (R Z5144 u84 84) u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1726,Z5862,Z1726,Z1726⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7413 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4432,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R (R Z5348 u90 90) u117 117),Z884,Z884⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6542 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 Z3202 126),(R Z7815 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z287 78),Z4732,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1135 7),Z5626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6837 u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3437⟩,⟨⟨(R u78 Z473 78),(R Z4890 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u93 Z1581 93),(R Z5749 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2463,(R (R Z7029 u104 104) u116 116),Z2463,Z2463⟩,Z3672⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5178 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1757,Z6002,Z1757,Z1757⟩,⟨(R Z2692 u56 56),(R Z7499 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u27 27),(R (R Z5369 u90 90) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2018 71),(R Z6721 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z321 71),Z4773,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5656,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2294 108),Z6866,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3505⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5072 u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5779 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨(R u71 Z739 71),(R Z5206 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,Z6078,Z1797,Z1797⟩,⟨(R u120 Z2859 120),(R Z7588 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4622,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z994 u28 28),(R Z5397 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2100 57),Z6761,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3331⟩,⟨⟨(R u7 Z338 7),Z4827,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1228 120),Z5686,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2346 u125 125),(R Z6891 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R u108 Z581 108),(R Z5121 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1659,(R Z5833 u117 117),Z1659,Z1659⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7273 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3776⟩,⟨⟨Z783,Z5262,Z783,Z783⟩,⟨(R Z1839 u44 44),Z6198,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2943 57),(R Z7630 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4286 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5297,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z6378,Z1925,Z1925⟩,⟨Z3071,(R (R Z7766 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5598,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2187,Z6805,Z2187,Z2187⟩,Z3390⟩,⟨⟨(R u65 Z415 65),Z4861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5725,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2428 107),Z6976,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3642⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5151 u84 84),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1735,(R Z5871 u117 117),Z1735,Z1735⟩,⟨Z2669,(R Z7447 u28 28),Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z5353 u90 90),Z909,Z909⟩,⟨Z1977,(R (R Z6562 u28 28) u116 116),Z1977,Z1977⟩,⟨Z3231,(R (R Z7825 u104 104) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z291 78),(R Z4756 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1143 7),Z5632,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3445⟩,⟨⟨(R Z490 u90 90),Z4897,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1586 91),(R Z5764 u117 117),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7051 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R u7 Z707 7),(R Z5185 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z6026,Z1761,Z1761⟩,⟨(R Z2743 u54 54),(R Z7520 u116 116),(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4559,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5375 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z6733,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z326 71),Z4782,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,Z5662,Z1183,Z1183⟩,⟨Z2313,(R Z6872 u116 116),Z2313,Z2313⟩,Z3515⟩,⟨⟨Z548,(R (R Z5078 u84 84) u90 90),Z548,Z548⟩,⟨Z1638,(R Z5785 u117 117),Z1638,Z1638⟩,⟨(R Z2556 u117 117),Z7145,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3741⟩,⟨⟨(R u71 Z746 71),Z5239,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,Z6098,Z1814,Z1814⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z7592 u28 28) u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4635 u117 117),Z161,Z161⟩,⟨Z1030,(R Z5402 u90 90),Z1030,Z1030⟩,⟨(R u121 Z2119 121),(R Z6774 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨(R u7 Z342 7),Z4836,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5692,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6895,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3566⟩,⟨⟨(R u108 Z585 108),(R Z5127 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1689 65),(R Z5839 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z7290 u116 116),Z2623,Z2623⟩,Z3783⟩,⟨⟨(R u78 Z795 78),Z5267,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u108 Z1853 108),(R Z6254 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2947 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4294 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z859 u89 89),Z5305,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6398,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7780 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5606,Z1108,Z1108⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6813 u104 104),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3417⟩,⟨⟨(R u65 Z431 65),Z4877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5732,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u107 Z2433 107),(R Z6995 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3649⟩,⟨⟨(R u78 Z683 78),(R Z5156 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1744,Z5966,Z1744,Z1744⟩,⟨Z2676,(R Z7463 u104 104),Z2676,Z2676⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4483,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R Z5358 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),(R Z6610 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3235 u64 64),(R (R Z7846 u104 104) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4761 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5639 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6854 u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3470⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5057 u84 84) u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5769,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u108 Z2493 108),Z7079,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R Z5192 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨Z2839,(R Z7550 u116 116),Z2839,Z2839⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4567,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5380 u90 90),Z976,Z976⟩,⟨Z2048,Z6739,Z2048,Z2048⟩,Z3317⟩,⟨⟨(R u71 Z330 71),(R Z4789 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5667,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2320 u46 46),(R Z6883 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3524⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5083 u84 84) u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1642,Z5821,Z1642,Z1642⟩,⟨(R Z2582 u54 54),(R (R Z7165 u104 104) u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3756⟩,⟨⟨Z758,Z5248,Z758,Z758⟩,⟨Z1822,Z6122,Z1822,Z1822⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z7605,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,Z4006⟩⟩,⟨⟨⟨Z165,Z4647,Z165,Z165⟩,⟨(R u93 Z1051 93),(R Z5407 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),Z6782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3357⟩,⟨⟨(R u71 Z362 71),Z4842,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1373 91),Z5697,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2391 126),Z6900,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3606⟩,⟨⟨Z589,(R Z5132 u84 84),Z589,Z589⟩,⟨(R u65 Z1698 65),Z5846,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7370,Z2635,Z2635⟩,Z3799⟩,⟨⟨(R u78 Z799 78),Z5272,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1879,Z6302,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4299 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R Z5340 u90 90),Z875,Z875⟩,⟨Z1955,(R Z6442 u116 116),Z1955,Z1955⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7803 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z269 u14 14),Z4707,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5612,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2228 107),(R Z6819 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3427⟩,⟨⟨Z456,Z4883,Z456,Z456⟩,⟨(R (R Z1574 u27 27) u29 29),Z5741,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u107 Z2444 107),(R Z7020 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3661⟩,⟨⟨(R u78 Z691 78),(R Z5170 u84 84),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1752,Z5982,Z1752,Z1752⟩,⟨Z2686,Z7490,Z2686,Z2686⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4498 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,(R Z5363 u90 90),Z930,Z930⟩,⟨(R u7 Z1995 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4766 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5648 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2285 108),Z6860,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3489⟩,⟨⟨(R u91 Z525 91),(R Z5065 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1598 91),Z5774,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2509 57),(R Z7093 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u7 Z723 7),(R Z5200 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),(R Z6062 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2850 u56 56),(R Z7566 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4582,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R Z5392 u90 90),Z983,Z983⟩,⟨(R Z2055 u56 56),(R Z6746 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3322⟩,⟨⟨Z334,(R Z4794 u90 90),Z334,Z334⟩,⟨(R u120 Z1212 120),Z5681,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,Z6887,Z2336,Z2336⟩,Z3531⟩,⟨⟨(R u108 Z576 108),(R Z5115 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1652,Z5826,Z1652,Z1652⟩,⟨Z2596,(R Z7217 u28 28),Z2596,Z2596⟩,Z3760⟩,⟨⟨Z777,Z5256,Z777,Z777⟩,⟨Z1830,Z6178,Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R Z7616 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4019⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4654,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1076,(R (R Z5413 u90 90) u117 117),Z1076,Z1076⟩,⟨(R (R Z2159 u44 44) u46 46),Z6790,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3375⟩,⟨⟨(R u71 Z368 71),Z4847,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5704 u117 117),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2403,Z6940,Z2403,Z2403⟩,Z3614⟩,⟨⟨Z593,(R Z5137 u84 84),Z593,Z593⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨Z2655,Z7398,Z2655,Z2655⟩,Z3805⟩,⟨⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,(R Z6330 u104 104),Z1898,Z1898⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31513 ok31513)
