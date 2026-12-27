import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351036780555) (lf 111063023042592) (lf 57349)) (node (lf 125355869642884) (lf 963875879145439272) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 126457528238156) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 963882479772155980) (lf 1071957877524906022) (lf 614411)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 8855473106447699329120) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 765688909446594572) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 1035913683047612444) (lf 999907975907491910) (lf 1220629)) (node (lf 12819259563) (lf 963886874261880884) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 1103490771363348516) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 792714903646765076) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 116558702215196) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 125356540198966) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498665) (lf 7010438362724686807048) (lf 57731273498665) (lf 57731273498665)) (node (lf 3441009) (lf 828759098526138390) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597573) (lf 1026915282100977708) (lf 118754235842592) (lf 1597573)) (node (lf 22542605918217) (lf 116554273030184) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901350691461298487312) (lf 8486511196778003169364) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 999873891047030792) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552966797) (lf 14227767303) (lf 792726999885283370) (lf 112711552966797)) (node (lf 132503030833297) (lf 116559775957036) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401685) (lf 15435907174) (lf 5973401685) (lf 5973401685)) (node (lf 3326235) (lf 6124994653782087483412) (lf 3326235) (lf 3326235))) (node (node (lf 954848892909928580) (lf 8855211860285916020764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 131948912263220) (lf 12953575607) (lf 12953575607)) (node (lf 6778806339) (lf 134701986414640) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 7969876226739257507860) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 1026906484061798428) (lf 6375858207) (lf 6375858207)) (node (lf 14564253893) (lf 8265105220901695832128) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545428901930) (lf 747672307484590088) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 8191210135125922136086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 9328869428) (lf 882806693040783396) (lf 4630585349)) (node (lf 1417261) (lf 1026943867054456872) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 131955623329876) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 8191020978444014092300) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302663) (lf 123152416636939) (lf 96764003221552) (lf 1302663)) (node (lf 1387137825643986964) (lf 11543593004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885013) (lf 1103489669972656136) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 738671705165398036) (lf 3195179) (lf 3195179))) (node (node (lf 7896026205551422750854) (lf 7527091322972686172188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 16643981364) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 134705073422430) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 693636808134836246) (lf 3473755) (lf 3473755))) (node (node (lf 87046201075363972919820304) (lf 1008900880973791272) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 123158187999296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503521126143398363182) (lf 738665112659066888) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 85771235835932) (lf 738675003700281370) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 73735) (lf 954863185621057590) (lf 999889284209819684) (lf 73735)) (node (lf 130303739076749) (lf 16107044904) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 9150666042126304673878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326211) (lf 7453178237092054122508) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 136348770959466) (lf 1071967774337515594) (lf 11879456909)) (node (lf 100617327796375) (lf 963875879145439284) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 134700107169812) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7453223277486374420500) (lf 3522871) (lf 3522871))) (node (node (lf 85232590831888008332066826) (lf 8855301932278463594524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128261) (lf 7896161326730020814902) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798886) (lf 666607513789169672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 999881586956828694) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 131948911951912) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 8486457149184428113996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792259289136) (lf 7969759126551875895304) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 9328558120) (lf 792723697592205344) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 548869) (lf 131948911853575) (lf 12348882976) (lf 548869)) (node (lf 88858040197222780681601030) (lf 105560230330408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 131955086458956) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8191246156226359771144) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 112157300195339) (lf 909818391173873702) (lf 1663115)) (node (lf 26941055115281) (lf 7896071249239915102252) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804653068487) (lf 15033253984) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122323) (lf 10469310492) (lf 999910174930747466) (lf 46732801122323)) (node (lf 12752076954) (lf 116555346772020) (lf 12752076954) (lf 12752076954)) (node (lf 53332287299617) (lf 134701181108260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244363) (lf 891813891221798932) (lf 3244363) (lf 3244363))) (node (node (lf 990878240020267148) (lf 8486466129995403804700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664488512300269574) (lf 131953610063926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 7969669054559328321544) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391859) (lf 7969786155846221561878) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 1080958476085461003) (lf 747687703466000420) (lf 1597575)) (node (lf 57727112241161) (lf 116555346772008) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 666609712812425228) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980976582794) (lf 1008923970718318599) (lf 972870984980430890) (lf 7527046286980976582794)) (node (lf 131953275011216) (lf 8855401020266358947884) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769429) (lf 1117024657037197418) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 675621313334919188) (lf 3227941) (lf 3227941))) (node (node (lf 3691241495) (lf 864776894657495068) (lf 3691241495) (lf 3691241495)) (node (lf 105565935550622) (lf 1080987063388209204) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181459491) (lf 134704671424600) (lf 7181459491) (lf 7181459491)) (node (lf 3473749) (lf 909808493958610964) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 1035913683316555804) (lf 12819095703) (lf 12819095703)) (node (lf 14497136836) (lf 8855401031261475225664) (lf 14497136836) (lf 14497136836)) (node (lf 16175177901) (lf 74772159660040) (lf 16175177901) (lf 16175177901)) (node (lf 85771235426332) (lf 882787997316579350) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 4630683653) (lf 9329000500) (lf 101166076461092) (lf 4630683653)) (node (lf 3020251173) (lf 15033172008) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 6493929530858903093260) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1187857) (lf 125351439925259) (lf 1071953475720249392) (lf 1187857)) (node (lf 11437512784544503578646) (lf 864791188308672564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1103472078054785036) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 891794094777696276) (lf 3178801) (lf 3178801))) (node (node (lf 2214780937) (lf 8264961085922410414108) (lf 2214780937) (lf 2214780937)) (node (lf 14161584323) (lf 8412580088802280210486) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 5682227753418909384712) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 7969687076654419230742) (lf 3318163) (lf 3318163))) (node (node (lf 6644080675) (lf 1080958476085461032) (lf 6644080675) (lf 6644080675)) (node (lf 1679437) (lf 9150611986836148224064) (lf 1679437) (lf 1679437)) (node (lf 16108085478) (lf 828753600028393480) (lf 16108085478) (lf 16108085478)) (node (lf 85769020735499) (lf 891797393312579610) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 792724799251415078) (lf 1122439)) (node (lf 1062944631225090188) (lf 918828887084269612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 123152416637018) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 765688905285763084) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 16107044875) (lf 130854232637520) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1035933474257109044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 1103472078725873686) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 738671709728833556) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 8265060165114212745244) (lf 10537361555) (lf 10537361555)) (node (lf 15369543875) (lf 8265105215404137693238) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309929) (lf 738672807629848598) (lf 3309929) (lf 3309929))) (node (node (lf 55528357437477) (lf 918834384642424872) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 963882476483821644) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990128) (lf 792708306576998408) (lf 132507124990128) (lf 132507124990128)) (node (lf 105562444922920) (lf 972867685371379744) (lf 105562444922920) (lf 105562444922920))))) (node (node (node (node (lf 286739) (lf 136348502523944) (lf 1071964470836232224) (lf 286739)) (node (lf 88859811120685952352403462) (lf 954875276826345512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998051014) (lf 8486466160781729382484) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1108019663920054450) (lf 8191264170624869285896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000833945388945089052676) (lf 963886874261880843) (lf 91266445082662) (lf 81000833945388945089052676)) (node (lf 62126769446953) (lf 8486367059599694495788) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 1035953265735155812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326231) (lf 999900281742016524) (lf 3326231) (lf 3326231))) (node (node (lf 5704687637) (lf 7527046286976412385308) (lf 122052770775120) (lf 5704687637)) (node (lf 532525) (lf 117653784674356) (lf 532525) (lf 532525)) (node (lf 123710025212121) (lf 134701315129382) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440973) (lf 999900282278887444) (lf 3440973) (lf 3440973))) (node (node (lf 2214846487) (lf 1080949679992815644) (lf 2214846487) (lf 2214846487)) (node (lf 13893165251) (lf 7896161332227578953792) (lf 13893165251) (lf 13893165251)) (node (lf 13282160193960349040680) (lf 6272586614173472079880) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375481) (lf 101165136740374) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 11543863340) (lf 8781397866791225835556) (lf 1335443)) (node (lf 57727649128457) (lf 117653784674344) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107619411) (lf 125358553464916) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 647215) (lf 125351037190155) (lf 972878686393663536) (lf 647215)) (node (lf 3691405347) (lf 8486511174787770613804) (lf 3691405347) (lf 3691405347)) (node (lf 12691900407449987498068) (lf 1103458883646619656) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943))) (node (node (lf 100615985488019) (lf 1008892084880834588) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047604256) (lf 1117018059967332404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 134703328591940) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 999880487445594132) (lf 3408215) (lf 3408215))) (node (node (lf 6509830175) (lf 10469851164) (lf 6509830175) (lf 6509830175)) (node (lf 14497136776) (lf 1035933474257322048) (lf 14497136776) (lf 14497136776)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999)) (node (lf 85771235524636) (lf 7969903249436533407766) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 11074084997) (lf 136348770959412) (lf 7969885242734605287460) (lf 11074084997)) (node (lf 97318390292621) (lf 15301640232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 123159664394326) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16376496348) (lf 7453160222693544607756) (lf 16376496348) (lf 16376496348))) (node (node (lf 5435957261) (lf 15301640199) (lf 999906881764573252) (lf 5435957261)) (node (lf 105015777091751) (lf 100061598367796) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 134699570495500) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326257) (lf 999880487445200916) (lf 3326257) (lf 3326257))) (node (node (lf 5972959253) (lf 8855256896282189807644) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 7822338321638029361206) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 7231754255613330292744) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490145) (lf 747680004065984534) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 105557411659816) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 126456722931776) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902862) (lf 7969741112153366380552) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478823964700) (lf 999883785980084250) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 855785095410728998) (lf 1122313)) (node (lf 4228259887) (lf 1026915279751774252) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 868442) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 1071933684510359564) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 774704900767809564) (lf 122058139566174) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 12885426228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 134701180551200) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195205) (lf 7969741118750436147220) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 1008906378532306998) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846534) (lf 8191020976244990836744) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 828753600967917590) (lf 3441003) (lf 3441003))) (node (node (lf 88255274378863047984037892) (lf 1008906378532012072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465227) (lf 1035940071327088716) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 8781442887394336833544) (lf 974931) (lf 974931)) (node (lf 116557561364520) (lf 101166210138144) (lf 116557561364520) (lf 116557561364520))))) (node (node (node (node (lf 1106053) (lf 1138728) (lf 122052099571744) (lf 1106053)) (node (lf 1035927981061849222) (lf 112157300195368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192721) (lf 117661971955796) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 1071931485487497224) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 1026937272601968724) (lf 999890383721447462) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 9150503889449974857772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798001593970114710) (lf 15301689444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 1071933684510949388) (lf 3195163) (lf 3195163))) (node (node (lf 85771907383428) (lf 8264916049926136627228) (lf 1071978764487688286) (lf 85771907383428)) (node (lf 368669) (lf 1080981565829988404) (lf 368669) (lf 368669)) (node (lf 15101296856) (lf 134702523875376) (lf 15101296856) (lf 15101296856)) (node (lf 3211601) (lf 855765300040679444) (lf 3211601) (lf 3211601))) (node (node (lf 4228112411) (lf 1008892085552283676) (lf 4228112411) (lf 4228112411)) (node (lf 15503843527) (lf 954868681233039424) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801067) (lf 7453178234893030866952) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473785) (lf 1071957876451164182) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 116557561364532) (lf 792723699739787300) (lf 1089541)) (node (lf 10994466657705893576714) (lf 1117010363385823272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430150867) (lf 126458065109076) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 7305577262904345001996) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302673) (lf 737291) (lf 8191246178216592326704) (lf 1302673)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 15101272279) (lf 1103472077786349576) (lf 15101272279) (lf 15101272279)) (node (lf 3375401) (lf 7453178241490100633620) (lf 3375401) (lf 3375401))) (node (node (lf 819742003734659206) (lf 1080949679992504348) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953567408) (lf 15435874356) (lf 12953567408) (lf 12953567408)) (node (lf 57731139264549) (lf 134703731245130) (lf 57731139264549) (lf 57731139264549)) (node (lf 3227993) (lf 972858890352525332) (lf 3227993) (lf 3227993))) (node (node (lf 53328528777233) (lf 94561490010152) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 8412724209487914467392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 7453223270889304653832) (lf 62129856897071) (lf 62129856897071)) (node (lf 954848891969896476) (lf 1071939182068891670) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 13221601413) (lf 1138740) (lf 90166933454884) (lf 13221601413)) (node (lf 130303739125901) (lf 15435874344) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237781) (lf 8855473100950141190230) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1117019160754192486) (lf 1071965575314260038) (lf 3288604689)) (node (lf 135802102669479) (lf 1080963973643681844) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1103473178103300116) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 6493992585651732906004) (lf 3506485) (lf 3506485))) (node (node (lf 1261056275651919880) (lf 8265006121918684200988) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 46734412128323) (lf 8486421108292781178934) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273252903) (lf 8190984947447971807240) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 891795194289324054) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 6040223784) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 131954281152576) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 828755799051681800) (lf 62129856716849) (lf 62129856716849)) (node (lf 94567328481320) (lf 999900282681540634) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1138699) (lf 12886007872) (lf 101166210482214) (lf 1138699)) (node (lf 7449468971) (lf 1116987273641361452) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748119) (lf 8855464099248444571744) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 6494001588452941152268) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 954848888546983964) (lf 909835983359918150) (lf 14161207443)) (node (lf 136352328261814) (lf 1035940071326974004) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269340830) (lf 1103478676735262756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 6494019607249497178132) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543813) (lf 1008906379203444790) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720617126) (lf 6124994647185017716744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 7969741119849947774998) (lf 3285391) (lf 3285391))) (node (node (lf 125355869642914) (lf 1080963973643681832) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 123158993305676) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 101164197412872) (lf 679987) (lf 679987)) (node (lf 123151745089543) (lf 91266444738592) (lf 123151745089543) (lf 123151745089543)))))) (node (node (node (node (node (lf 90117) (lf 125353654517800) (lf 12348686368) (lf 90117)) (node (lf 1368103) (lf 1008911876090232872) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1117004865827848268) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 882780299124572168) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 112156226453515) (lf 7453376409769309945894) (lf 1155211)) (node (lf 35737416622125) (lf 8412535047308448284716) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 9150621011627589025888) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 828759097855049740) (lf 3211535) (lf 3211535))) (node (node (lf 3556941843) (lf 85769020833820) (lf 8781650087062056714310) (lf 3556941843)) (node (lf 12819194011) (lf 1008922871206674484) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018385) (lf 134701180911652) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7969786154746709934100) (lf 3342663) (lf 3342663))) (node (node (lf 86321998758028) (lf 963856088204754972) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172895966150788) (lf 8855473083357955145782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 7305586267904576503816) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457393) (lf 7305703369191469744150) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138823) (lf 1026915279751708683) (lf 122052770775072) (lf 1138823)) (node (lf 57727112241189) (lf 1008922871206674472) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 1008922871877861460) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 1071931485487693832) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 101166479114282) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 8265105209906579554348) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 9150666050922397696102) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 6493929535256949604372) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747780) (lf 9150359765465805717532) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575583) (lf 737332) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 134703329247300) (lf 6778806307) (lf 6778806307)) (node (lf 3375445) (lf 891794095449096212) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 8855464061865049227292) (lf 10671579287) (lf 10671579287)) (node (lf 13356277897) (lf 8412679173491640680512) (lf 13356277897) (lf 13356277897)) (node (lf 1630361895557480490) (lf 792708304429383688) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 7453367393773962166294) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 125353386082356) (lf 101166076264484) (lf 1409392645)) (node (lf 26941055131685) (lf 1035951066443415592) (lf 26941055131685) (lf 26941055131685)) (node (lf 963886882651390098) (lf 136353669906516) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136905708437688) (lf 666609717644263436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695879) (lf 1117015860944044039) (lf 8191327243009885143088) (lf 1695879)) (node (lf 1499191) (lf 9150666019036560490540) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 134699301863432) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 747678904554356756) (lf 3244331) (lf 3244331))) (node (node (lf 2214780949) (lf 7822239228152575868956) (lf 2214780949) (lf 2214780949)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727093284) (lf 134706147213416) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490139) (lf 6493947550754970746902) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 113263389532298) (lf 8486529200181396406336) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503516619794991923246) (lf 8781388844198808289288) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1008892087766876188) (lf 747682203089240090) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 188423) (lf 954863182198259723) (lf 1071946878650482724) (lf 188423)) (node (lf 792728653582860428) (lf 16643981352) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 131955757547606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 868359) (lf 118759604551760) (lf 11879456905)) (node (lf 105015642742935) (lf 105559156588596) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1103500665894404116) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309885) (lf 738671708118220820) (lf 3309885) (lf 3309885))) (node (node (lf 10404368998033136959498) (lf 9150449837458353291292) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953868503918561476612) (lf 954863183674900534) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408231) (lf 82470351667222) (lf 3408231) (lf 3408231))) (node (node (lf 29139809902627) (lf 136347495333928) (lf 29139809902627) (lf 29139809902627)) (node (lf 1062970472097464516) (lf 954875278302806092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 8191120055436793167880) (lf 132507192107185) (lf 132507192107185)) (node (lf 100064886702120) (lf 101166075904032) (lf 100064886702120) (lf 100064886702120))))) (node (node (node (node (lf 155659) (lf 131950455947304) (lf 130854232637472) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1080969471201902632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 136353133035596) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8781541966586139164680) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1080976068271767563) (lf 8781559997477323096102) (lf 1155085)) (node (lf 62125695672361) (lf 864785692495446060) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 9150666047623862812768) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 891813890684928012) (lf 3326223) (lf 3326223))) (node (node (lf 3557007381) (lf 774704901304713244) (lf 1071967769371410506) (lf 3557007381)) (node (lf 11946770586) (lf 1080980466318344244) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457315920) (lf 1103475378334548006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342667) (lf 909828289731313684) (lf 3342667) (lf 3342667))) (node (node (lf 120956816359564) (lf 8855401011470265925660) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736546106338197510) (lf 136351656640566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227497) (lf 8191029983444245594120) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424627) (lf 8191147084731138834454) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 7969741127546529169444) (lf 1204363)) (node (lf 26940786647049) (lf 1080980466318344232) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 6051198665889813790732) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980775231620) (lf 1026938372113596502) (lf 999892582744703018) (lf 7527046286980775231620)) (node (lf 131954281685136) (lf 117659287601196) (lf 131954281685136) (lf 131954281685136)) (node (lf 6510288981) (lf 16107044970) (lf 6510288981) (lf 6510288981)) (node (lf 3309861) (lf 7969669061156398088212) (lf 3309861) (lf 3309861))) (node (node (lf 5838725143) (lf 918820090991247388) (lf 5838725143) (lf 5838725143)) (node (lf 1581121) (lf 1117015860944044084) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 7969903248337021779988) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 8855473069064303984668) (lf 14966579351) (lf 14966579351)) (node (lf 118760544960648) (lf 9150548936441364922432) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676941) (lf 972852292208558088) (lf 15906676941) (lf 15906676941)) (node (lf 774704906874748956) (lf 7969885235038023893014) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 4630814725) (lf 131948911951879) (lf 7969849213937586257956) (lf 4630814725)) (node (lf 24741897609229) (lf 1035953265466703912) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 8486511197877514797142) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 828744804203675660) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 1080989262411497483) (lf 104465953521726) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 918834384642424884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 1103478675124649996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 909808493555613716) (lf 3211569) (lf 3211569))) (node (node (lf 5972959255) (lf 8412535038512355262492) (lf 5972959255) (lf 5972959255)) (node (lf 15235326147) (lf 8486367065097252634678) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 630578716770140168) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375457) (lf 8191048005539336503318) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 125357211287616) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436235982) (lf 7305658325498614562824) (lf 131957436235982) (lf 131957436235982)) (node (lf 85771235967004) (lf 909811792090497050) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1237127) (lf 1080963975187660854) (lf 8191147093527231856678) (lf 1237127)) (node (lf 1062946280693858444) (lf 954857684640104492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 15033172058) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 891789696731185164) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 16644104312) (lf 999917876880851032) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 105560230330420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 134702523662358) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506497) (lf 6494001592850987663380) (lf 3506497) (lf 3506497))) (node (node (lf 711654513434574986) (lf 8412634117704157593628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 8412679167994082541622) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 7453151213295266594824) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342697) (lf 7969732112650693017622) (lf 3342697) (lf 3342697))) (node (node (lf 55528894308389) (lf 954863182198259752) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854107422429315212) (lf 8486466156383682871372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175186096) (lf 7969786148149640167432) (lf 16175186096) (lf 16175186096)) (node (lf 112155286634503) (lf 999889283538255904) (lf 112155286634503) (lf 112155286634503))))) (node (node (node (node (lf 548883) (lf 136348770959400) (lf 111056043720736) (lf 548883)) (node (lf 127005875298467) (lf 112156226453544) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192783) (lf 963886875604074580) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 972852292208951304) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 116554273030155) (lf 1071947978161913894) (lf 81000834017446539126980612)) (node (lf 62125695639569) (lf 8855301941074556616748) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571222) (lf 8855473108646722584676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408153) (lf 101164465848332) (lf 3408153) (lf 3408153))) (node (node (lf 46732801187861) (lf 7822194192156302082076) (lf 130849266532432) (lf 46732801187861)) (node (lf 532509) (lf 1008923970718318644) (lf 532509) (lf 532509)) (node (lf 123709958095064) (lf 134701315325990) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457357) (lf 101165002719252) (lf 3457357) (lf 3457357))) (node (node (lf 4228128799) (lf 10469720092) (lf 4228128799) (lf 4228128799)) (node (lf 14430036163) (lf 8265096213702441074752) (lf 14430036163) (lf 14430036163)) (node (lf 13282196222757368004648) (lf 6493947543058389352456) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408249) (lf 972878684648833046) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 100064618266676) (lf 7453250307880231714852) (lf 1597587)) (node (lf 10920940888539839889416) (lf 1008923970718318632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5839151171) (lf 1035944469642133588) (lf 5839151171) (lf 5839151171)) (node (lf 1117028512710705334) (lf 828743704692031500) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 81605370723245044590002182) (lf 7114276875) (lf 101166881767472) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 9150593961442522431532) (lf 1499315) (lf 1499315)) (node (lf 123709622509781) (lf 1103463281693196296) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711))) (node (node (lf 118208171532435) (lf 1026906483658752028) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115691389105) (lf 15301640244) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 134703462613062) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 81370840432660) (lf 3424599) (lf 3424599))) (node (node (lf 2214830097) (lf 9150666010240467468316) (lf 2214830097) (lf 2214830097)) (node (lf 14497120392) (lf 1080969471202115648) (lf 14497120392) (lf 14497120392)) (node (lf 62129856929895) (lf 6493992579054663139336) (lf 62129856929895) (lf 62129856929895)) (node (lf 819740903148535836) (lf 909809595080851478) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 13221568645) (lf 425991) (lf 909817290051633188) (lf 13221568645)) (node (lf 130304007577771) (lf 126450951569448) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530437) (lf 8486529212276024311894) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 675616915288408076) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 15301640203) (lf 107764488405060) (lf 2214731785)) (node (lf 105015777091735) (lf 1008906378532012084) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1103464382010146836) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 81370840039444) (lf 3375413) (lf 3375413))) (node (node (lf 5972860937) (lf 100066027552796) (lf 5972860937) (lf 5972860937)) (node (lf 14161633475) (lf 7896125297933001785398) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 792716001010778134) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 112155286732840) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 1116998268758081600) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 8191102041038283653128) (lf 1974385) (lf 1974385)) (node (lf 10470121500) (lf 828753601236353050) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740061023700435124228) (lf 963875882433953856) (lf 882806693175001126) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 1035922479140732972) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 16107044954) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 6272631652368769122316) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 85765396955164) (lf 130854232637544) (lf 14161191059)) (node (lf 136902151184567) (lf 954875276826345524) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162911) (lf 16443179040) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227973) (lf 8191102047635353419796) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 954848888949997596) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 12214550582) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846502) (lf 666607518621007880) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 7231871356900223533078) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565667) (lf 1026920777309929512) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 112157300310092) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 891813890416492552) (lf 974899) (lf 974899)) (node (lf 117656804573224) (lf 91264834125856) (lf 117656804573224) (lf 117656804573224))))) (node (node (node (node (lf 1138821) (lf 94567060111404) (lf 6979977248) (lf 1138821)) (node (lf 126456052375686) (lf 1117004865827602472) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396716473473078771788) (lf 1035944469373599828) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 116555346771979) (lf 8781650069469870669862) (lf 112711552868493)) (node (lf 91882494649641645491159056) (lf 112161729380396) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777753) (lf 9150666049822886068324) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 954848892909928580) (lf 8412490002516081475612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423172670111186972) (lf 1117010363385823284) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 8781505944386189901844) (lf 3244369) (lf 3244369))) (node (node (lf 6375596059) (lf 8855446047466539712540) (lf 6375596059) (lf 6375596059)) (node (lf 15503909063) (lf 8855392024062220468288) (lf 15503909063) (lf 15503909063)) (node (lf 61030076604459) (lf 693629114774667272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 7305766419586253045782) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 117656804573236) (lf 7969786163542802956324) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 14362001448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1080980466318524500) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 7453151215494289850380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695889) (lf 1138778) (lf 7969903263730184568880) (lf 1695889)) (node (lf 1466515) (lf 125355869110316) (lf 1466515) (lf 1466515)) (node (lf 136904298930391) (lf 1103473177297993736) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408169) (lf 693635711844433940) (lf 3408169) (lf 3408169))) (node (node (lf 963857191810515078) (lf 1116978477548339228) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953518256) (lf 868404) (lf 12953518256) (lf 12953518256)) (node (lf 57731139018789) (lf 16442523728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 8781623037976501747732) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293661) (lf 819749693805658152) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 8486511185782886891584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 738665111048454152) (lf 61030076833871) (lf 61030076833871)) (node (lf 954848892238331932) (lf 8191327228716233981974) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074183301) (lf 864791193341919286) (lf 1071946878650286116) (lf 11074183301)) (node (lf 97318390243469) (lf 136347495776296) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 9150621006130030886998) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 6125012663782550487052) (lf 3252619) (lf 3252619))) (node (node (lf 5436088337) (lf 15435874315) (lf 111063023091786) (lf 5436088337)) (node (lf 135802102669463) (lf 12214255668) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 1103478675661520916) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 828752501322055700) (lf 3522869) (lf 3522869))) (node (node (lf 1261056276323008520) (lf 8412580074508629049372) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55530505150531) (lf 8855355989767643299894) (lf 55530505150531) (lf 55530505150531)) (node (lf 56631493189671) (lf 630578721601978376) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 909809593067241494) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 136352327729216) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454063665) (lf 7305676339897124077576) (lf 62129454063665) (lf 62129454063665)) (node (lf 3489988615) (lf 101165405372442) (lf 3489988615) (lf 3489988615)))) (node (node (node (lf 106507) (lf 12885426187) (lf 972878685722574886) (lf 106507)) (node (lf 4228243495) (lf 11543150636) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 9150612004428334268512) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 963856087935942684) (lf 8781560015069509140550) (lf 12013756563)) (node (lf 16644513974) (lf 1080976068271767604) (lf 16644513974) (lf 16644513974)) (node (lf 123160269275294) (lf 134702523777060) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 765693305882492948) (lf 3211591) (lf 3211591))) (node (node (lf 2214830101) (lf 954848890023739420) (lf 2214830101) (lf 2214830101)) (node (lf 125908377247941) (lf 8855446061760190873654) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 6272568599774962565128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 8191102048734865047574) (lf 3309935) (lf 3309935))) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1026932872340865100) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 1071957875511640072) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123151745089547) (lf 96762392346656) (lf 123151745089547) (lf 123151745089547)))))) (node (node (node (node (node (lf 155653) (lf 126452897726504) (lf 118759604551712) (lf 155653)) (node (lf 56628540153895) (lf 1026926274868150312) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 13691076684) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 882780300735184904) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1026932871938015243) (lf 891803991053746214) (lf 1269899)) (node (lf 62125695688745) (lf 100067101294636) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 126458870415456) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 792710505600253964) (lf 3244303) (lf 3244303))) (node (node (lf 5704425491) (lf 1080949679992406044) (lf 1071965570348154950) (lf 5704425491)) (node (lf 12752142506) (lf 1026937269984591924) (lf 12752142506) (lf 12752142506)) (node (lf 53332690018337) (lf 1103500666968145956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162443) (lf 792714905257377812) (lf 3162443) (lf 3162443))) (node (node (lf 120956816408724) (lf 8265105201110486532124) (lf 120956816408724) (lf 120956816408724)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 7453160220494521352200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3482023) (lf 7453277321781414592534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 1026915282369413164) (lf 6494001601647080685604) (lf 1204359)) (node (lf 26940786663433) (lf 1026937269984591912) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078755344) (lf 8855446078252865290324) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986667575) (lf 5534689831825006821388) (lf 7986667575) (lf 7986667575))) (node (node (lf 7526974222789667537028) (lf 14227767307) (lf 1071957877793341482) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 8412679162496524402732) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288983) (lf 131956831289446) (lf 6510288983) (lf 6510288983)) (node (lf 3326241) (lf 828744804740546580) (lf 3326241) (lf 3326241))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 1026943867054456884) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 134703463465030) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 7969885233938512265236) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 14564253833) (lf 8486466149786613104704) (lf 14564253833) (lf 14564253833)) (node (lf 16175177957) (lf 101164196823048) (lf 16175177957) (lf 16175177957)) (node (lf 3383707) (lf 882787995705966614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 125353654517812) (lf 972878685588357156) (lf 2483134469)) (node (lf 3288703019) (lf 123152416636968) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 1080981565830021206) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 8781316788803793485836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695903) (lf 15033491552) (lf 972874283515314224) (lf 1695903)) (node (lf 34638307581975) (lf 131952938975276) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 134699302060040) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309867) (lf 765693303332274196) (lf 3309867) (lf 3309867))) (node (node (lf 1543675913) (lf 7896026204447548293148) (lf 1543675913) (lf 1543675913)) (node (lf 13356277955) (lf 7896071254737473241142) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162463) (lf 828747003898052630) (lf 3162463) (lf 3162463))) (node (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 112163810721930) (lf 1026926275271098432) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192058063) (lf 6272640657369000624136) (lf 132507192058063) (lf 132507192058063)) (node (lf 1026906486276390940) (lf 765696601867157530) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 828755801064947750) (lf 319495)) (node (lf 1062946280693907620) (lf 819749693805723692) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 136353804124246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 738667307118886924) (lf 3482023) (lf 3482023))) (node (node (lf 96766755176584) (lf 868363) (lf 122058139484240) (lf 96766755176584)) (node (lf 135802505322647) (lf 1008911876090232884) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034719) (lf 134700107366420) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244351) (lf 7969732111551181389844) (lf 3244351) (lf 3244351))) (node (node (lf 87421711769747) (lf 105563585773596) (lf 87421711769747) (lf 87421711769747)) (node (lf 11953940561512599404548) (lf 8855392018564662329398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 828752501456273430) (lf 3457383) (lf 3457383))) (node (node (lf 55528894275619) (lf 426024) (lf 55528894275619) (lf 55528894275619)) (node (lf 990904631520952460) (lf 8855392030659290234956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175186156) (lf 828759097586614280) (lf 16175186156) (lf 16175186156)) (node (lf 105557411561479) (lf 891802890870751264) (lf 105557411561479) (lf 105557411561479))))) (node (node (node (node (lf 286731) (lf 131948911853579) (lf 972885277557686304) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1116998268757737512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 8265105231896812109908) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 909801896888844296) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 1117004867103031372) (lf 972868784883367974) (lf 42334217805837)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 131956428636256) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 909828289194442764) (lf 3227927) (lf 3227927))) (node (node (lf 5704491029) (lf 6715389547731715719196) (lf 118754235842640) (lf 5704491029)) (node (lf 104465551409306) (lf 1117009263874179124) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457315872) (lf 1103478676869480486) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375437) (lf 101165002522644) (lf 3375437) (lf 3375437))) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511622) (lf 9150503900445091135552) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500738601) (lf 675614717875765256) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506547) (lf 792716004769005590) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335435) (lf 11543085063) (lf 8191102056431446442020) (lf 1335435)) (node (lf 57727649128485) (lf 1117009263874179112) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704933443) (lf 8855464092651374805076) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 385041) (lf 1035945571099918422) (lf 1071950177185366058) (lf 385041)) (node (lf 1466419) (lf 11543461932) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 16643981418) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 8191029990041315360788) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 954848888547082268) (lf 5838921751) (lf 5838921751)) (node (lf 35738356162593) (lf 15033172020) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 16443179112) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 909808495569223700) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 126454307012636) (lf 14966841503) (lf 14966841503)) (node (lf 13289160840) (lf 117660629778496) (lf 13289160840) (lf 13289160840)) (node (lf 15906676909) (lf 999873890375434248) (lf 15906676909) (lf 15906676909)) (node (lf 774704907143184412) (lf 891795196571336726) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9463472261) (lf 131948911951883) (lf 882795692287361060) (lf 9463472261)) (node (lf 26941055082509) (lf 1080989262411497512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 8855446079352376918102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 7010438364923710062604) (lf 2007261) (lf 2007261))) (node (node (lf 2214731789) (lf 1080989264223535204) (lf 909834889216999492) (lf 2214731789)) (node (lf 101717107957927) (lf 954863182198259764) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 134702523580428) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 81369229426708) (lf 3244337) (lf 3244337))) (node (node (lf 5972877321) (lf 8486322014807327686684) (lf 5972877321) (lf 5972877321)) (node (lf 13624729795) (lf 8855301946572114755638) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 6124949611188743929864) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 693636812966674454) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 11543085096) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1035933474525855808) (lf 44535388921869) (lf 44535388921869)) (node (lf 16108085454) (lf 7453232278088559411208) (lf 16108085454) (lf 16108085454)) (node (lf 1080949679992307723) (lf 84667764310042) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1368199) (lf 1116992772206690358) (lf 792724800862027814) (lf 1368199)) (node (lf 3288719403) (lf 963864884029063212) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 15301640282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 909804095509102604) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 16643981323) (lf 118759604682840) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1080969471201902644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393488019486) (lf 134700241584150) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8855401025763917086774) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 666607517010395144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 8191093041535610290198) (lf 3359083) (lf 3359083))) (node (node (lf 55528894341157) (lf 963870381587218472) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 8855401037858544992332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175169712) (lf 8191147077034557440008) (lf 16175169712) (lf 16175169712)) (node (lf 112155286634507) (lf 90166933094432) (lf 112155286634507) (lf 112155286634507))))) (node (node (node (node (lf 548899) (lf 327687) (lf 972888576092618784) (lf 548899)) (node (lf 100066766635142) (lf 1026932871938015272) (lf 100066766635142) (lf 100066766635142)) (node (lf 62128917192781) (lf 8855401042256591503444) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 999873890375827464) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098442) (lf 1026937272333533268) (lf 8191327237512327004198) (lf 81000834017453136398098442)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076770979996205891734) (lf 9150621013826612281444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490073) (lf 909804097522712588) (lf 3490073) (lf 3490073))) (node (node (lf 117108525670547) (lf 7895981168451274506268) (lf 999917871512141912) (lf 117108525670547)) (node (lf 434221) (lf 1026938369496236084) (lf 434221) (lf 434221)) (node (lf 15101313244) (lf 1103478677137915946) (lf 15101313244) (lf 15101313244)) (node (lf 3490125) (lf 1071957876316946452) (lf 3490125) (lf 3490125))) (node (node (lf 6375612447) (lf 8412724189696705167388) (lf 6375612447) (lf 6375612447)) (node (lf 15503777987) (lf 8412670166292385923136) (lf 15503777987) (lf 15503777987)) (node (lf 13282196226605860044840) (lf 7010456377123196321800) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424633) (lf 999900282413105174) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 112159514787892) (lf 765702103586127908) (lf 1597603)) (node (lf 10920940892388331929608) (lf 1026938369496236072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5839151123) (lf 8855473099850629562452) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 136348770959450) (lf 855780691592855600) (lf 1187979)) (node (lf 12282388643) (lf 123156845821996) (lf 12282388643) (lf 12282388643)) (node (lf 14564384981) (lf 1103464381204840456) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 6272586620770541846548) (lf 3309863) (lf 3309863))) (node (node (lf 118209782145171) (lf 1035913683047710748) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115624272048) (lf 1080990361923141684) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 134703462809670) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 1071938082557263892) (lf 3490135) (lf 3490135))) (node (node (lf 4362346525) (lf 131951865233436) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1116998268757950528) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 828752500516749320) (lf 62129856929871) (lf 62129856929871)) (node (lf 864776899690758172) (lf 972859988790345750) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 10000375941) (lf 1105972) (lf 972867685371740196) (lf 10000375941)) (node (lf 95119232770189) (lf 1080990361923141672) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 8855464093750886432854) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 7969669056758351577100) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 15301959780) (lf 999907981276201030) (lf 3288473609)) (node (lf 135802505339063) (lf 1026920777309929524) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 134700106776596) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797))) (node (node (lf 5972959241) (lf 7822284264148849655836) (lf 5972959241) (lf 5972959241)) (node (lf 15235375299) (lf 8265060179407863906358) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7453115184498247565320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 101165136347158) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 12885770304) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 747672311913824264) (lf 62129856913489) (lf 62129856913489)) (node (lf 94567060045864) (lf 101165405175834) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 9731907717) (lf 105562176700480) (lf 891813892429758502) (lf 9731907717)) (node (lf 3154468903) (lf 94565113954348) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 16643981402) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 7453223273088327909388) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 819740897712603164) (lf 107759119499332) (lf 10403111059)) (node (lf 12886417590) (lf 963882476215304244) (lf 12886417590) (lf 12886417590)) (node (lf 123160269340878) (lf 16442523680) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293509) (lf 747678908983590932) (lf 3293509) (lf 3293509))) (node (node (lf 1946378261) (lf 8265096193911231774748) (lf 1946378261) (lf 1946378261)) (node (lf 15369674949) (lf 8412724203990356328502) (lf 15369674949) (lf 15369674949)) (node (lf 1071983720075411622) (lf 675614713043927048) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506539) (lf 7305658333195195957270) (lf 3506539) (lf 3506539))) (node (node (lf 125905692565637) (lf 1035927976698888232) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 13690945612) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 101164197216264) (lf 811091) (lf 811091)) (node (lf 117657073008680) (lf 972868784883023904) (lf 117657073008680) (lf 117657073008680))))) (node (node (node (node (lf 1204357) (lf 819749699241558060) (lf 130849266335776) (lf 1204357)) (node (lf 1035927981061849222) (lf 13690830888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502292496) (lf 14227816532) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 972852293282758664) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 1117009264881107028) (lf 1071947978162110502) (lf 112710479093893)) (node (lf 106114751766673) (lf 8412670155297269645356) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 131956697071716) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 675621310113693716) (lf 3277083) (lf 3277083))) (node (node (lf 116558702747794) (lf 8486276978811053899804) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 14362001460) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 134701986218032) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 7453367392674450538516) (lf 3260753) (lf 3260753))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 9150539929242110165056) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 8191047997842755108872) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 7453340372176197894166) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 117657073008692) (lf 792723701350400036) (lf 1409359877)) (node (lf 11611234467) (lf 123151745499176) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 14227947604) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 666609716033650700) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302667) (lf 1026943867054456843) (lf 972874282441506864) (lf 1302667)) (node (lf 3557187621) (lf 8855473077860397006892) (lf 3557187621) (lf 3557187621)) (node (lf 16711885015) (lf 1103478674856214536) (lf 16711885015) (lf 16711885015)) (node (lf 3457321) (lf 7969687075554907602964) (lf 3457321) (lf 3457321))) (node (node (lf 963870385950048390) (lf 10469408796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 1117024657037197364) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339076) (lf 134706147213392) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391835) (lf 999880488116797460) (lf 3391835) (lf 3391835))) (node (node (lf 6509830161) (lf 864785690750451752) (lf 6509830161) (lf 6509830161)) (node (lf 113813212455107) (lf 1008911876761583680) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833839) (lf 7969732104954111623176) (lf 61030076833839) (lf 61030076833839)) (node (lf 963856091493089308) (lf 972859989864153110) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 13221666949) (lf 918834388602028086) (lf 8191327236412815376420) (lf 13221666949)) (node (lf 130304007577765) (lf 868392) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 126458199326806) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 6272586616372495335436) (lf 3260675) (lf 3260675))) (node (node (lf 5436219409) (lf 15436177510) (lf 972888582535184458) (lf 5436219409)) (node (lf 105015642841255) (lf 918839882200645684) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 134702523645972) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 7231862348601457147924) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 8486367050803601473564) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 9150503894947532996662) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 5534689829625983565832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 82468741054486) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 125351036878888) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138960) (lf 7453250292487068925960) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 9060122664) (lf 8191210137324945391642) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 221195) (lf 954875276826345479) (lf 999900283486847014) (lf 221195)) (node (lf 7449468967) (lf 7084369473998944649260) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 125359358771296) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 747674510937079820) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 1008892084880736284) (lf 108858631127110) (lf 14161240211)) (node (lf 136352328261814) (lf 1117004865827602484) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926440472734) (lf 1103486373316771876) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227975) (lf 765693307493105684) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 8855392004271011168284) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 9150593966940080570422) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 6493929528659879837704) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342703) (lf 7969759134248457289750) (lf 3342703) (lf 3342703))) (node (node (lf 125355399856260) (lf 918839882200645672) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 7453340364479616499720) (lf 2023669) (lf 2023669)) (node (lf 123154631229480) (lf 96764002959392) (lf 123154631229480) (lf 123154631229480)))))) (node (node (node (node (node (lf 286725) (lf 126453166161960) (lf 122058139484192) (lf 286725)) (node (lf 56628540203047) (lf 1035933474257109032) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 9150666036628746534988) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1035940073810214988) (lf 8191246172719034187814) (lf 1400971)) (node (lf 35737416605737) (lf 7822284272944942678060) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 1080987063388291168) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 792710507210866700) (lf 3260687) (lf 3260687))) (node (node (lf 46731190509587) (lf 1116978477548240924) (lf 972888577166475338) (lf 46731190509587)) (node (lf 12752142490) (lf 1035944469373550644) (lf 12752142490) (lf 12752142490)) (node (lf 53332689952801) (lf 1103503965503078436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 882806691967041556) (lf 3195211) (lf 3195211))) (node (node (lf 120956816408716) (lf 8412679153700431380508) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687948871) (lf 12214681654) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 675614716265152520) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359091) (lf 792716003158392854) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 94565113888779) (lf 828753601907441700) (lf 1335431)) (node (lf 57727649128487) (lf 1035944469373550632) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 117653784674315) (lf 909820590197129258) (lf 7527046280383705464964)) (node (lf 131954281685164) (lf 8486466138791496826924) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120901719) (lf 136354877866086) (lf 8120901719) (lf 8120901719)) (node (lf 3195173) (lf 7010438369321756573716) (lf 3195173) (lf 3195173))) (node (node (lf 3691175955) (lf 819740897712701468) (lf 3691175955) (lf 3691175955)) (node (lf 12819292319) (lf 1035951066443415604) (lf 12819292319) (lf 12819292319)) (node (lf 7181459523) (lf 16443179088) (lf 7181459523) (lf 7181459523)) (node (lf 3424597) (lf 891794097059708948) (lf 3424597) (lf 3424597))) (node (node (lf 14966579355) (lf 125354795368476) (lf 14966579355) (lf 14966579355)) (node (lf 14564237449) (lf 963875880487796800) (lf 14564237449) (lf 14564237449)) (node (lf 16175177933) (lf 891787497707929608) (lf 16175177933) (lf 16175177933)) (node (lf 85770966990876) (lf 7969876227838769135638) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 4630618117) (lf 7113965579) (lf 999900283352629284) (lf 4630618117)) (node (lf 26941055131661) (lf 1117015860944044072) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 14362034262) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 6124994649384040972300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 927828394321723526) (lf 15033171979) (lf 8781623053369664536624) (lf 927828394321723526)) (node (lf 11437512784544503578662) (lf 136350985551916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 101165002129428) (lf 3326251) (lf 3326251))) (node (node (lf 5972877333) (lf 819740900128636956) (lf 5972877333) (lf 5972877333)) (node (lf 13624713411) (lf 8265006136212335362102) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 5534653800828964536328) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 7010456384819777716246) (lf 3277151) (lf 3277151))) (node (node (lf 2885984291) (lf 94565113888808) (lf 2885984291) (lf 2885984291)) (node (lf 113263322349706) (lf 8855464081656258527296) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436235982) (lf 6494001586253917896712) (lf 131957436235982) (lf 131957436235982)) (node (lf 1035913685531148316) (lf 855768595756744730) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 581639) (lf 100061598367755) (lf 828759099599880230) (lf 581639)) (node (lf 1062946280693907596) (lf 864785690750517292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 1035951066443415642) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 747674506507845644) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 12348883024) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1026926274868150324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001999) (lf 134700240994326) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309887) (lf 8191093040436098662420) (lf 3309887) (lf 3309887))) (node (node (lf 10671595675) (lf 7822338307344378200092) (lf 10671595675) (lf 10671595675)) (node (lf 14295802051) (lf 116560447045686) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178857) (lf 7305649325995941199894) (lf 3178857) (lf 3178857))) (node (node (lf 29140078370853) (lf 864791188308672552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062962225558880396) (lf 116561923440716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 7305703361494888349704) (lf 132507124990128) (lf 132507124990128)) (node (lf 105557411561483) (lf 90165322481696) (lf 105557411561483) (lf 105557411561483))))) (node (node (node (node (lf 548875) (lf 131950724382760) (lf 107759119400992) (lf 548875)) (node (lf 88859811120685952419553286) (lf 12885426216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 8412679184486756958292) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 13691347020) (lf 999890383050244134) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 8412580083304722071596) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 136354475212896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 101164465651724) (lf 3277079) (lf 3277079))) (node (node (lf 3556941829) (lf 7084324429206577840156) (lf 1071975465952673872) (lf 3556941829)) (node (lf 532533) (lf 14227767348) (lf 532533) (lf 532533)) (node (lf 1585320401054597152) (lf 134702523793446) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391821) (lf 972878684514615316) (lf 3391821) (lf 3391821))) (node (node (lf 2214846491) (lf 85769021243420) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 112163071557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 693629111553441800) (lf 66528037642281) (lf 66528037642281)) (node (lf 3252619) (lf 909828289865531414) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 11543085067) (lf 747687705076613156) (lf 1597579)) (node (lf 57727112224777) (lf 14227767336) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933395) (lf 9150611997831264501844) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 647199) (lf 14362402902) (lf 101166881570864) (lf 647199)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 136355548954736) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 675621314945531924) (lf 3211559) (lf 3211559))) (node (node (lf 84023517546408279781031942) (lf 963856087936040988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362477601) (lf 1080989262411497524) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 134702925938750) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 972858889278717972) (lf 3359063) (lf 3359063))) (node (node (lf 53328528793629) (lf 1080949679992946716) (lf 53328528793629) (lf 53328528793629)) (node (lf 118760544960648) (lf 1026926274868363328) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906480301) (lf 74773770272776) (lf 15906480301) (lf 15906480301)) (node (lf 85770967089180) (lf 909809593470238742) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 10000343173) (lf 136348502523956) (lf 891802891542118436) (lf 10000343173)) (node (lf 97318390292645) (lf 1117018059967332392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 9150593984532266614870) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 7231799293808627335180) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 1117018061242564708) (lf 107764488208452) (lf 3288473613)) (node (lf 101717107957911) (lf 963870381587218484) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 134699570298892) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 972858889278324756) (lf 3309873) (lf 3309873))) (node (node (lf 2214764553) (lf 819740901202378780) (lf 2214764553) (lf 2214764553)) (node (lf 14161600707) (lf 105565330604086) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 6493884492663606050824) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440993) (lf 738672804677025814) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 100059182432296) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 8855473088855513284672) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235982) (lf 747672310303211528) (lf 131957436235982) (lf 131957436235982)) (node (lf 1080949681804935196) (lf 972862187813208090) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 8781442903887011250214) (lf 1630343)) (node (lf 3288719399) (lf 1008900880973856812) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 15435874394) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 972854491231813644) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 16644137080) (lf 1071975470918910040) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1116998268757737524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913148743045081579550) (lf 134700510019610) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178821) (lf 747678907372978196) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 112160655638556) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295867589) (lf 117659958689846) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 7969660047360073564168) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 738672809240461334) (lf 3391851) (lf 3391851))) (node (node (lf 55528894275589) (lf 100061598367784) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695823) (lf 117661435084876) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 792708308187611144) (lf 974947) (lf 974947)) (node (lf 116557292929064) (lf 792724797103849504) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 77978150488493595035746308) (lf 327691) (lf 118753162035232) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 1035940071326973992) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750395921) (lf 9150548947436481200212) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007253) (lf 74773770665992) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 1026937269984591883) (lf 972868785957175334) (lf 95118293082253)) (node (lf 91882494582086001678942224) (lf 105564659515436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061472918) (lf 126459138850916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522841) (lf 972854492306014220) (lf 3522841) (lf 3522841))) (node (node (lf 117108525670533) (lf 774704903854850076) (lf 1071975465952804952) (lf 117108525670533)) (node (lf 434205) (lf 1035945568885194804) (lf 434205) (lf 434205)) (node (lf 15101313240) (lf 134701583761450) (lf 15101313240) (lf 15101313240)) (node (lf 3178833) (lf 7969849205141493235732) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 8486511165991677591580) (lf 2080595991) (lf 2080595991)) (node (lf 14430101703) (lf 8486457142587358347328) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860028456) (lf 7305604282303086018568) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3449251) (lf 101165136936982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929076) (lf 828759099465662500) (lf 7158066364012550996100)) (node (lf 1400875) (lf 117654858416168) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 9150621005030519259220) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264484952) (lf 7231790286609372577804) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187975) (lf 1106010) (lf 7969885249331675054128) (lf 1187975)) (node (lf 12282388627) (lf 8855464070661142249516) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 134699301470216) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326247) (lf 7305604288900155785236) (lf 3326247) (lf 3326247))) (node (node (lf 118209782210711) (lf 85769020932124) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953567416) (lf 1117019159478976564) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 134703731048522) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 8191327227616722354196) (lf 3178841) (lf 3178841))) (node (node (lf 6509830173) (lf 136349911810076) (lf 6509830173) (lf 6509830173)) (node (lf 58829979623499) (lf 12885639232) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 7305649318299359805448) (lf 62129856929839) (lf 62129856929839)) (node (lf 918820095219302428) (lf 82470352060438) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 11074117765) (lf 425995) (lf 999889283538616356) (lf 11074117765)) (node (lf 130303739125925) (lf 1117019159478976552) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237829) (lf 125358687682646) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 675616916899020812) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 126453166194790) (lf 108864000032838) (lf 5435957257)) (node (lf 101717107859607) (lf 1035927976698888244) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1103472078591655956) (lf 15101304989) (lf 15101304989)) (node (lf 3473717) (lf 6272631656766815633428) (lf 3473717) (lf 3473717))) (node (node (lf 1261056276323024916) (lf 7896071240443822080028) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1613893) (lf 8412634131997808754742) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 630578719991365640) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 855766396733489174) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 117653515960360) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 9150666030031676768320) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856913457) (lf 8781397851398063046664) (lf 62129856913457) (lf 62129856913457)) (node (lf 94560953106443) (lf 972878684917268506) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 79174032212100) (lf 1116998270033264704) (lf 909828290939273254) (lf 79174032212100)) (node (lf 4228243499) (lf 1080958476085526572) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 8486529217773582450784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 738667311682322444) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 864776894657396764) (lf 1071964470836527172) (lf 12013723795)) (node (lf 136352328261814) (lf 1008918473160097844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926440472734) (lf 1103473179177041956) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 8781397857995132813332) (lf 3342661) (lf 3342661))) (node (node (lf 1946378253) (lf 8412670146501176623132) (lf 1946378253) (lf 1946378253)) (node (lf 14295801989) (lf 8486511180285328752694) (lf 14295801989) (lf 14295801989)) (node (lf 1108012517094375590) (lf 6051207670890045292552) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162479) (lf 747680006884605974) (lf 3162479) (lf 3162479))) (node (node (lf 94569074278532) (lf 100062672109608) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 8486511192379956658252) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 972878683709308936) (lf 811059) (lf 811059)) (node (lf 9060433960) (lf 999890383049900064) (lf 9060433960) (lf 9060433960))))) (node (node (node (node (lf 1335429) (lf 918828887084204043) (lf 999917870841004064) (lf 1335429)) (node (lf 26940786663461) (lf 963886874261880872) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540220432) (lf 8412724220483030745172) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 8781623031379431981064) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552835717) (lf 1117009265149542484) (lf 828759099868315690) (lf 112711552835717)) (node (lf 132504104607917) (lf 954857686116761644) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 136354743648356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 6051207677487115059220) (lf 3293467) (lf 3293467))) (node (node (lf 116558232961156) (lf 774704904928591900) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 126450683035700) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 1103500667773452336) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 882786896194338836) (lf 3293521) (lf 3293521))) (node (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 116561118134336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098538) (lf 738665108095631368) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 7969849206241004863510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 6040223755) (lf 8781442902787499622436) (lf 2483101701)) (node (lf 94569476931722) (lf 737320) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 9150666041026793046100) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 7969660049559096819724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 1026943869671735392) (lf 999895880608383024) (lf 1695883)) (node (lf 3557072917) (lf 126455380754476) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 134702523547656) (lf 15101272277) (lf 15101272277)) (node (lf 3522857) (lf 693635713455046676) (lf 3522857) (lf 3522857))) (node (node (lf 963870386419851398) (lf 7084369465202851627036) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 16107044916) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339044) (lf 134704670769240) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440987) (lf 1071938082557460500) (lf 3440987) (lf 3440987))) (node (node (lf 6510092321) (lf 918828887084204072) (lf 6510092321) (lf 6510092321)) (node (lf 927853687049044106) (lf 8855446067257749012544) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110620845065368920025317422) (lf 8191093033839028895752) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85767946993675) (lf 999881587628425238) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 13221798021) (lf 918834388870463542) (lf 972867686445547556) (lf 13221798021)) (node (lf 130304007577741) (lf 1117024657037197352) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 14362165334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 131948912394251) (lf 111063023288394) (lf 9731940489)) (node (lf 105015642841239) (lf 954868679756480564) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008927826794610844) (lf 1103489670777962516) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408183) (lf 7305649324896429572116) (lf 3408183) (lf 3408183))) (node (node (lf 10404098780955983101962) (lf 864776897476165660) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042086981) (lf 112162400469046) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 5682263782215928414216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 972859988789952534) (lf 3539301) (lf 3539301))) (node (node (lf 8338730055520019054755) (lf 126450682724392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849485) (lf 8412670172889455689804) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662138928) (lf 765686708812726280) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3489988619) (lf 747687700647411744) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 352267) (lf 954875276826345483) (lf 101166210678822) (lf 352267)) (node (lf 7449600047) (lf 7896026213243641315372) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 1035951066711900256) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 7453250294686092181516) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1026906483658653724) (lf 1071965570347958342) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 13690830900) (lf 16644571321) (lf 16644571321)) (node (lf 122609909481630) (lf 1103489671851704356) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260743) (lf 828759098391920660) (lf 3260743) (lf 3260743))) (node (node (lf 121506572230805) (lf 9150539909450900865052) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311429) (lf 123157516910646) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408241) (lf 765694407004733462) (lf 3408241) (lf 3408241))) (node (node (lf 1026915284114751620) (lf 954868679756480552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 125358016593996) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267)) (node (lf 125353386082344) (lf 1071953475719790624) (lf 125353386082344) (lf 125353386082344)))))))
set_option maxRecDepth 524288 in
private def p34170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a32bc7a10cad1b8e3d086f08d4f1e8435345fb8f1a17ea330c7870bf50c6e371831a802f198400b465d8cba005a32cc659002d195e32b8016a35301948d44e6d831e39b2920c6270c8145ee043917a8c8f184c32340ab810602aa053c083014d152e30a854a842b01b410a43c181120f021e2c089078908660368218842f01b410b421b80da086a11fc087047d118630b8460827301ac09c413f80d604fa0a0c06b0281029604180a48147020c05140a9810602a209ec06b027904ee035813a8a9318542a445518c2a15422a6c6150a99153e30a854e88cf185c23344638c2e118a22fc61708bd119630b84648c87184c32146458c261912894c085225105ae042816aa47f189c8c3421d80da08726b5cd6b02e63552359c06b0d6539b603e80e902de057a365c6cb02e205bc71d46cb9cda05cc76546c18d961b021cfc06f073d1b9634686e48dcf1d24373470b8dd21c2a91ec0250062085291dc033070548e60f59132a46f07340fe5235839a07ea343c39b092902ce34380b2a367013403491b2a46701448b05231809a4582917c0e300ed2fa62388be880ef009c00f80768cc7198c049522d87321042915c6f90cd548a634c86faa35309d48d447078f421c1a913c087018d0f0e04483c28d03018405986810f3e19ac03980070401489615080c6a447174c2e3c5530b8d488625c8518878f02241e3521f80da031a90ec5cd0ba6108a90dc0bb055548662d989ac8cb7088432d521787e201841a1838aa42b01841c5521381661a043cf8717083d4846331808e8d171a2c059520f898e13ba906c507092d196e030865aa41711c41ff865f8cbe0e32904c68101650806100820a8f131e8c3c485faa40f1c5c20e520580b60462901c5530ba14806196829aa3ff141c21151b7802e02cc8db86568d8b1d2436251fd80d606ac23e813a8de71e3c37951fb839e099a381c6e90e0547e617882fa8cc7198c05951f780ae09548fac1cf03ed1a0e34180b2a37302cc8dc815e892f02cc21184970d0147ce19982f0a3e30b4419c51bf839a46fa8e9c05b23a547be076806b035204e28f6c63505fd47ae3378678a3d310c427184cca3cf138c63e51e58856112a11cc07f0471457e034804f22bd478e39086e90cfd19f636287490cf94786070825b0549470604180e104b647028efd1df1612043449b51df821604444bd46bd8f0a1af28eec0b9018247128cfc42b095a467a333c6670e55476e8b7850c8e7b1e8c39e51d98a1a45bc31d47958f2e1e52344c68901651c963d18724a3af15fc89951d5881e13ea8e9c1cd03ed46ae03581a923551ac63c786b08cdf1e3c33751c380c602cc8e1812ea3a31b0436582968cef1e8433b51cba34a0a5a8d7c5fb235e1d528e0c05701451bf603f80650396472c11d86af0d6b1e8436046ad80ca472a331c6810f3e19d232fc7030166198c34546558d5a1ad432a865f0cd61c048e046858d0a02ca32dc0b30d021a1432a865b0cd61bf48e0d1c100e5473e059838b0d0a47363c786fca397072c10551c9868611c41c751c7811e0a5433b86cb8f421b2a8e2c04f00ed1a363c7868ca3871a343c786848d9f197c36751c180120e2a8dfc06d05a2085234ec7790d3946f60f58c48a36346c435651bb8f3e1ab234cc7a10d311be63cf86f8a3731a648dbc7a10d0546d605c82a4a367037c03b46b381da04e2347c68f0ef21aca8d8c79f0cd546be3d28786a29f02248a751ad8cbe1ad23b7c7a30edd46ae169813884031ad4059865f0d1107e60fc801f040146a60e58208a34f0a548d2c0b30d921e7c34051a380da073410a478380da073410b46658cca1e0a8d0c021006a07da370c61706de136422f46698cd21b820ebc1d703b218428bcc4dd22f1190630984c10c81467e226919d8e5618ec333c6670f35466e04c83eca3331e4c36ac7a30da9465e315861305e619128cad151006d464e28684290e9e1c9c22646dd8f4a1b728c8c7250f461d32538c30f14e1463e215844ca31b04b4164518b8c52184c25e86408f171e2c2fd47278f2e1c9a34ac6670d294626391873b8f4a1cea8c3c6130c814616391872f8f4a1cba8c1c30706120ae411f5181a2fa18428bfc2a3018d45f601880330a6945ee0ee823ea2f302640c351778c4a12940968474a2eb17fc89a465386c6005c377879f0ca545ce31b91718a1645be3ca87970e9d45b630a85490c9e117a8b5c429089545a60e881cf0615459e1859165810e073c11f51638916120c07f516180d2457e0718076877f0d341df515d811210141a683c6a2b703b408c5159823200c40fe51578dfe45563bc868ea2a702fc0618036a2a307440e98610a29f101c1e3514d8c5213d28a5c06f0c82189c314839ea29317948a3c40f018d45160798442a28713541f446478c4e191a8a0c06900ed1d163cf8744a27f03b408d513d89aa0fb2324c6130c9144ee20e84f98df2125e3cf8716877f022420283be8923125c303849089eb13e406284f4a273187c257863aa26f180489ac4dd0ca116861db85a0a26718e429f91318f261d5e3d18756a25f1354328512d876e1342895c61d094e18ea894c0fd02d5449e3058607042a15da892d125184a127c6265125894612a460a51238c3e18ea890c31306322a4a88fc9610622248288ec43b087a00da10ec1d50439446e27184310995) (ReplayFast.packedGroup 6 0x3b129c3c72b08954e16041802b0036021408f8188a7070edc88d538189ba0fa2762c5a71d894dfe041801b010e00b40fe8268a6fb020c043826704c616b4334537b897e117a9bcc75b0dad3ad60418087053e3ad29bbc64f04cd4dbe041808526dd1a1e3168686a6eb134c25992e28ed31da434453739d8205c47154ec58112020c1f44e698a3e14fa72ec0871cba39a40b881731d8939a672e8083010e38bc0b78e68a6e3163c31c536f89ae061a9b6c3b70b394dae2c5853ea6d30edc26548398956463a3ddc7bb021a042c41c47bb8f6204443dd4e9b9d3638940b88e9ca31b18948c653678852128422653658c4a04b4250810d08ea46142265363876e168a954c6db0e591e96041802b003602143d281829f8b13842664eb58b52099a72ec083010e021472e8fc502f23ad23cec3f9255119a600d802d03f90b2630f82c90c7619a43ce5361810602149afc64f030d4d7601580bd02714d6e333844ca6b318a43225357816a0aa2737c1731cdd4d560ea8216a6a70164053535183b60774308534fa236128c9a6c4e326971cf43a6850ca69301fc1368688a68f15741c6534581020fec3a95343846241fa9a0c27b03421a1299fc05501c20944053533d9d26010c789533b8a3e44ca99cc42b09994cde8988638a65301ac99453358a3e1502999c3cd079638da998d2c30b3d4cbe2ef932d8cca1e62995ce3f029a3892994c06f0921471e2cd91c6a64f0f340485325898e0ee2991c05b023d19f633e8238a643065c075815ea63f47ac047531d80be00da98dc1c7049608e298cc531262f18bc30846c184da0a543608238a62b10042aa838aa627176414d5311834603d40a0530f84be4c3607080a6a6170c841598304a6131374050818aa60f4c1c98489e30b162cc2984c58f0b122772983cb3d13c216345975193893a464a982c51d0a7d4c0e214849d08994c063b08754a5ff134c22f41238c56190a08ec123003a047297ec60b0a914bee29e92f98eb21dc297bc5a50bd94bd68c386050a954bce39287570a7a17d422552f18c2a1942977c0a107d94bb63188498a5d718c417552e986ea4b9e21c8462a5cb0dd423352e388721182970c37b0a9d4b7e24d8512a5bb1d34285516d86ea45b296dc36525b31b8c38c52d78f2618ea96ac1bf0a1d4b4e08b8464a5a314bc2968036a59f12a4225835707d94b3625f8512a5970a7c19c52c9853e17a2963c08100f64b02962c08100fe4aea961c7950ee14b0620a83d4a57f47a439f92bd8f2a18ea95dc51f0b454ae621584d0a56f019438091cd235a1a14006820aa56b02041fe8752a56700740fb52b180b20292957c3c3078e0d1c89e4fdd80b607f27a5cf4b032e4aba7a5cf4b1e8e067c7ee4f4b833a06640d08f4aa55f066c0cc8fa0a55b19dc37d52ab81ae032c06a8e84a5530d0c953c38b245601ca952c06308e21e348ab812ea54705e4047431f84e20cb418f52a18c2a07f294fc04101aa08c4039529d84e20cb434486e78dce0c7a94dc4d703154a6602680a4a52f16bc1f5529581761732949c1a302714a46068804707a2024a8e3c243038e471a947c03f00e54a3601980f101e60e7c2b4c5630ad21842945c5350c214a2626c92878c2e1942942c08303114a0e26d8650a50346cc0c1527f89ba029a16dc2cf05b649f61a8834f0c2146e603f8277237149ee8d8820aa4f31dcc39f84caa4ef102c1cf527587ea1d4a939c06b0352031a938c1ab027149be00e9140a4db0974328526b8b4e1942934c32924cf0acc18552658556498e2d48268a4c30c8c0635147835a451a92fc4b508721b8292ec5090839496e19f8388a4b3082c92bc0150715495620785cea29700ec065914aa4a303640bc804324a1494e1e88090a4a3091c8a5524f8ba6165a926c6130ca1492e238812ea4930d141cf524784c21942922d1b12351490e3378072a42b01448a0520985860bd2900c55923ff0cfc1c551d18a3a44ca8e4c40d018d471e13691d10475471601881fea2b30dc42d591750a911cd639a85faa297023c33e823a86970d2c1a48610a243066c3a9511f809e45023d1c26f043e1e8a3d2c11f09b6061a3d1c0cf008a09343d042ef84821df2173c2e70c120bba3d0c07b238d198e03d866284030194100465580ce19523cfc0d708391e5e1fa91fe8f1f09c4900478d87f647223c5c61322951e1e02d91588f0b0fcc90a46fd84ea1bf23bec05b03ed01ce030807282bf01f40af420980ca0822049c07b012508ee03f823a82c301f40b0416380fa058a1c5c0670715023e03d808e877702041dd438980ce0e221c7c067071d0e36033838c841b0194106421180ca0842105c0650415083e032820e825f018c09743b981020ee2048c07b0121025603d80948ef710541e94779a242447a3bbc06b23891dce3cb878a8e671e5c39947598f2e1d62387c7a30e1d19663c786588e731e3c39c46a98f1e1aa23a9c79f24111c163cf87768ddb1e7c38246db8dda1b6a35fc6ed0d7d1a5e37686968ea31d4c3a847438ea61d0a39ac7530e691cae3a9872a8e2b1d4c38a476d8f0a1dca3b2c7850ec91c4e3c287128eb71e143ad46618f4a19823b5c7a50ed91d863d287608dd31ba43be47498dd21daa390c6e90e411bde37486f686371d2418d47698e921dea3a3c7490ed11aae3a486aa8de31de43a346a38ef2)) (q (ReplayFast.packedGroup 6 0x519e333912a917b209c2d688c88ff70c5441785ad0ff64b1446947fb903e0c5441785ad010201ec3b887750eb21c5496383d728ce22f428f936b0ff5519e327946706be2294a34c4bf0a31519e41785ad11a5207ea3385ad0b56207aa33d467110a16bc18a8822a8cf519ca34946b0b4e20a618a8828a8d751a440fc315103d51a62d485af1115519e18a94670b5e2224962851f0ee21d649b587eca8cf209c962851f0ee21d649b587d6a8cb0acc174546382224d9a9b5c1eb26d5518625a845ea8bf117ca2ec607230d516e2f785a2a8b3130c28c54578b0207a435dc233260a1d5c35d5455806200740fe5453839a0862953d2c30c750836953820ca8a318bc176944f8c1a15da996c5e1265a18f232ad2a70ca9513620781ad09f54cd686f90f30b36428a7e7c35f266939be18b831914f1398e7318e6f1f9d512e2698460a893188430e8ca6a88f18bc2958570a88b038c15554438616093c8b354418c62122c176543f8a12108aa1ec1c504f6082294cc0df253144fe027913ea877073c0fd54398a6600daa1bc34107960ee2a1ac1d5047d50ce07a91aa923750cca1a890b03d6246aa1ac1e703d224caa19c8f111fe07b44795431854a16a4155542f89ae503aa16c1a90651125e13880dd0bb6125a96cc0590145309e1e8804701a20fcc19f8c2724b61bec8e686e30e360d8c255841c984f0f4402380d1094212941b192d90839198e25084a5094e309a095c33f07e60f4402392910cc619e4095942ba39a0e229dcc61b0a3a4ee431c5409a81218e29e6c55d279949fe05b801924fe028a354c6790d5207c2a14c4d908c9509e30085fd09314d260fb854e8d8b08e43629348a84b110c3084e6382f205bc73146eb8ea21baaa11c3db0ca150861888296a83f0c4c14a541d82f20334048526b89aa49aaa0dc5490c161192a0cc24d0125505e3cc863ca82b071410454138c3a18eaa08c1cb04011ab613a86aca81f16a4328540d804a006430b811ea81738341e78d56a81319843c846bd8dae1af41194fc98a56152a6f7c60b0c0a12522bccdef1ba915d62bc86050ae939ae0c88e249cbf397c7e481731cd5397e0bc816f1cbd4bbe1f086509b1f16bc9774d4b9a9635846a28d5f82e2357a6a5d4091a9605cc6c7540982f205bc6a452a7802a001c95354078b4a1522a02c3650dc619b2a01c51d0a79440e03580692205049e0948127236d50069568090a7ff050c6d753fd8c560bcc32153fb83fa4fe62d68650a7ef01bc03483b0a7eb04442284dad855e36b29f8cf6b1b7a05247f453599ef205247fa4dad8a3a4c1431191ae915b01bc035843909291fce3f980c3018213ea432d18b09f91fce6d688ad00d63eec3f988650292407a456cdad0fe622b4432806b02aa3d82456c7f31b5a0534432c06f00d601a470d8d8b08de38223f9cdad26b24fc4035806f09224fd417987f310ca081491f88aca7eb01ac6d6806f092221cc9f9c30f10754fc6035806d00d242546e9814d1ef54d666d6935900d601bc248806d21d643547ca907d08de1914313862b115a219410287f2a6b3030c060935909f94fbe6fb814b1afd440e88091031ad201ac03493ed828635fa881c06b220201a46d25101a20205240a78ea4a2033b1c0a28f548d1f0844347812ea137361c0a18d6c9b5b030c06084bd098213f46d680c1018613f40128019023e01ac034909b1b16050c6b8509b80d6426c0a78eac9b5b01ac0348dad1ec2426e0128019028a052408f8ed0a10f440484c90870aaa426a880d3ed2202155c88153ed8ab2157488c53eb90f24fa618788549bdf087c6f753e7a7b245da410c149029e3aa23ffc7ff1036079c0f588209acf3c146b382291dd54f9681482291b754f8e1128221206d4f862d68550a7bf088470b53dd80de01b49edc52b0aed4f66397874a9d37042c74d518588524f5c8c29176a7af044498153d5a282007c10a431f83260c7a32ac65504154f4e1598306a7a3068c23f813aa79f07149e6c27d04154f2e08f81192793136c22f53c7883a490e921871a8e131bcc38453c5817617429e1c34707814f060eb821482c7131c0b14769832e03ac09746fd86aa1842363c01f02310a3e02e838308b60ec2144c0f9090e050211dc0810b36072c11d820104161bf435b828f0dd216fa11dc28904761b1c35a86e90d060a4c2df428985160a243b485bea77f10241aa83c092ef1db43a0483782760bc23dcc7b9021604444bb47b99266043458247af906e1ebc08887b8906f043408588368fff4efc3ff81e710854efe0f681e90fb94ef676f8ee508de3a7a9ddc06b027600ac06353b98f261d5c29e53b78c3618da9dac4390c6218429d9c4c10dc14ec62fb82c0a75f147c29e53ad89ae14528ccc589275a1d6c29f85ef0bee18e48cc82c0a75b1b5c3cc82c10be618e29d5c1eb05821b5c36c875b0e5614fc2fa844ca753193c9d3c187030a015405353a58a5615229d1c631091d4bee28f92fb0b394e862d985250b394e7e2d780a104cd4e761b48379006d48ee00e923a81570164055539b8502177a3c0c7590f014e66102907ea72f23642c28812a72b0404160527ba4f601ca9c9c10d26cd4e460f485429f4b04042264e53897a4d62727cfa51ca60f2c7274fa5879a0f3c7d2538f84ea1d4a9c6c6270c854e2e0168214a71312ec9ac4ec589aa) (q (ReplayFast.packedGroup 6 0x1d0ca7393a10b4617bca7a84a929c63212a7ac0a109ba53d2a73cc8d0222539aa3dc0a1076a31cc6358a3f0952163ca3d863ca59f0ed496787430b4617bca8152cf814231cc26e8c6d18d6147c2c484a90b461dc43ca87270c6e17c4967550daa1a13749268c42aa270c3c5e55511861e2f62a87c30f17915436a8282372a12137492683b52a1a1d0c2d1851f193d543626e924d18e9542e15782c0aa130dc44745505aa0a30f40508c712a1210ac25494f1195629742c7863ca9e700a4a795509a75a3222a83c30f17a9541626e924d195953d621594f4aa0704448cf5501861e2e7aa7fc30f17b553f61878bb6a9f7533c1ed54f98142326464484a929e218f42c68a5ca9b70bfc67d4775a9de1dd2a3dc79329e21dbca3d4775846e0ed459d8b230eea1d0c58747758b46147c59947438856028426e83b50ee21dd43938743257205740c4810129b6113aa67d4cf0bc953de0198021023d53d631d87930e4a1cf422692b9020205740c454f381860f1aa78c4dd0f261c9496754ef89ba4bc2a6dc35711d1533e20483c7068e23a2a04c5250c365022a61c44f29571cac3ae52df92ee13420eec1dd039e152a1edc3b529560f6c96f94c329762c3aa61c61529da536ca6194c1225e0c5ca6792a729c626b2953c61b254e4e82a61c61529b62cec8978b23127a2cb425494c32742538c59c54dba9b62d02a76d4c7167d533e25494cea9d7160c9db54e7885612a422687230e561cec3cd911b18c6539c652852b29d318b42b854e7a76e161c53054e58c16181424754e386e24e92a70c2eb29bf068c07a816aa9ab0d5c9d254d38bf21132981d11b23124c0aa61c42b0ee21dd4393874329a54b7e1ed94ab076a4b7a4b1c317061e258aa5ec93b06262bbaa46d4c329194b7e11b94bd29aa5304a5d831725be264c21589a70a3e168c3b8872729bb044422652df89aa4b7aa6dc317136d536618b897ca9af10242e654d5a97a2cec5878b3f127a2d0426a8b3325be5352a5ed4d7298252eca6794c7062e26dc25494bd134d535e59d8b0f165a2cfc5a084a9166624f4a6ac51f0b12168c3b887750f2a1c9c3a18637164617c4a69d2b902ea1132a5ec51f0b12168c3b88aeb8f2a18f23fdc7930c791dce29594bc87b72bac05d86132956457432883df07b61dcc1d691410556014413547738c2619441ed8aeb081202eca55915d0ff61dcaa68c3171359533e18b899ea9970c5c4c954c7862e26d23fdc3ad0aa20144a5447738c2619441ef823d22ba0ed4a6593fd298e1fec18b8981134e26d44d6899312a6147c9d0842b055e188c3b954c7a7fa531a3fdcb3f16662ce42be87faa99b0c5c4d354838a3e4daa3fdcb3f16662ce42d993a10ee21dbc3ac877f0ff6177c0f09482a997184c32884d527fa2cec8c58c8918e230f45c38c5f2993138c8c254c7842a15d2a62d49f29152baea5586130ca20f7c57554bd8c4e15c2575d4bd078e00841a38355047a45742a481fd04d60aac07183ac92bf257c57554c3862e0c3c4b054bd878e00841a3915d297a0a74a5454c1862e26c2a5fd141075552f61e3834706aa008411e826b0a9207f2a5dc317130152aea5594b988121792a5bc037057652d62208610a96710ac95c9189089552c6220813525d952be9798792a95b017c0fe54aba95640ca4adc31712b552ae1e38347054200848ae94a9a2820eb249fc317127d529e06e9212a94b147c91cc58d24711d2e39d874aa94704348cf54a1804207f2a4fc317061e2592a4ec29f0bd917a620485e8a9374674228549989521142a4bc1eb2331525614e826aa92716cc61c5491839e153aa47c6370c3a2c72a46c93906262bb2a45c93d06262bc21bfc37f291307d42a7548786e20eb23b9c7730ee1521614f9032a9070a041355481a9020c5c1878958a90324c41898ae4a8ff0c5c4bd547d8f2618daa3dc5f50b4551e67868ec70a0e3c42a3bcae7062624caa3ad475062e0c3c4aa5475925a0c4c56f4aeb926e0c4c5755473839e07f2a38c37307d951be3b693a0a86f3b3c79785071e6d257e187831712bd507630f8adaa833448c56d53d185ee34a29e3c0d7278d46e60cc91b88f43033c3d053b988120f1a9dac57f27714e662c39398a6270374989534180ca4d02952c19f25494a36206928ca4a309b4928537b808a50620b1c19b02c54d9630b93b4a68f10049a3525381a2494a951c42926c94a4e02192a2a067169c2f6479781b61e5a3c7c0d90f1d1e36033878c9cff134c9bd4e7587e250da739c1a702d5363e021941c91d313746c7482381ea4f4240fc0e305511fee2be93048faf03d494942578ff6215ca37882311d21f5c414807b00fe020473f881f0b5a095c4658e75258a1dd438a83d70a763a523ebc82311d201ec04085a90b4a215c3eb81f91ce91f5e2d285a90fad23a642b87fb11d220a42d288570ff623a4411881f079201ec03f8e73047e00d41e24e7383f21f5c739482390ae1fec411946f20660c544175033903e193c325808100f601fc2d685a9248e09644659033258a1dd438a83d70a76429a411c8570ff6207c1e4882301760f0a411c81f079223a4a3880a68faf1f5c0f581e7104523a62d488e8a8df0c54a37547180420f12400c64f25991f5e40081ed0fad51be46f85a9104d51b620a850a8ff7215c3fd88e48f930c5c3e4546ba8c6) (ReplayFast.packedGroup 6 0xc1c18480872b5956ce0428087061156c60b4957eab5f02ec27b55ad85720aec01b5285810a4a12ad5c52f03bd56a605d82a8ab4f0edc3ba54618872136ca30545f8982517aaced13706ea569cad5922709b6567424d845f08720c542528aaaab3b136cad4831515822b1c5628a9b2b3a10541db8775155556a626d85a52b5156aead384db0b5656a618a924d158d569e1ba857b09b612bcacd9159062a2b145568a9b082a0edc3ba95a515551dd627187752235569621c9460ab47181c2299186906f0c841598836ab43057489655518a9255442a8559f8a361672acec439096e117aacdc4db25e316949785599835a460aa71c5ab29c5565e8a881f6ab2b0c541878a8cab2705742685547a6160c84aa355918e7e1ccc8bb558f868e0f12ac6c7330e7d55ee0ae952aaa0f187c5c34937aa0e24da53ac5a7249924de53a8936a9ff0c5448a49c183da07ac4e043dfaaf60f7a577d4ff15dd562e31785330c2156260f681eb1395561e53d9585863224f28ecc1bf23b1560e25a8b1cab0350d4182557f847e0c2aabec64f0bc955ee1ed95798b4e4a22abbc2b326c939be737893a92470c5c491557583d22792ab9d1310c6d55c62d293a4aadf18b430854f383ce29029a4c5a52691533e2d285e4a923524411f43dba99e0f6ca4294f322ba0224aa08409078e00d41aa85a70ba208fc98585ed05460854ab686090aed55b6063823f06460c12aa0c5a70bc90f6ea6783db07862c3c20492c92a7f0c5455052c98b524b22a67c3db2a7e5504ab685a728ea0c54a678a86aadb0f0c2048315150e559e2d485e4aacb1794a1885eaaa830c3ca9f430d85660c3299bd337275d54fe1ed8b0eaa534ebc9c3d3870eb9243e4879528aa7b07b40f589bcaa5354a4aa0490f861e0c5c487519b89ba466aa97c35f2965541e18a8317123d0f6e1ed85a707bf0f141e1915d068e008405d94a887b70f6c1ef86132ace541ca9791352ac9541e1ef86132a790f7eab383db07be4eb44d843df87b60f7ca7c54918a5e5242a7ccb3b0af70c5456043dfa9e615ec1ed950707be31c4a7c8cacaa0f0f0c20492c92a0953e621594f8aa0b541c59d43db87b6184c8ae85e5081217441e38627006a0d4c1aa9505042a15daa9ec6512aca13741ef54f1861e55b21edc3db2aca135428a43db87b654f4a7854ef846e0c2a2bdd4ef0af554f61ed953d29df53bc1ef553da9e615eaa8ec30f171d15ee1e28035006654721edd56707b615ecab752d7855e1e2496b54bd86be4bca3b8c1e9226515ee2bd92270ee24ede18a8ac68ee310ac8ae83b52a7a4edc3b89137862a2ad23b8c51f062a249489b84dd0ca2180c2fe877109524ae488d815d155654ac1838499150a0c7409294bcaa7b0ed49db8315156a2a6c254953ea76f0c5455d5227862a2ab28bac58d147d15ee1da893d16662c8c5a08b2d0a3e10ac254953f15fe45d426e86510c0615ec3b8d53d0e8115ee2548b2329e645741da92b92236057458e917906160c1c11b94350646489c95d84090ee215ec3ca93b6aa7f0d7ca9f8729089555be1ed8a96aadb0c5454a54ff862229e254bc5e90e870c3c18a8a968bd329ec1888af087b71d0c14f85e907860f7c1ed939e8e8755bcab694ff07be0284ab89513061e2edc507842b0e8555b61da94ff2ada55c61878bc0aadb544c254830f176e2e3c215956caadf559c1da893d16662c8c5a08b2d085612a4ab68aff014227943a1c58d0e8555b61af844b0e521d6c389876d1f9e0f5c95d81e1011608dc134556b950a04b45555567862e559aab4c5fd0bfe15c2ab3c16d2aca0f7c18c8a7aa9e34d24a785565a9720f0aab1c1e714495586535831912594f5607193d4aabf08dc95d555d8e8e1c02a90d5210eb9556e159930b064218ac179943505d155660f589cc92230c5c48855578632249aaaac7610f21475e28e861b23ad554e15786230cc155463069166aa9f18bc176554d8a3607842a5554b8c52461aaa4c315151d551ea1a9464aa8b04b4396869702ad550e316839b091d4ede9db8b38921f0c54487554192160c44494553f8a3e54f63b695230b3954ee2619186aa2f186ca8b5539aa6624b2491c31512451bf61a986fcaa6f3f242ba9447234554d624f84a918914d2601a8021269154a61899528aa670c544895531861e0c54543552f926e0c5448f552d8812031aa95c2b306420c1a53ac31914e954a618c8a66a6930d541a39348aa4f015c0525525850209929dbc57f276d548e2d885e4aa431cac228547fa8fe2c22a8fcb07062e25e2163c31d0dba0b1aa8ec089273a15242a8835503ea00daa8dd39d0a914c160f59304aa3316c42f355178afe18e2a8ac1eb11ed54361af916aaa0b0acc98c548b8752014c1d843df87b60f7ca4f948aa9f70acc1938304a9170f6ca4583df853e099413385e907be491c1e3860300660c2ca7ac305034a05aa423c7c9108d53c6a5c83c68af718b42bd54e7822a00daa5ec2af0591258e4b194bca5bb44e456d52d3818a0ca28b7c50d22de18da967c033078d0df626c837d25a51dd639e92dc8e8712a4a78863c87b70f6ca7d950d2a0a1dd411b83b50e864b3c6208a2f0b1e53d43b887950c72186ca7354f5a742539ea718c38a8f71dc43ca9370a59f08dc6208c310a3e4aec3b8875926d628ba3a1d4d7275a45741da92cf28f6)))) (q (q (ReplayFast.packedGroup 6 0x4c2c1908339054608fc00f8027023e062c04c80a6ab772a5c28f91892b76592cb1695bb2c9604247d2d60f1f4a593618a8ada9f4b0c5426b9221275a2c742708fa4ac97147cb128976ab7756c4084930b064208fcadd9649803e047c94d5647825a3e4a1d7c39b09720ebaaded5bd15255916317857296132c245cc564385ea190ab20c30f161d46268c4963f821258e626b9220897718a425d9186ab330c5457f558d8c5654ea8c4d6392311026608485a709ae1454ac68099229156360b39598a3132bbc08484d718ca310c63a8429275a13847d28b8b2a562d040ae918928c53e962148625025a563423a815d0e6206143928fa496130c3c584563d8e0e1c62b1dc6272a7546268c484ccac73042426b9458ac6f02ec27f457b89b61182084c57b0212556ab1ac4a3181d25deb168aa0899f16744bb84ceac670e742b8562f8bb6472aa1cc62d0c224d862989438a26f169c1b783e28af74d842bd9136a6c315ec59651798b1a29222bdd179095e4d842bd962eac630c3c18a89bca6c358bc8bc831526c158be8bc84af167629ec28f917913ca07a42c694168ee3147c3b85417a82e14fa95fc4a3257d589e25a92e2a6c3589c9b09130ac5b2ab42158a7b25ae2a12b15c58d2c53279418a89cc8ee316343b843db8b4e0f6c1f184e1076a132ab13c58d1399589618a8b0ea2f345e45639179062a2d02b11c39b075158862d383ecac3f0d7ca908fceac3b478c20e46ed876e1dea33ac6ed0ce9505e3ad9416ac3752f43c95131a26218f2362c26d0d894b5e30f92d6ac3318dc898d1311cd1585e2d39134ac2b1cbc3c8558d8c4a04b4ac656118c4a0abc2fd558dab1a1332ac0c22102b113ae05986f109d55196159958128c945e68bc8ab52bd30c5459655b1806256c2acad59515c92b065608c8caaeb07b49b053ab8b164eaaab6c58b055e0444ab65179a31645e2ab6c4ab275545e608491792ab72aec18a8b32a2f32a5caad961122f253e428f96152ada0c545558a8508620abc312873522ed55b658e8aff08620edc2f495e8a38b016c8e25179ac2213d454b81092c2a1fcc30991352ab6585c8bc81f91eda55669b083152ae94d86aac8a7aa2f34c4409e813f26c245e401882bb018a55b2b0bd56b062a2c740968adaac2b138cacd9613862a2aaa53ac4dd14e95846556960f862a2c8a9a5c4a52696446ab06c1451f1156f618795bc95272a4c576560b98e647a463156099796581e1878b32ac0b147c2cf56038b662ce2549c315152558061029456abff149431185b32bfb08142b0558dab1a11d2afdc4090dfa0f1aafcc9770b39472603791c887a70edc1e94a7194e25526aa48ae6aabf0edc1af91e529661ca40ae876d2abe0c2a538c31114e1394e17a8e52ab2310c4271959123d157de2f69233075957d693e839eabe357c479555f3a956150aaf8cfb102864052af7c493092a102c27d55ed830a061caf5c055023d57a658e8adb2b3645daaf3c5492ba3017c0fb5303876e4c0a95fc61d257d0f5628383d4a8f7186ca3d93a0aaa3163c148932ca8bf03e409e53e7a7ce142a2f4d58d223504260849551167504260849551164504260849551165904268ac81090bd25544a2f955b2316566c587842b15fe2c7456d83b72ba117a6aa885e8abbb10fc30855d5803e00c408f5551862a517c0848743226e462caa88aa0aba3564488d5551a7fa2ab455594c9150954fe21884e322ed53c61ab91e4a8b747a45f795cf18314edea1a92dd85a20c1295ec3b727414a9e1bc854ca27307841ab8550958316cc64241dd880e0f02084c10903ba2c8a41cc7990eca15820eec10903ba2d02163c52b2bc507768ac8109165a20e459d8ac10952077457f83b7167e10543ba8b1d254e2ce41cd862d058e14ac2bb873f286a1e5498592dc858f12a49538b390c5a0e6caea815d2ba254ac56d861f0aee080ca1a92dd06160c243c882ad058d1d060ae818483bb16940ee885510b22b6c3a0815d2baa1cfc3ca91389583517c5874839821217a2416c11110711d062d294f12aa20ae415d939c8d8718b4aee41dd83ba4c2a084c109276d19761cd83b0821304249134239838e19643618238821345640b6953f226e0c54254842b0e861d04aec857b076e20b454282af0c3e4af431d87930e4a1e24225844d0a4e14a4417873f06c2042432e8ac109961a74272815e95830c54215912d15811d0618a84a9085654ac985815d046e2b0454d83b7225a1cfc3a092bd0eda516aaf2c52b0a99578e1cd94e8abc316947e455df8b4a1542aeec39b0aed54fea2f953eabb71c4c39455d78c3e575aaecc3151535575e8ce91e4a2e345c431d55d5a5722bfc1db8b3aab9f10ac89641dd83ba08faa78d5d122ce152a98bc6150a564c5a998d3310c712bbea788aeeaa6354c4ae755d3895e30a2ae8c60d0a5e55faae7ca6b06222b7aaccc0bd2b31573604280232b69572e88690210a0e4452ae4d5ad06090f6e1ed83e2ab8f187c30d8b84a8bf0dd4a2f559d86222992a47c5250b66167a3a5c50b0e96133aa2fd48f09b6517aacdcb2309c62c72a47c4db2b4a5674acd91591682570459f948f2b8b163c4f255c393a20c444dc55c1895e129c589548f96822cb4a4787930e7a2cec5918aff2b7f4e0c58e55bd94ee0c4457655bb867256e607082a8ab6f163c2c38b34ab6b) (ReplayFast.packedGroup 6 0x38e2759ca571c59397671f8ebd02e23b3a64acec902e23ada52bceb302e23b0a525ca4b192a293c52f857d14ad295652789e303da272a526c1e703d22cc2525ce5d14aa29342c18a4a95074e2c56a81e715054e2e0f581e914c929562bf858914a939762c3858d0b1e324a651c0512b2d32566518c9b0b0a3252651c5810b16328a412c7c5104a092c72e4e7da716031a6dec2251cf935de9f7815502923e4a437cd7702aa21ba6bbcdbd029635da16cc21b042e0b640eb570580620462b81c58d12095c06b2c8118adff45447ee528789a64a1a704ce09098e381a7a3c1931e8d5bf611485590ca95bee1a183f907155be60d5813ea34b09cc8d293128d83071c12186c0aad755ac0468b5f025a2fbab7bc1431c655bd602881fd03ee5bce2d68548ade3252447e8205132d5bbe0ea8214addb03b48ee8138ad1703d4b45515b809e456ab75c04f023d5ba6202834d073d5b9e95b838b2dcb003c00a8200adc708bc6b24965adc22f040db8964adc306fc0da899eadbf0d1c0ee56dd88060fdc28545c38806170ab6dc06300ca0b2ab6cc5a904c95b5e076813cadab06a409f56d38e4a518a8e8c61b23a15b46271850c8ccf45ac3339412ad9b0fc420f56558c5212dc8c3560589a64b32aedc531073a15da3c0c5dd0f0214f29f9c3cb0bb94fa688e845ea653110424a524b8a3e1d6c3b696050a7d1dee24e877b2bb645aa8ecc06b2b6a03d401b51838aba155c86b51778eae1c942a18e73857e113a5cec3070c060c2404391350b5e460a475c17d02d52316043808304c61f6245bc3f308de496a457c3f906860e22451c0f51ce521e60cf924a90e70cfc224836290df05247b5485581aa01ca3f9c7f310a920de1ba85ad27491fce2b087f3115e21bc31a80c100da009417f883705f521be06180c109fa01ac437812d173a3e52437d655018201b4012883710dd1fce3f988ea8ac32314451856110e618a443c84a527e521ce4628561095e23aa2b0c56110e623ac31488ae90e721cc2b088ea90e7228c43c862b118a21bc03581bf025a3d5431f8f5e8ac3228c01280190c6a22dc27093e90ac221cc3189329096a0be443ac11f2205158645193e9116e23142718874840f081c2b048b79146231430c91d910f1228e46288a32d9a5b4445788b7086244ac95f879102ba1cbc8bb952b10dd1eae18a83170f555b464518b9cad9f044475556cd91d6228c3f9cb9d0fe55b2e16182faad930dd4a0348a391465b1e06180c1096a13ec99448a38c5223ac42a88a30c32540c45b48ad896a22b29ffc14527fd5b16306860505d94d6e9ad8636ac0b58140f0823704c95b0e317969d0c1a0bc2b60c5a52d7f0dd49d256bd8ada085a989c27326254a5e0509296ad371354a2c513789b244da1bfc5af06fd4b862d592e0a6f7033c9bd5293819a4a4a94ec5ad2d3504ae031812a824f018c09343e783264a721f2c3e70c9e0f92b5dc05123295ae65d58108ad6f0a7406356b58eae150ab59d1cd07155ac61e59016ad5f17442f256ad9e1e37dc0a28f92ad574c2c190824f0671525604b9494ad5303142e656a7826a0bb2b52d66d2ce55736303860901fd49a60428087017a49a4ae656a381be029ab50c52d06da1522b4fc56b0c215a763178576acf3136cb3c8036ad3714bc0f9854aad33062c0c380ef264559462979692abbb00dc0b495b4a89318c4aee53eda89259425eec4af17b944068808da527da35a2b4bc37b07d952d631694b4ad2b0214043830aad2716942a55691a78a17aab40c0892d015a3e0d68306ad1b02d4152559d861e5672b45c1a302755a2602f8548ad0f4f14152568581760a92929c04724a5579e30681d12bcd4ace01892b2ad070c8417d5681868e00dab3ed67d1d9e35bc0a48eaaacff0a7c135567d9b5636240a78f5e9b57050c0a28daaacf70bb417481a902755476a8e8afeac6f02e4b1b5679822a05a40c2565f8c5e59b430853e3acbe36d49f19026acef0bb4b3ac0f90c2159ce31894b4acdb0ad4b394481890211e43084aab956a2ab42718aaaacbf59b4b2f5673856e00da835c5d10bd537b66f6906b0462374a6f6c227045237b211dc27d047559c62f8844aacdf2fe41db8c6aacdb08ac10f8dc8acd7192431582f4973b231445b84e3115d2e465c88b9cacd337e4859822520fd599e3188441056e1842b32c4db223a00dc08a8460acc7278c1878a0cacc30c3c57f538181424e02b2fd06727c63792b2ec05d023d4bb609b92ecacb7135c926565981e203cc308564fac9e419c1148de4a52f137494b565785fe0ba2b2ac30f10f1594e0778186aca3186c62e564f844e08c46e44bab89ae19425cecbab17392e462568b90ac970424b16c4d70132583e24d8518a55f102c1d85143895a583a5c8c4a717210ef61de9142975712845d543bda55e0ef48a7562b8b1a2722b07c4a7182549c624a9271091d56ee1d895b1a9164502aafc61d18c554a630f8b88813353e404c84bf0211462611b9188a9f30424a0cc4d70a3146261da85a29f8b0bfc1734fa585fe0bb2622c51f0b39026604c94f892ef10ac226810109ae06140ae8fc52759026608480990566147c8c4964b1f4a25da1edc42b0852311204cc51f152e4624add809912ee0424b12960f0856557c26b962b062a5064a948aff0f260d5c39e83da813356c4084936f09ae)) (q (ReplayFast.packedGroup 6 0x41d484085550ff9201e01180bd017e02d49fe8e7d0036021c01680852b660c2c304864306664df40fb88190fb308a4118822f20491f4605f80bd004602d404380850fa2201c9b7810910060c2c75a8e7d11021f62428cfdd03051f463e8831710a10c36401830c8fd305cc733430d919a0c344078087010a1fa4ad9830b066622d4304864311b11fa640387e92c8521de6af8d60900f214418788768fb34e5c473430d901e0c323b9ce5f19290c36466830d017e020c04285d1116a1dcc3ec88070f4a089c3e38d4f1b2605c46d148cd805a0854043808511020c2a45ac0bf0ba200b410c8dcb0ab21f62440c609289d217e00d802b023202f409c8083010a217c44087b7106a04b474d4825810602140c180891dc23c7429d88251c75204e041933310252196715853b1c6d204e044808307ca021c7718efb1c7a422c78f430d861a203e05a801b22810c3618688dd11aa160440c4803810e021493347d9817e174401682190112373404387d91bae155446b47e98c125a523eccdc50b36375a186c087010a0c34304830a861b021c04287e9061a00b42bb97192d291ad605f80bd09fd0c362a987d90112020c03c8087010a23bc186935d101e200c7a586b51a8e35ec6c58d8504ee0ffc1a18d8700ce03448e7478d8e06420a35ac30d26ba203c2a980830056021c042878d1ab236746f1827710261bec35a869926364c846df816d02e648146b8481381125bec708478d8aa6022404383ff08e21e346ee8277071a02140448d99010e37740418d550df61ad434c931b264236e40b687871ad51e362a98083010a1e3437d869910ca204c6a480eb02c521963c686ff0de211c41ff819d010e02149078d909027154c3c691cd07fe06740338079010a09dc3fe868501a2366a407c553011202146fe8d95100636043fe8dfe900758ec05f80bd10c91ff607587f4861b0214043830c8feb1e343f1d22902c51f663f187d911c2021c6ed80891c0e166c70580bf116a38242e647d9810602d400d8087005a1fd49fe81fd1b6e1f6493282628fb3020c6a980871bb6092cb4687d9045a379a3fac627010e00b404282150aee1fa6306830a8fc75d14409880f1006160405e802b231638243fa87e902821f8c0968d828fd31ff49fe87e9037e369a401c01b005a5d0c401480f919a16042be880e919b23342c288029027233c2c088129c1300bc00d8ec50762365eb8a83ac916b02fc05e84fb010a365c0448e091169372e70585571b955d16403801b005a5d0e10b8dcb044607f46db4773810e376c0448e071c16166c470877311ad1af635e82c0ae8316ac2a4573f8b524932b9ec92912c24dac47b5573aae64ebab9dc25106160694063573986de0fb2a44c5ad07025222b9bc2692e6b038405257338c2a4fe2a00c61528015cc61af93aeae5f48cc19d572d961a0d7c57e572b8c065a52b94c0d701aa3472942d28516095c9e18b8970ae4b30bc0f58a2cae47269c0f58908a9e70c4c4974aaf93b62c940f48a6e93832704a798aaea37b46f4519540184b607e244ac89502a233d2942c1e914d5474630a8617183e288c0f58b02a35f0afc8e84c37a35e14f2616c1c5185709bc10546ef8df21bba59bc3dd07052c6e06888af079a500244ec64b0bca22742fe86012292031c206848e92ff03143259148927712bc610489f92fe044449d489d8bfa1804035806f092922663268518912b225444c86130c2e5c8c60b48998c2612b40888b1a912b126c44a84ad1132126c44a86130222278a44cc49b112a1854309889d0b02163444f889902224c1a44cc5fd0bfe0e6c2b88601091e103c24a81ab0c965c9c44c489f8c26044459b489d8936225430a8613113a0444598489d893612b444a489980d604043268617018e4a143dd48958c2a17fc2fe86130c2e192c300972d113a226461788950b0e163c61597252e5230b244ec5ff0bfa184c30b864b0c0216042c6858b186e227444f972b187d5cb630a85ff0bfa184c30b864b0c021fbc51287f1145a16242bf8a2b144e5cae1cd9729892a15c424781ab081e031cb93c5ed01c60ec2b92c6150c2e0e6c61557238c2a185c607858d143d21ce0248872a34b03748d252df8c5e0bc2267c4cf076e16842fa92de899f0edc26755fd8c4657f2998c5250b66160c99853f38b664fcc9d057218502492a941c61725055c7e1a983c6ae3b596401b571b8c2e0ba417681a92cee4d9409d52f3a5e651f2b8cc2dd04295c5e2d6826aad4b16b42a5568f89b20dec22f506dad4a00da817c1a72d1d15e681785791b8140be8178225044240f2817d02f045641b2b8ac4bf07053efe0cb819b1f7d5c4e0cb818f03363d82837c27904ea09b483741c18a0e0702b88c47927815c3e0e68fdca2e718742719172ad47135c0b553e989b64fa2384c34107761c241b2404d809a5a8ab86c253054d575e25495d6ae174dd426984b32e13017422f570788624da2acbc61f26e1501620785cca7df16ac2a8538b89b6119272dc17902de396a62dcc5b094230da885c27b041d43ee0e682e3042943e60208341079e5014844508b84960f3c54d5089819601ca841c19301b61a2a767cecf209242cc10f907e9d9f3b3c116822320cd3b3e81b8227204d3b2626c84669d6f3adc84490f90aba442a75bceb7210615548454eb78ab2155c87d4c95992a) (q (ReplayFast.packedGroup 6 0x376e0a08e249b9b073471580771b9707640ea8e2f03c2038c718826304860e8c721854d10ca08b44e14dc781ae01ca2c8c5910715371606e85db08450a5e121821f052d36f616b8e328b2355742c84db9880e5c7a6dbc2d11c6536d603f94109b67089c7214db18aba10048e686b1071600549e645bf860638bc35686b70dd216fc2cd915d1c75369e1fb8e3c9657175c2ab8227165601fc03e8e2f0606389a595c26f00ca08048e581c30396090411f8e2e8007155c0018b2a851338f42a9826f0006008c0388281198e1a041f983f707ea38e47228e4100de38a407291471c6a052471281ab0511000e001800d24f5369604083f10d010a261ca839b0046089c2b1855300de0a24161910b237619ac039803902761c1607c965e8513050414480f70ad1125e721829984e6176406e83f300ce1c146d39313044e08b47198e2d1c5646fc7148e3503260a6498a833d001e0d0c24b92131c76141c1e48da485331c146d39313045a38ac7198e29044e38b48df8e350326176406e8273053209041f98067239a1a1403f94351c5d369e6d38227045a38cc7168e2b237e38a41968e349b4f1c1413985d901ba5082382c55504e617641f986c90e0a17026d2c1dd1c81368e1f98e3c9b3b38a40c787d71c4d36667218223246638aa20dc27f07ee140c2e087050e2e106c1e483c112d136562ea8e3c9b27169c9d44d918a12140c7f54d8b895a12bc60f4d879eba140c7b04d85a00a36940a68f5499ff05340a981551d3933266818cff07a233226c1c9cd0b0e2afa535c137122718c4249490b94d6244c088890a94d7042c0868a6a9b034ccc78f496992d23ca41e78e3c92d30f441e58e3a91cf035c9218d528e130f2c3844849806a0764b498382908b184c14f82ff19e6212414f8887108a185cb75829f1b06239c675814319b9239e4738849108a0a8414f85a9110e1ddc4b448e7908a0a7c6c086172dd6239a666c40d1999359e30a9236999b5af42b68035073d239e326861305fe48cc64a8d290a32239c67d49698c9a47f46c191b3074e32546b38d2b0a2a3334693818b07da05e41e8850712d1360e30982fe9b03212414f88869acb0fcca1f48498c260a7c17f8849108a185c14f8cf32bd6053c64a4d4d857e3372424cd6501ae353401f8613053e090417f8d6b1092023c33c866f00e608bc69648498c2605b44244d7b80be0e0a6b3c6131acd35ae30982ff1999359614f8d649acf0bfc6914d658c260bfc6934b3780b2185430b8b369abf0f2c6a9859b1ab71c6438383ba9ab30f7c2084b37868e2cda6a7c61329b5353614f8d4f1a99354e1e596cc9a9f211414f861329b6185c0a793231929353630982ff19e52cae13e82290d012116309829f05fe2cac42280ed19d635260a48cf2908b2cac14f86131089351e30993d0992b184c17f8cdc91cf239c44a4b2b803a0a8414f8b2a91cf184c30b8c9511ce12742518b0c91cf325430988e723a1325630a8613192a474424f8c7b03d6291a64ac6150c26185c24e84a32e4928d624f8a349657450444348e7893e2caa45fd1e3083d221e30982ff197d212630b811d108b0bfc679814f19b921062718b72906b204c824907f044237e2409c8130452088c6da4813a04e08bc6e447f18616069418247e192f2044449a47d98fb21f846a782271a991f8611482311cf11f667438dbd1ab51f3eb2796688f970444086893c8f8f088c1148dc28f8b1ef43e1cfdf0452367a3dec22f044636820dac1b5037e06dc47b41b5940606d447e47b79ace1edc6b982251de91ede40982271ac915e62bc87bd0fb21edc2bc87bd0fb236ca3e0c9d12a7a28123dec579045a08bc1118dc68f6f089c6d8430d861a221a3dac4392add1ec62d4937e8f53105428746cb8852127c22640238f4a008c3d4802b0036046442087b1106a21241db86ca80471ea4011830d1089008e3d480230b1a1f823d6ce631cb91ea618b87a88d97022404180850d961edc7e581791cc11ea63d48083010a1ed40c187ac8f6b00ac00d88dc8f5b0c3c18a87b51d6a1eb23dbc089010602143658eb88f53008c041802b003602143e7858f0f6e047c0c187a88f6f008c3e785830fe21f143d2802b003604643e083170f961f1ca7188d706ea1edc3e193a5076e105432787752b4a1ef23e0c3170f8122ae1ba92fd1cfd1f1601187cf0b120c5c3d287c48fe3008c3e7858f115612b43f848ab80461f3c2c4802b00361e9408c88e7095e129c45f93751155239e24d88e725d2193c1ba80bf005e4e941cf83a891cf126c97248dd8f4a04623e7c3170f4a1f3a46cc3752b49235e26984bf25c92356041808724c5233e25f944a8047008c47744cb876e57e4265430d8112020c1b883e480470c3405f802f0046462c1cf485fa6fa07da409c22904623baa3d4c3170f51008e18680bf00460224041802f0056006c043802d010a0e6c46793fd271a1e2c920830b2b6a0e8408f860d06660f940c1885f26fa1eec0fb854d1025233e31388032c85209612582471db1204e4098824919b16bc89a47fd8c1218342b845978076165c84487490ce51f4601d87a0861b0c343e888030ff922d6315864090334dcc75848079cca3f040b98ec08ffb1ff440382f48ffb008c05e80bf016a39f4044802b010a4e343218629028213fc2e88819045241f47b890771fa6) (ReplayFast.packedGroup 6 0x4c560018227045238c472f8d44a627058c71d52fda77238ea972c5c71c7948f607a831d22af03dc1834dbd9b7a48f22b7c5670ade18426f3c031042d1fd66f38031042a379c3fa8e4504fe4b92097d157025d1fd66f380e700621fd4206840f081238e47208e3b25fa086416193131c4a11c443c9157a2ae22ba989c0311bce4bf410c80f505c64f4a97ec7f5081a38e42048e3b0686103c7208de70162039c019801d004a00ac663855307161bec34c95ad02c6484c07e8e26a4c74a9471247f5805600946f38033003a00c466395ad0fea487610b92138aca5a7a3fac0331bce039c00180f901fa110471283c71c4e38ec2e885530ada38e43fa80109bcf00940158031000638b413e826f04ea39147188e2f1bce08fc91285cc9bcf38b413e8e45081238ec2068e390686103c72082751c5e09ec71a80b101ce0c0c71381630d3647346f347e3800650cc16991ab1c4e04fc073846908fe38e49098e3b0fc622ba909d1ab00660b4c9098e31066650b2909c27327723912731c0030275356e1fb8e3b12d2398c2cd83411ab5399e0ca8e668b83155c13e822904161adc37485c0a403089442a51d19c7247442aa8e42a3a338e419f83f30716473438d87970baa390a76cc089080e000c72f83ac9d6b37147214e638b8e38ec4b483f108391a3e20686818006397c0118e428367000c03bc3330651003600182731cbe38c2001ce3d001a0fd472080031d6a3512001c0031c721a3c71e800d07ea39040d592131c490036714800d1a8a06cc71a81a900ee38920d9c00d1a8a38a40018e3900ee38941d28e3f035606cc72040778006398c71c400d9c52003403e8e2703463f02006ce3d0b8e003403b8e2d031a390c114868104f63b6471a45c781b638a2006c55300ee38b40628e430aae003220dc1cf049e08fa006c5d11c89000e71e80771c5a01940c680c507e6003471281a9034606ac71a8e271c8238a413d807d01b6106c6a28e670ba6000c72285c70caa197e1148e428007106c0018d44883738f41f9800d1c4a068c713807d031a01dc71680651c52036c0d48e3504f61a148e681ab1c82031473385d3034a38fc235838d268e154c8e841b38366106c722400d9c7a0fcc03b8e2d00ca06349098e3f1c52036c00684711c8206b40d38e351c4e09ec03e8685239a05246a281a5874e390c9008e36801b38f471480db07e601dc7168065031a003471a81a51c4e01f4931865f24c638f4714800d1c6a06b4720850707e6036c03b8e2d018a09f4722838d239a1c6c90e526380ee378c716400d9c7a38a41f980db00ee38b413d8de30019484e0a58e28a3a3173c7224ed98352219275ac1ab10cb3ad4712420181b238a203bc20110ca35146de807690cb0804663800324c6391471982d7043647442b597108b230fd471e42019db2219472282010172390c9098e390aaa1642909ce4300ee21947228e2500c6373410b8e090c5e159c71885d71c6639141398e2901b208040c680c5198e0b441668e350c221e3c36492b524254b966db8e3490cb389410080b925ca085cb5e85531c723ae42c8ce432282382402880531c6238dc432833f1c7a176c1f98590a5cb02e400f91411db338a476c8e24a4cf0ffc9214077842a02e403b4201a4ce389405c82011a8a450400f927b9b7a0852100d2671c4a38cc8e58200a4cf3ae405c81251c863824718822d242a38aa100ce2b045e390a0d9ce3f0172498c6a28e292282052c00f8e251c6606cc71682d7042906ce71f92631a8a38a40a58e250346389c03e8183017245040288e2b00a6063413d81c51c8621941119267040206cc47f95e51201499e71f8e29029638940d18e2704f6019403e818d018a154c71e80db1cce49962e985ce883702e40d58e411c5206a471a8e4302aa35140629141003e00840298e371c7a175420d85530aae085c71652639c7e07660aa8e288007390c71481551c6638fc6d385b1000638b475a8e2505ae085410d91d103b211fca744003845209f40c68e2901a6000a921c471071948a60078e2f071e154c9aa5213ae3e38ea907c2c3042948360378023018d170613e83ef0b813b160ea8e2f08d200d4016802704f2391476291471c8211c471c856d240b10341cf4ec584da3b14718420d845215641064e61880e3902704c0e32282389472180210072014402988651c6e390c71e80e31cc20e9471c83f3067e382437d86e306ca0f241e289689cc3398471451d1842a00c409e51cf9b8e08bc7158e3323970b5c8d151b180da0b84308834b01f24474221510b86860e2a347c3a51c7d004627f8e40801b067403182c500161a148e186b100220842005c00b001a1a3a845c5d9294d08ee1fe823aa10706440c990259c4a0b8c71a4fcb8bb638f27e0c1491c493d2e17181411e3f03dcb3a4eeba36201ca76cc1491a893b160718eb99a8a3ad60a48e289d3b052409c8e249bb711a42388dda9d3706547144e7d9c86176c14080c901ca39947128e3305a650ccb77813f1c4e38b403e818f00ca09bc7338e7989163902733c3f5241939967148e63874a39860a58e3e9cbf01a407180c691474a6c4514e5d80fe09dc3424e1186964c72705ce3305ae3892704c38b0aa615647168077042d381e06e871b1aa6176c7214dffa3fa38fa6fec1ab0275379e1c58de38ab2390a6eec03f1b8d))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c71b868923a24734720871b1db21a02006c80911b616fc71c8e430baa171c2008067004638a46b2871b0e4247341c5838d068611a4235846f1c7639047128691080e003434548098b7e38e472182991c62038c2ea85c7080216c40118e29000615d490f88091c6e0e9c71f8d650e3647341c5838d068611ac7308e3a901316fc71c85b10aea390c0118003053238c4071921f0baa171c714868923a24734720871b080e1a066a98e3a8b7f16fc1cc85bf1c8638f42ea8e2908163904283868119020e9428b46818b6216fc71e8e290816390428386812a46193c2d4818b15620c644cb4681aafa14522dfce43004601a400585bf0d0238c4113822d1c5a38ac02881cd006e0d141a896f48d0316fc72180230006038c90f8d991c5916fe7218023000616fc71686811c62038c90f46818b7e38b46e68e291b6e38d40c9832d1c7a0fdc72185d7050216c471e85eb101a20248d245bf9c86008c0068e290d0202bc0c9818f1c6a389c6ca85be8d03390c011800d1c521a0471882010bae21e43c78e351b4e2caa43cc0651c86008c034800b0d9a1b2435892b504164f3c71d81c31c560d340288036827338a4005878f027238d23fac26f07e615646e2871b239a1ac492c46e58812397a362c00b1cc51a467148003032a063c7208e27080e228c27b468d9c52002c28385091bfe3902344c3f323fd125e71483f3081e39042838eb4863f38e4716826f0b8e0fbc24b8e45081e390474d8de32dcd0756722840f1c82070c03385c707de07340ea8e2b1c5e090c74d86c4851338c42ed8201081a10147228e3b042e07340ea8e2b1c5e08b48e34211833e068481241b3843606967148e3305ae3f0209cd1ab1c6503ee137800b000619bc35892cf26560b0c09c4077844a08041448e42802306549a2400b8066483471c800b07de4c72005d2e50022389491e80771c5a002c71982c301f638d49068e390006378c0d28db32641069603b8e2d0d12389c3fa8db52625002e9068e3900ee002c71640fba41a38e40088e2500ee38b4162800b8016391418f8de3002238943fa80630d0a1ac48e680771c5a48341088e38801701dc716920d1c72004471280630fea15746f3800b1c8200cc040914f1c7501de71e80111c4a03ec72280771d7103ee3448e2701fa03ec0188cc7243901de9068e390022390c70482991c61002e018800b1c5a483c03b80111c4a067c9068e3908e21a2471387f501ce4b948e1807f262501de71a920d1c72039c0088e2500ee21e434887030d1a002c716819f08e2018c3fa92e5238639749144077801636f4716400b8022389400582c500ee38d2005d20d1c7206cc722855d002238940cf84710fea039c972800b238501de0d28e3100060b0c03b8e3283670c7c0d98e28863f00cc04092fc8367069471892e5002238940cf920d1c7211c43fa80e723865bdc16182c5036638d20d2c0111c4a067c9068e3900c61fd41008d9d1a8a38a418f868b02961c0c0d28e3e863f01fc71786891c4e483471c80111c4a039c1818e35058a21e4372831e9b3b08040088e25033e483471c84710fea08941c7cde3256e5b941c74689a41a38e40088e2500c61fd403e81971b4638c46ce82010aa61a249058e408d1300ac6d18e31004a000c1008689018e00440ae8033003a56b49ae4da380223894015800325ca458c344c6891c8a0044712819700fa483471c80630fea0fbc204840f0d1638ec720870324ad36763448e45002238940cb807d241a38e403187f51c6208046d1868b0e063674204840f1c76390492bc34308e20e226cec0030d12391401580251b39368e3448e45004a00ac00183ef1b3b4f140634689a5ca483471c86891b3a38c2344c0111c4a368c71686891c660b1471a925703651a269068e390802004471281970fea01f4031868b0e061a248d68da31c5a15741085257a41a38e42008da31c5a15740088e25032e01f403187f505864b946f3c6890d1646b43818211a4ae08426d1cda31bcd4d7607f84412c6d36de6db82149b47483471c8da3002248340ae935d25ca38940cb807d1c72018c3fa80e7000602cc8aa8dbd10f21da4720846926e7103c27f535dab9a1ff42b8860b01fd4d1e07d80fd0add4c8603b8e30a63739947125313860638ba967c2252402001c104523d832238a2906c0111c4a399475c51639cbe3ae26dec031241d367624b8e3c82c748347214011802238ec6ce92ce80234c6c72283fd005600940018d9d018e03246de8e2d00ca03d4713807d01ee1fd4073923d1c7200448b181631c81004698d8e4507fa00ac01280031b3a031c0648dbd1c5a03d471387f501ce4c4c008523da63639146de8e2d0aba48f298dcd9d01f203dc0198cc70ba2154c2b48e39263648f691e802b004a000c6ce80c7019236f471680f51c4e1fd41fc96e7031e38a2989c06500fa058a91ec02b1b3a36f471693151c85367607a80f725ca36741854163833602cc34e81629b3b48f471a93131c660b4c6ce531387de36f4716806501ea389c03e87f5198e02cc342869d239a4c4c7229321080a38e42ae9347067e38dc0198031047e0f142d79422a68f0fbc1c5532181ea389c03e87f507de36f4716806501661a749898e450d0a47340738e3b02c639042058e390aba442a989c0e7081e10249898e40a63b0fe498dc3c71c75) (ReplayFast.packedGroup 6 0x6960d290a1049640f20d2c24d048e40d20b1c0db24e904e60e68783055207e4ae8957081f745741f240af88e23cc2006c24f054d000e00181a48017073470840058a0e13b2001c6c5001a351466380031c5a06cc31680051c7e11e40eb927a800b00340ec8d44800700346a2865f1c5238f43628469001a35140aa8e3f08fe11f471c8e4107e60654001827b1c661f8c71a4003800603241c7400383aa38e4002800308163a6c720400383aa38e40018162800b03ec71780870016075471c806f02720014716826f001a35141008061000602bc34280811c76101406340fb801604e40028e2d04de00346a2820100c201fc34280af801a351409c80051c5a089471e866f00ee38dc0ea8e39074203ea03bc0411b8d002e0068d4500164cac10881d51c7211ec71e800d1a8a02bc0ea8e390272001471683f11c7601dcb74400b83aa38e400580030276122c108c5911c81075671e8139000a38b4137800d1a8a089410083f31bc61952002ce3d00da04e4140800d1a8a000c72180230462031c19782891c720a6472281d5081e102410c8e411c760b0c1088e0b08e204bc4578005063d0cbe721832f073238e2197c553001a351409c85db0532391420784091c8238ec90b91cd0e361e5c71441399c6204e472143018082239a14bd6ef234609a2106c221038a00fc6e381f10d5619c209cc00d1a8a04e42a983010272008c00185570ab239148e48e388273083409c427d807e3baa106c06b034b38940068eb8827300346a28139045208bc7168e2b034a468a09cc1391c8a008c001827d041a38b213ec27d0272008c001921f073238e43fe8e3d001a3514011800b198e171c14b8e2b234607343178e111c6e1a24020831f8e0619cc6e3427d801a351413e8301836638b214dc1d7042d0a5e0068d45007e0fbc00580030f3a01cc71d866b080e1be4720838d2486382c6ed427d827239140118003041b031c13e800d1a8a0fbc97286551c72102c2028e3d1c8238ec2ea8da50b82066c0d081cb1c4e4c4c71a4139804600346a280031c7a031c2e383ef081a10242078e391c76390490b80810e0247348d68139041a1e7401f8e2b0f0638b49a086ad1c6a38bc1818301288508360068d45045208bc71687831c5504e60118e3d001a35142048e3b081a38e490b87030ce61c048d6840f1c820fbc2e381391c5a15ac10691cf10c908360068d450016331c0028041007e38dc71591a3039a384416182e124c504e60068d450016000c10682c31d3a38a2006c2970aa60a6c00686811c61003671e829b052e154c09c8e39001a3914721802300d2000c1f980c70812125c71d871b06865aca14dc2970aa604e471c800d1c8a390c01180690016331c0718e311c7a0fcc18f8e2d0ad60a6c1168e2b1c6601448d181cd059a00dc9098e11067a0d4c71b838b1c764734703429b852e0034722831f1c5a15ac2b28e4301c638c471e85db027238e41f985531c52000c663829b1c4a1a346e2871b0e3e4734367838d0f1e11a47a58e3485370c7c7168e4301c638c471e85db027238e41f980c9052e154c0338e2900d2002c0c8829b1b8a1c6c38f8717239a1b3c1c58689071a1e3c00783431c6e38d43a98e3b00a63b14b40429b852e00347228e3d01c638c40648553027238e47218e290a02141c720829b04e2513471a429b83220fcc033829b0df21d4c007838a8537176c364832f05350c7e09c8e391c8638f41f980e31c62032405d82970aa6008c714931504de13e43fa4297827238e472180231c520a5c7168559063e02ec06480e3262a38c471e87f504de0fcc27cc68d1cd65b9a18fc1391c72390c14b8e2d0ab2003472280231c5201a4001868b063e38c43728e3d018e38ec1f9840f068639041c584f90f2d0c7e71681391c86008c0348003044e031c18f8e3c8d1704e471c8e43052e38b42ac86811f9638c2340c1391c7200347228e43004638a403480030dca38f40638e3b0b8e0fcc20783431c820e2c28391cd0e361074999834d80a6450214bce2904364d5410b8783210638bc00f8e2b228201fc09c8e3900ce390c06480e31c6238f41368243045a0fccb1741398d161a0409c8e2b052e1a4471642979c860034722868f1c621a2c71e85db027238ac1168e29069a1c7c367878f1c6a0804001826f052e39f471741398d02390c0068e450d1e38c471e85db0f0638b4113834d0e3e1b3c09c434d8d02390c0068e450d1e38c471e85db040238a41a692051cca1e5c73c8e248d03390c0068e450d1e38c471e85db0402008c034800b0aa615b4716826f044e202436686d10d621c8410581c3038a38ac0288037069b0d141a686811c6d20264048e2f001a39143478e311c8615b471682270d1638f42ed8e2900061e3c73e8e34901b01448fa4809801a39143478e311c8615b471682270aa638f42ed86ad0d621b3409cc13926351a2e0068e45081a390c01180690006031a006ce43004601a4005800d0aa6155c2aa8e2d1c724d547178e3d0b8e0fdc2ea868b1c5601440e68037067a0d141a68e371abe38ea345ce43001a155471c85571c5a154c34586919b96085a345ce43001a154c2aa8e391c7a155c71693551c5e008c714800307460e9471b8e3f0a12356c202921e801b003471e45bf84e61a12006c00d1c7e16fc71c8e43053238c42ea85c71c52)) (q (ReplayFast.packedGroup 6 0x448603e912080230fc406d8011240d16761e5859ca25753ac961948e8a0744ac80d85032b9544d6034804f2e3944ae28295caa21f07a40f58a7aa143014c1c15099862e2452845c3f7211520964128002a113443c2eb90bca107310c2558c8ea0c306a419b91b4a05b4c5c10b43e989aa17b41f480e120593bae2d68eeb253a4e7281ec35f2a421e3a81ac46b08da3e6a818c6090c1a15ca816c3e925b20f8a812c4092785407621e8118a0175a3c30592e09fff10542f04fcb8952463a7e0c4b502393e8e29295fc9abb052c6ae4f998106098a775ceeb0a911f2e3e5898102162c3a7b1c60d0c163d2e09a80fe9dd74b440fa85509db34a74a8d4ed180de0ec2275c8f70b1e25821fdc07d098e0fec27543fd87fa470a586c43925fd227e44f810d02162c32764c0ff26c13b1676993ff1ec53ae675c8ffb0bae407275cc5db0baa3ffa75ac60d1a893a7630682b72a352f762568bdc9d37322c2558c3e83772c9449981bb15cd3a1e17f8d449d032f1c1878b2e9cfb187c5b74e798c4a2e2a73bc30f167539ae30e8c4688b3136c22c47fd856e1ff23fac2270fe91ed630b87b49ccb12fca0c4e63844a4d0a730c3f324b5391612895b88e0718b438146e581121b92721c03b2111390631695da9c7f12d49744e31805e38c271ec63527d938ee2d4967e9c7310e4b854e378aee10342e64e3580d25aea719c2b72ced0f9e06c83e68477019411d4dab828e36aa718c01b24d138be26a92209c5b0ad4ac54e2b83f207f40e793769c53016c8ca421184b608423cfc3fb0796141c73a963d0f3d0db626a851883ff016c01b8119264607fc1b693e89b8f00fc1178dc69c4f16942e283992a6d389608b811526c138461af84a925e5382ea57863c9c1316a49414e07919a04221bec5ab06f65a84a03860b0a5e4e2c1be94e69c03085c3c1852f0a9537fe15192f69bcf476ca094ab38b520a7c559967e9bc7189c9ed91a31f91376e1d992490761375e23484f49ba714aca0285708a1b06fc255850c9b9b084c0ef4dcba9be0c1a6dfd32f0c7136f608087409b6f134ca344db5873618b421c848e9b6716bc3284da7894e591a6d2c35f2a1a52ac29e4da3821a519c3654d9d994e32bc2d98cac9b33402c7cc81491bf5365631684949b270dc4a034d85895a30626bbc52b2add359624a80ed24e1357e09682ca9ab71614aff4d4585360bb2663cff11ee205246e44c4f852242ca60bc51d0f1d30361f9841e97d3128cb0c4b2b8946504a569c4db03152ace0fc81fd0b5247ea558c47d2d152a8e214861d26b52a3625f811e95030a3c1d645e38bc619424cbc60d056e0ad49ce940692ab042c08889548d8f1a4429a917d0d8d24ee1b893ee91d70c641898a8c91cf380c1e68e009147393c7d147e18fc204340858b06901b0f1c1f24795849e20323bac3bf07551d3e1fd9324899703bc0b5447380aa029222cc4cb08b211cc25a8c6488e7116423984b7062e2c7222cc47308b21364269846909ea1d3c5fa8bf909c62fe40db8aff02163b423a7c4d30e9e132c2398775076e130464784e3036e4d2a3bac4c118e91d3e26584c11959132e23984d30996322463881b711461d3c3ca912b0ee9228e24d96d10eeb12d462f44cb88e6132c45183b70ee9132e2698473099611cc47383172b05239e0db934f0ee9228e26c831715fd1dd618b8b2289970c5c5964473936211cc4d3851f09a613644b78993076e267c327849b096a263421884e30eea132c20a85b10bca26d2239c4d3098226dc26c896f13260edc4cf864f096a5afc4c689ad0862138c292847309951cce4b2900488e7128c30e84312236138c39f87950e6618dc2aa847290f316a46c94865a5a21532404c4150bb90d561aa83c48f8f1d5c36a93b10a7d1f0e3e1909d20c6088471147c38f8e375c11790308f7b20243de87c310ca141c9f24865a05a08a46df47bd8f7a08bc1118dd30a0e373a404c8091fda418428390589013202443282211ff2141c84c48659b5e141c7104809a7be42423fed52b26160c8407a935505e11f8e2d4949c8f1f0d7c29e47818a564a9a385c1eb147d1c0e29896328da31b446354701859a084c38146d18e021b42381d6731c211c06591861f16e60c54556830f176e0c8496546d19646186c637861f16e618746238c73147e1b442568c1d26ea0404380949718d91c0629595768da328fc2c7861b18de187c5b9861d188e17bc31e87930eae1c949b58c6d0a5655dc60e8111089b17c422646c987364f6a362c5af04d51aaea1a92de8d4316a42f646918066008408c468f8d1e043408889388d1f25f40858b0a8d032b0c55984151531198e3318681095a12bc606468d811201b4a96468b895a24ea121c4e3269506960d28e871cee090c74046818cc6313c33184ab182d197e2718c628cab5ab432a8ea502a635fa32ac14d028e35a22e3c6070c1e0baa2e0c57d0a3a1e022dfc06d001516466bb8d8489f30dbc76444ed8b5a153a24bc6050c0e45b2203c311154510162c68a3287df127ca8643b98bfa19421c7ca81062a2b4a1c5d2330bd90d4e8bc8c7c865f06b427e431f8b5e4e0214cc60d0c0a0ba2144c11d220108460708057014e44d48e0420181de23aa0ecc0d90b7d07567a281711c9505861fa80d1079a131c0b086a10d3a1c2c33d83b9001202420d9c4c717d1) (q (ReplayFast.packedGroup 6 0x1ac034883b10ee3a7c6b181491d8120ee0b687af021612fc26992e30e02213c983884310760d5c30e9337167521de00c802502da046405b806d00d221dc7ca80a50b5e1944659822119b13e5600c93eb004a05b408c887700da01a47ca930b04a615e27cad3eb00da01ac328826b0c0617f48f9487782da030405b806d00d2009400c96a309aa029443b800294af0064012816d0232030405b806d00d218542d688d70ca21ebcb5184d5014a295c00148779d66088443b4f8f80324fac01287ab0182009c95081fd0b5a19447c2d6a32a553d867ab881b1eb70c5c419481b80da4fac035832105cd1eae0b687ab0632206a52bc87714ae08844034f57ad963d5c25f8025003221d27acc12d1f2d3d5e03580690b213d4e05b8019253650bc93580a69e9b04340db82051d853d26250916a9e8f01a403783ad27ee00a400c903325ee5c526d7d60d1e051f163e28fed1b5e08847fc4f45a37619ac9004ec98b063b227a1c0a703053d062d692829da304b47af4ec98c363b22765c5b316753b262d98dbe9d5b138ca3646c581421b12375c5ad2cb50cc637583308ccf127c3334ea7898a4012751c4b5097e1fca22dc45b2cb920e628e88389cfb16cc2ee4e71893e45aa53bc06909863b42490c921062e29da72cc60d0c12183c9e0857686f716ac1bd84d92835395e1b897409ca3461c727c6050a99393626d84668b3b16cc2ce85dc9c97181430384c122d9392608686ca955f185cb2c84551c51270629781cd0a9520664e08aae900f201c40c4d878c961792627c5d50bb6431a403c80702f205bc72c4be9ab362cb258dc4d30885297e74981792011108681185092221024e04984208ddf0f44023833f0d121bbc1b24a0da0220f4473840118a0e00424ced0071d2205c47ec49758b1e313a200c4010719228e31884951bde183c2e347ad876e54ba3b9ca1b180e162c5fe4287850e0a4456147338c3a39f238fc3f1079a1074049d1e301251c0625f84d308cd1b9e88e84648b8f5124836456b88de11b485c41d58b6629720c8c61d17d106361ca9347006d05863058ec8825f393c45181611ca1002e3c1800b039a04bc2b296f4825f04bc2b591a282c30f447d7412f8f06002c0e685672de9039e2d7913c801701446b381cd00d2063401191a30f0618bc7d6800b1f6604bc8d1805122821e0c317818d0046359c03481cd1f5a0e8c00580e723661c0452f8191246e1514a23920b2cce4874b1b8f551e8a3e3c7258f9503aa063c0b04191831a008c02891410f06297c380812f234618bc6b38069039a3eb41d192330016032405d80b923660e9c8df85c7244213fc8df81911f423a9c7ab8f9b1f3e3e747269035008605e458d4191a37e039c1618d67141a484c07e8f471e9a064438f86e70f5a3d2472a8fb102c23eea38fce491f163e147a18e571d451b9e37381511d591b9e19682710f2e1b9c38f41919ea63d647af8f5b1ec23d0413880671b0e11ac1fd412f80a21e0c0e68ecb00a245043c183a3031a01a40e6802323463eb43178fbf0e02359c00580e7058615c43089667243a10f407e91cf202e58dc097812503225c4c0cf8fd0825f0e9c02891412c6e145c32391b30aa648cc1d1812f0e66198c85b90bb254a430a097c7ad025e1dca399c5db074e191c8d9818300a2450428b910b133a25d44cd84ad1bfe1cca885c3a70a2e176c32385472366060c1c5898b1322469427190eaa02f06348d1805100d207340118fad0f0618bc6b3800b0c2203f48d191bf27a504be0a3812e9f7f468c02887830c5e008c6b381cd00d2002c7d9d6591d9714ac0fe412f88de052c0978eca9f5b0adc8e84f8d97360c3c5854f7f893e12a45194f4d8bb63d0c2ed8f8b1d463d4c7248f851caf05bc0b04a0d839a511c0fe4701831a008c1d38a0d14be395c0a18f4c8b8f18bc6ca8def0e02171a7a6c147202d395e7da81511eb9297e02891a30c5e359c0e6806905c2002c07c91fa941b3b345068ea923963c32506c14b1e5d0a3652f89cb051a28322b5c1cd241a473a0c6d207031a3edc8e590e6831b01440e681fd2392468c0e682170aca154c2b5923324420e8c8ff92071f5a0fcc0288d6700d20dc40c68087273a599c90591b11d5e3ecc7c68f4d2216037437d86771efe395c12a804c9eff010c0b99326831b06340288705816a45020c6c3692392468c0e682170aca48cc91083a3240e3eb40288d6700d24e74382939d042e15942a983f300ce3ecc7c68f7f2cce482c040910b01ba09b47a691cd0d0a06349b98fbea39307348e45221839a48748e4d1c904290d1e1a39220a39307348e48216a4430dc41e0521da04a0dc48e74fad9f5a472c86b520f87ee1764211520da88e085a903d20723fe0e9c76981472041482e1b48085273a03f4b2f5207a3fe0e9c0a1814b1e71472631791ff074e0e8c0289447239215c491a864f0b5e182c2988461070547fe90391a3056e01440e691ff042d481e028914100a2073403480b523a147fe07991fba62e07f28edc0ed23ba04ea8e8d39d03f947268e491cf80a248da8e4d44707464e92226c7250899471e30d9330a387015c0fe51a5a24a322c630849d187d3f1e0a68ff49e8f3d1c0cb8191033a3f1a7a3cf47031e06647ab4f479e8e3d028cac0731c8600f400151799582321a204c4090781458e73092ad2521) (ReplayFast.packedGroup 6 0x204c10990430aca451c17183270932031c30085c700ea0eb402c85bf0512042483685a904d5451e159862f25d611e4909864b0bda2114a325043873618bc01194e90c16410c97682e30bd62044a3248138c6a0bfc31780232d3a0ba41768cd924e601d41d6805f1026447289ec2b30736008caa1849129ca180480682132916171a866c3950ad203e458d4da391464334317863505fe368c01187ef2c6e202a6d1d3ad1146145426a85170936368a893c30f13ad44764f2910b861e283a6d1d0cf1b46504c2c68793145e287439283eea19b2cbc2f2864f0b5217ac28a88a32199440e30e90cf98ae163451d50cdad0a2bae8da84fe9147008c1cd84b907620ea444c948b06da428491d80351c8210fc45182e115d5354626d860b1aa21182863cf91029237d285dc2ff05d606ac27f47ef85661fba85cc2652386099a85bc845236941b619388110211410e3058567093140f618789e4a06b11fc1765011887240d417f9010a06b15b46ca813723a94046a269010a04704d408c470384261c0c21c8023026a00dcabe9014a02f15d48189440a02b5c2423050118c5e0ba4173848b1101403630584872d39389671284649b0b129c6c24da39862368c4d34fe98b8a0e642ba4fd9894e12bc6284fd186ce00da597cb2f0b1216345304fbf85660c84a70952a9f6712bc2538c4c9f5f04547124fad826a228a7d0c321066d372e6e582f09f3b18bc213860b0c1e5a741788385024a11da3f7c7ef060d3e6e15983072d160bc27cac2132d392cbe5978c9c8dcf04543734b2f8b1e29424d1c9a3062e2cba7c7c0ed05d93e1631785732d3a3d861cc85cc9c6738ccb3d4f5b9346163c47f4f578c9e117a7a9c43f15d53d3e18b8b3a9e8f04049c54f1f86ae2c362598b0c831313740c44eeb886249e2770d4df05e13b7670481088fbb128c3ee4ed988722baa746c86f1b3e3fa40a68f4e9b3f21bc6cf4e89a01a5ac480a4d559db235541e683cb1d11355686683d11d1900a6014940b07960f446aa4ed99d1e436c1e790ce9d630bec19d4ea384ca09a474ec0e1055538a68a894ac955f1f5c0c240a981c202a200cc019155d1b9e00c86e691470064451418d803206320b0c01902c1171e00c85c69c4b00647144de780323baa6d6c0191db1365e00c8e9c9aa30064712437d80320df20ffc01903fd219600c8864932f00644cb4cd980324d82575c019287129de00c973a94af0064b2f497f80324b42473c019296d22b600c897e90ef00649f4487580325722436c0192d6d21ae00c95dc90d30064b3c48618032498242ec0192cc9213e00c966c90870064ad6481d803256d240dc0192739204600c9224901700648a34805803245fa3ffc0192291031e00c80c6806f006401b47fb803244723fbc019224d1d8e3b787628fe750bc04c47efad160baa3eec4e31bcd1f560df87a88f6736ccb2547af85a65b523d5c5f50f1d1e9e2d7924c8a7b0d7c70885ef0be24e1c29e4561a97a51f2037c4ad00dd0d8e0f585811b590626050929703120ed4ac9433f814600848a742c98b5e028413440c18cca5c842ef40b795d61cfa053c3b725f501bea5e87fa80db084cb22406b81da04ea034cf1f027500a64738d50803300a453b8018805300648c587f2804f4aa4a854025867e0d8a00cc0290fe600a4013802500325b1c08f4029814e00a43f784bf27ed00a601380250032111408f4027a20601a401393eb00da01ac19980b7005201bc30191f8816f009c03480a7102217f430c806f0f4e030432880b70b4a49ac3d940c189a61fbca5187f6816f02dc01382a90bfa18249f583330ca2094c182406f816e135c94d8f5301821942034d1030ac21eaa014c0a70f5e1f72013c0a70fba0b2405393eb00de01a40148019004e1f541d883ad0fc63a8c40587ef0ffe07f41c186c50f5d1ffe24d87ff0e561e6c31d94eb0c324f7440247d5862a1f523ffc49b06ae4fd23d7c3170f4d0b2640880a7814e158416487ab85f64fac036806b05660c8417842c9814e158401280190fe622b443a41fb894645ca0d9d05d1c36088484a41a19fc6411c28390428253087c65d40c38252068416440c184be0aa2053d3eb014e1f8c0538019004e1eac32780c103ee030caf096ae818300943d584d509a64fdc25c851109ae49fc06096a3003200a41c1802703f6009408d80c3078201bc03587af0ffe3a7c76f8edd1dc63b8475880031dce0f440d947ab814e01b40348019004e1eac17d81f710691ece0378069005200646cb93f68f5701bc0348029004a006401381f70f5604649fb83ad097e1ebc97887ff2e2a335c93547aba7d601b40358025003236dc08f8f530c0617f43d582f106663d1a053c0a710361ecc0368069004e00640fb80b7055215e240dd3eb018200947c247b3814e4fac3d9806d00d601a440d881d0ca2180c2fe82f1066615e2419c149028632ca40ed3eb014e2074129930a903b206c03680690af1206e00c802725424fea3d9c81b014d1eae036806b0c0617f417640a79eae21b43d587b3014e21a4435858f00d601a440e82fb22061644a06849b097e233431e88612c36217240ec81d062a20ca053c4d710d6163c05b8019004e185432885ad0b560aa440e80a7047e4a6c3be81a48f573d5c3d58f5a907712b4086903c8f571eac7b08f8f14ae0064012816d0232)))) (q (q (ReplayFast.packedGroup 6 0x521a651cd930c0a182c49d94e30b4a18543f185e52d5e328c20694869c8348142f24df781da046402d88ce9bdf42c4113907a983f0c5c4804813aa4e099a381c0230e06501c02f884f10260bc2381c60d0e05233e01185510a960e044bf457f8c1a15fa451cdf71e1e053c80248138b4a3802381c78305e11aae40694b907c915feaf3854a8ae3138c64245659c020bb2288c52b0c5e185401193172cce16fc8068fa4815702ac02683b288af12b42538c1088a712d4802443f86ce21721f4c0230b5220442f642e1a6aa1e0c132416182c20b7616e82e0867f12d41cb95ba85c329442c38c9685bb15fc2c68a5882cb1a2c2bf8d8a82c32cbc170816105ba54ac077930b06420acc31787e3286a0bc421f91fd02c90bae01180c682c32cbc0b085a705c2008c3f185ed0bca0a8c2e280c705ba135428a81a7077a06142d3833f07d10596a0c82ea82c32cbc17082dd02ca05843f184570765059616e84b905ba058459782e10fc6114c2888457075a0e6427f81a7030a059222bd1b308ad114e59782e105ba1f8c9d6816485bb2cbc17087e30669058659782e102c20b7445187e308a658dc9a98457a5360592229cb2f05c20b743f1843fa75a0f1a1a4c0b9017613ea19ac2b30642042417542dd85ba2cbc17087e3066a13ec05c81a726a60d2219ac2dd165e0b843f18023017603149a987ff0c9e062c0b242dd82c218bc16e839b066a1974247843f21410cd60b082dd07362cbc31782e11026008c1d383351c825a741c1860b00b24bb440280e5018d0cd659782e10fc650d498542dd965e058417087e30c6a131416e839507460e0c02c83352d160d260c18164866b18d40b084c50cc659f216ed23b0c5e008c1d8948b2b76428466c80b905460d24b4e857102760cd416e9042880b02e4ad74335ad860cd41668c1e878f0acc19082ea82c305841e387010aca10e427a43c780460d9c1bb884f02c210146db84f507361ed41e38dee880b058425a906c85d754ac98594df0d550586170832102c10596467858d2ab505860b082e1165e58140b28db505d6118c1d484670c9e1794666840485d718bc011836706ee213c808821305e25a2ca95416582c2185c597862f02ca0bac89b94292a82183cafd42ebac0a12d459782e10fc6126c1a990cf2826556c3c9858d0e7a28fc52e93831439059630b862f00460d9c1bb8453109e18420b0cb2f05c218bc011860b02ca0c9422b836f02c2204c175846088af008ca14846510260bae32782ea82c32cbc25a82e102ca0c94306860b0fc607e4b02862f00460ddc1b78457074e204c40285eb208615e40b0968b030a233a0b0c60d00461c0c0b041658c1605947cec46308b211920b2c60d0c162cbc170862f00460ddc1b78cd910260594822846105e2193c09882eb900a17b20b2cb2f06ee18bc1b788132c0a12d422b83a7165e0b840118cd905d61f8c0b2968b030a3e720b2cb2f05c2008c66c82eb0c1a182c3f192df02c2307c40281651f390bae306860b0c5e0ba41758c1f02620a8c9dd4f9d965e183430582e103f2008c38180ff05ae04c44028579119f2424434c31713c91c0e0ae8353219e4afc8ba955a8acb233c23184b509e9158e8b38531821244a2202d103219e0d4c2518b2b2c2a3e72170cb2f05c210142e2862f202e158c29882130aca0b7419386170046031c30887fb06ee01d41d645318ac6008c59782e10c6a1c0c80b82ff2d3a51442998531035204ec00e88692989158e597862f05c218d4381840505fe33342b182b32e353e4e1bb8f93076541b625f84f4880b2cbc20280bb2ac9101617090171b6e0c9c59785eb0046101280bc2e10c5e18d4597870305fe1fba808c6170ff6295a7e2c3770766013c2334f93809e118a381c439096a0bfcaa187031b6e4042381c439096a550c1cd8d950e06405a6d1c00b0759307e82185ea91030d5c8b548138b8a0e6440983550ae1204e2e2922c890b28bc2c68c30880b2044836890e865f0cbc1c2858d2c6a307a1c2ca1f0946288a197d535093e12a420242e1965e44f41c28da30c6a008c40984850cc6131419784fd017256ec166900505c23e4c1ca884f0b22050c0278f0e865f368c31a8485070a0cbc31790ba890b0acc1cd8813070a368c3178b2f110215c4242862f0c6a0bfca2682ea890b008c09b848508fa031c82180e30cb922061c2802310262cbc2b285eb078e368c317863505fe0bac0d68e5f20da0a22409c3851b4618d4409832f09fa06ac7e248138c5e18d41cd969d11023e941e3c39b004604d423e948b19b10e166d1862f165e18d440984c5070a17141cc8fe9208a15c21c2c8132206368c31a86630c761e4439784c505fe0f1c1598b2f208a084c694862f00460e1466683b10752522c1a591b1226a3e4c80281431e1d0e163178d29165e411430884270426008c2b88385072a45241718f93200a050c7879659226a59741d950458ace15941d8948b22c217aa1e3cda30c6a204c26282ff0cc634a431783c7056638ca1e3d07b21d618bc306853105320bb4b4581a91fae0f1c09d90dd28aa03b42638be9208a3c3c0888223144145168a2967ca293440c31782eb024a11dc8675147864e031a89ec0bb0b8a5592409cb2f1b46204a821d2131ab3192c2f648138736204c2e28d58902744f4159839b296218bc31a802305fe) (ReplayFast.packedGroup 6 0x30c261cc4ad187147562568b969b070c5c18a88f08cbb197418c8d82a39f473c478831511e5473e18b91cea3a323cc8e7c31913710dee02b837a909321246db9172a397136c8e4c62d073612d421c8d652c4d2baea358afe909345d48b984d725e245d48b984d72c1e45d48b980f50c6a0bec0fc8aeb1092470604c8a709093008c19d91c107323fa410a93d5003e2122575c0f522ea18d417d80232a820db481985c509724eb457591c1866e0a8c43051b196fe12a45b35173821245d22bad1a30ae9212642483ac865f126c8b9832ea34b0d7c5c75175a2ea45fe53d8317124945d618a95848d9318b43645173873656ea8b6c3152aad204e4098264923b247451851498b5e4a228a2c2fb066d3b6630b8ed8a27b31b42718c56a26f04740014f4992423d2418c893891ef274418b88f6937b0c6418989bca26b270c18a89dc91ff277418b88fe9bfb03b46fe512981de4d7a1b5c36b2e81449607084728237596408d4dd39ba6277a881c8cf0b0e30d2866c05700b6062a85dc03712fe51224efd5b713bd4286479858f1271374e1878dd30b1e161c5e7506d862e26aa7a4c315124130962d68baa946329cc18c81091269247618a831702122472515c4ad095e309209cc545076503d609c8db701e905868f28f49146103d607a8a2b0b1e161c0b08ca4a02f04447b04c4baabe12b40888c4a9ec318ec3c987250daa368ea6982c0989718ec3c987250a920d5c2284a2b81ea058462548cf944e160c51543afa7b63d842b941618272058480b88cf0a8e03d4317852b1b460ebc2d692b323420acc22193169f0b12b42538a1e919f405c0b093a500be185401183690a5603d431a8f8505fe233c6d68a5701fa54aa467d3a500be14ac0fb806d119e17327c2c62f202e05849d2805f004603d47c2881b06fa05849d2816106d2008c0b0852b0c5e185452b9045acb203e48804f858a563e12821c0f32cb9405e0b095e50a565a9407a861500461e041b48a57109e3e14808c81b201b03f4abf4f8584263e127ebc32105fd277e4ef858313c12af62c38abc9c4b00d47124f578a9a15443058f569ba7374c5054faf8b5a36b27cec0b90551374e2c18a06827304e407a8dd301ea04e46254f7f89be1942787c0ed05e13a1e4d58317166938960198021234216b41c84dd38b1e161c6524c4b94b2160c530491393c2158e18b8904827303d40b0862f0a5604e41ba854d1b46058407a81390a560dd431783ad07323a1c0b0813906ea0eb41ca852b0a9a5afc2d6862f0046084ca1a9011003a244c30794fb0ac504e607a81611ba60de46259141074604e2625c16101ea14ac6258635098a0ec41cc8e250c5e3a1e2e685729c4b058430a8dd306f2008c295836901ea312c6fb8635098a295c109803701f245126fbd1250b1e0e167bf83849ba7058407a8c4b0a5618bc31a854d098a0ecc6d1c0512282002c94a8572989714ac317802307364f6c1098b1b1036374ca584b1b9b461532489c615004615243278e24919f14ac31789c100da10349ed4139a52a511a07ac0f502c2169445581390c2a008c6f3942f1636244c71e88ce963705842d280f502721f8c0118de71156185431a93a50c5e5784713837d07d204c417f942f0511244e2d284b9088204d448984f12d5d233e32e88cf0b0e31bca518c38919f28bca518a3e8cbb24242c389ac85d712e432e413982c2169407a85e50bda008c4cb8139054a4f142d293a50c5e57841bc8369256607dc4e093db262e0e6c1d08b1b0a3104e609c9165261504e60b080f50b4a04e42a58c4b0c0a1ff209ccdff0b4a17942f68023132e185431795e11c4e0bac192813927b64b7c1cd90cd0ca10e0600e83811bee233a71ac0ef060d37deb5086150046152430586051c49308608a938a957f5ba4add44798176376a1c8c023103625fc2a440f582c2169430a802308f203d41c883752d925a8430586051f5e4e2a2b2c1691bcd14468d084a39c8256ea1aaca03061e276a07dcabf062a2ce207ac5110c6a058407d8023132e169430a85510a960dd4305860518960d542b284a309ea308474382ff098a03b407a8f0f1fae43ac86e8be9098e044460e4c218b4a15441ba8dff098a1c0eb5785e5081a56ea2b2cc4b0b4a403460844798a2205842d2863507220dd4b6496a12bbe182c30284791bee3e7223cc023132e18543818e868723144431a81610b4a308405d901708f21314add83911c8111e601189970b4a18c423c82ff0aca04d46f396850bd911e605d83972b7618c43f192b323421c0c23c8e34a02f02ec0b085a50c6a1544625837906d2450480684c51c820ec2806c0c50176008c1cb87ff296138d630a802322a238d4651c81b0759312e2d280230aa2594440d4c2182c2144460847038046265c2d287030aca0ccc97b4c118b4a5aba251cc4b1822128c6104c4b8952127c6258587146530866108587144530466088587143d14460b085a5274a18bcaf0837d0a565b0401189970c2a18d465182ff262e144471984c50b7e1956b2c80f90ca9328e2d293a506f2389caf08dff05d60c9496591f526150df61d1800b27b50dee05191c12d2103ee6c986050c160dc449d94e30046265c30a8ca31d0e0dec1be83b3075246cc07d437da01a13121bdc5a500460dec1be8df6a01b364c29686050c16185409a847f1c6a)) (q (ReplayFast.packedGroup 6 0x16ec1c3855e840f14942de820698970424487453d895214f23d9c4dd0f652cbe06e920e955f187473c400587ea00124dec0db1379070606d81c088ab1154821406d8a6601b2456c0bb11590dae296836a94fb09cc8454a77810629da513c4d92e7104ae068812a93bf09bc9674163832a058a002c1950009115e22b8c5a937b0fcc92e41c1832a07024dcd5b323b122b605f88ac90eb56cc43a49a3825a1f5458c4959adae2aba3eacaf50faa2c4a478c31514f90b261649189252d23ae4678929036e2b92467c313037e24c2428d33b1675212647589588ef316ac2a545838b524a1a293c05d070513ae316839b087212d49384497828a3ef21c2c4350a4d0e0624d85190cc5068626290ec82ef0e6c31684391aca4b9a0b0c1a1165e13ac94e85ad02c205dc4ef8381092e212430f83852205125e4ef80f50b06163c4fa861f144e0e1608884ad1ec244e41c2438180460dd426d96a107021b9c01b4385892e21241c29102892f03d42c1858f13ea289c1c2c61f095a526a0b0cb2f09d616b41c281a101ea008c31a852b106e12149d28fc91b5a05dc1ab84971bee05a415d944323460bec2628def02c227ac3bc912289d70e1459781a101ea18d40bb885113be0c5427548518212125e73282fb137105860b0872b0f36125a3bcc7930f221c94397816114462884a9f8a1e89d7268c2c1858f13890e1659781a101ea0e1427585ad1ba622ac9d2852b090a0d5c3bc8f8d18962cfa3bcc0f50e662cbc2c788cf0c761e4c3928161145d13ae0d095bd0b1e0f6eb1895c2870b03d459781a109d616b46e98837090a4e941c28f8d10a23ecc1ab919d07b50e1659780f50c6a0bf4275858f06aa538c41b8485070a13143bc841521c51de64e9830f13f913ae0d081090ef2163c4de88f1062213aa627cc4f211136d626b965325352cbe0d08b2e9b0712fc21e8da683130d5c0c44ba9a9de168a4ecc7d706111abe5dc830f1649149e36e812d231a0b2c0e2827b04161abc32b852708661982467c58f03423e144ec84ad119d2af66d38ba893db27b457648cb91be4b1446549eda8d62ea24ecc4b9058e0e6c94a95ba9373135ca71833b13723f243c0930f2536061c077811e93735a6486687f784b64c321a7c035069e1fda4d1cabd139110f609e96d7087a512a2c3d6d5066d158e25a8db4892f504c89189ec82ef06842c389df0b0e2cec2b181a101ea18d498394e30a56428424b83191d66163c4ea89d3137212142d689d7274a127c1ab8e7113b21ca41db8713296605dc1eb44978c2a12fc26988d7092e3f14b80458783420c5c4d185870b06163c48049a3862e158c0d090cf097e134c7e28d8313463d6a867c3170342360c7ad8eb30b1e2412759c1a101ea3d2424285ad1d65360e2c49702934712fc30b88d70a56125cb80499b98c610c4639497d847a077a489c4a7095a30522b1c1a11226163c2b1897d1336277c41b91d09337268c4bec9130b1e160c60f856312fa20dc4fc45638ac6571448945638342158c18b89130b12163c0d080f51336433c6c184851bed433e0d08f5a933703d4489858f062e0c5447a861f0c761e4c392897d124a16b49d288f9090a0d5c8b588fa92fb244c2c494cc92270684489897d13363d2441b89de9337244c4be81a11e920c5c41b858692fb06844be8b0b122603d47a485630b5a4e942428357219d25f648981a101ea3d2418b897d13362544254861f0c761e4c39285630b5a4e94242835722d6262a867c667163140c618b88f89fd30c5ca994fc3ae0e2c8a4fcc317062a2492486c31722da2432482c3171211161e48285871355212607a884913f13ace0d08eb316322c2c4ef94d50ccd3ace0d094c69d0f0c5c4a8456393be158c2c1858f183d158e0d089df1d0e161c2b149a3834218d498349138342268c2c6891287b70f6c22541bb83762ea272dc3131295214630e861f16d921262c38b828cbb134c8e44485a53a0b7610a86c883770c3c58c41a183423f0c0dd884905b9116625a92e686a70dd4aef41bb834219742d481bb0c2e2eac76e41bb834219742d496bf01ea008c8fc81bb23463fa475b860f057240c40fe83531f2506ee32e91f90542068430b85a900464804abc81bb014a09a411e87fb22820d4c1d983b106ce210c2b441bb81ea19748fc8023240217144088e5b034216a494387e32d7e00741bb813d06a60ecc027863501ea0bdc22c81b50b1a544c0dd44599eaa3b1c0a3900486a747e40d0861708b2178a197d14f07bd06867e1865d01ea008c3f181a11bce4a7400e8033065e0314194886a8343068416e432f9d66068632e80230342379c71395e123fe47e20d0cfc30cba47e415081a10936506419741a1a4021714011865d23f220443f18fc302ce06848f0916910a1068632e87e30c6a3f0c2d491f9108a2eac07a92010b8a008c4088e5b0e6618ec3c9872509ea0bdc2428353219e06848fd916aa403559c32e51ff85763ada72dc39b1cb547ee29d9608a3f31a8432e4fc38cba1f8ca624eb79022093c3f84eb38cba16a4b574e5b9cb639663018e589cb718b481787f1047a1fdc24c81a90fae0c1a610c3b71d6d124e24983a109311fa67598e5b0fd23f0a424c5a50046136cb6483750702182c610897e8cbb212430a865d0b4a5ae2424c84905b947d621593688cbb212432e51e3895a) (q (ReplayFast.packedGroup 6 0x114e219843b81860c3c59f4435a07a10ce57881b109b618d417e8355062a0e1446c8d8315110e167a081b086ab06c47a08c4a836353141aa960702c2187c31b879306aa1dbc18781b1013237bc0b0861f161e158457f41b18362058430f86370f261dbc6f780988363058430f86370c6a0bf40d883550f261d5c9d78357161a360c21d43558362030c0b0861f0c6e1e643b28355178e28146ad8bc3070a18d417e865d1b062e8a1aac1610362187c31b87930eae4ebc1ab8e6903c2147c26b876f0c6a0bf421982c906aa07ac56e94bd15be56946c18ae086ab187c31b87930eae4ebc1ab851f13a210d496b81bb884e39fa0d8c63502c20bf406181b106aa187c31b87930eae06ec229830f1605114e08e896112b6167428f973d290606dc56f810d1d8d06ee0b080c3036206ec31a82fd061e233c2298dd286ab06d480441bb8c6a187c31b87930eae0bf44ad88f70a3e5cf42ce81b7200a12d46b28956836306ec0d886350186058430f82fd061e312c1aa86cb2aa22ccc31b87930ede37bc57b87e7882a2bfa365c1610c3e18dc3c9876f1f1a3a042b08def15f50d56187861f0c6e1e6c3a884db1d6625643f389a31f2d06ee0d880c302c2187c31b879b0ea21e4c3b78161061e312c1aa89e113ba06fc6f787a913a506c60b080c30376058430f86370f261d5c219876f03620e146f786ca870b2ebc5ca41b182c2030c0d8861f0c6e1e4c3ab89ed070a520c45141bb8c3e18dc3c98757036218d417e81ba8fcf0dbc474459d977e2ee4a418ae48377136c87684b512b23e5c09681bb1746520c57041b18c3e18dc3c9875708661e64332876f0f22282c3f38a0513a2147c73493af1bde07bc36589fd0b3a06c2724c11128e9351e187831311e5030e6a380c30b4a18d417e816121da392445585ed0972047478987bb1d4e46d4b42813f1cbe0a22753d0e70b4a17b42808615048237dc12d8de724d64cf4749803301a21c7c1e290de9c93351c0b080c3121e18d417e9009036a43b46fb8ea72dc23922753d6c1090a1312724c63505fa514c9cc8c5a9a8f030c2d286151756351a708c117022a25fa6a3cd4718951b9e26d83531bce0dd494e81f50dcd351e0618e110f4a351a708c63502c20bf40618df784825784b2882190a6e43b4aef904920fe0e9c6fc820d21cd351e6f381690576281ea2192f68fcb0c3ca3b4387862e246a061c38716660c3c06143878186058431a82fd070e1f9450386350c3e0c3c6fb831328ea158449584b91a8e49aa6fbc2fd1607233c8044a0782c2187c31b87930eae4ebc1ab8b0d061e233c22947e5a382030c503830f070e18d417e87e502c2187c31b87930ede37bc6fb8af79606158457b4df782c2187c31b87930eae1dbc6f793af0f361d440df916f0a1e13841ef8aff07964002503c38702c2187c31b87930eae4ebc1ab9460870f030c1c38df70c3e0c3c1898a07025a24ba503c63505fa38440b0831328ea281c2b0926b125538464678ea69bef185c1878dd309a6503c4874dd38c6a0bf446794f31acb04b46fb8f54870f030c0b0861f070e0c3c45180990c6e1e642d4942f108a2d36a8c924a940f37dc67548a38c3e058431b8793114618d426287dc9147374c58047dd8c6a0bf46d388a326225b5c94043879c120262061c1610c3e18dc3c987570c6a0bf4061895b1cd20e1c3ee811d140e24a456f8ae3821a3c4a3eec1610c3e18dc3c987570866256c73485a9250e281c4948ae5036e114a1c3c1610c3e18dc3c980c312ae1c943ab8e690fba0e1c475c9291c922b7a3eec1610c3e18dc3c98757086616a4943861f0186255c0b086370f261d5c7348a0711d62b943ee8ae2940f0c5ca8a40c382c2187c31b87930eae10cc0618bcb0c3e18dc3c9875708661dbc28f8e69275e07841ab82c90d961f9625c8d47285d1b2e9d783570a3e187ca30843524722b9456e8e1115bd10d64ff856113f910ceaa48e6907df54f43e081e914cd030e2d4861f01860fbc941838487df16a40b086370f261dbc39287571cd237bc943838715c22b741f78ade870f07ac15f89ff0d962802061c1610c6a0bf406181a0870b35945d140c38c6a0bf40b084db12b2030c2a98f591746187c31b87910f261dbc3ab92c51cd24ebc0258af10363147c36e861f055e4b5c91c96db070a2802061c1610186281c5d28bc315d22eec0f581908187058430f86370f361d442928af1055e10cc0d8916f0a1e030c5e5861f0c6e1e6c34a8387235e035c0ad4433940648e45dc41b18c3e05840de81b117960e1e3c987571cd24ebc025876f258a1e643b282070a4a1e440f5955303ca1f94500843508660e1c8db4b4b96962d34a7585b322561e6411b8665273609927d9c313061e249a4d4c31313513e16080949a92c3258418b8aec9eb717248774bb3aa062eca5d7c1610c3e18dc3c9872515ce04448c78bae9e8716cc4044eb38c3e18dc3c9875709b6569473cc357061e4ebc599495b92b62b9a738c1bd234d37de09e93112daa455a6f7d6190a3e55cc0f083570591374e3b781612c32147cab994bd03c20d5c57a82c9013136b609f93112dae02e47a14d65972a51ac57349ed93da2e6a451cda72dae228a62dcae9062e2572588c5252aa510ee25f8e7f08760f1418790dd15ea0edc588495795c20c5c4ab45bb962a0c5c4c343878a4a) (ReplayFast.packedGroup 6 0x3104a498c3c92c3258464249e7958232224f0d73704c9274627f851693532b0c18c89b29347479c636495b92b615d24ccc4f5133126862d98c969333255c8754975877e0ea24b4cdf9201205247cb495b92b625842be913c92c331bc2718c5c92b732142be8c7c92af323c63a84e318c92556ae38638927f4304848821f20b1247e24382ec921f092c340439d873a396224bcf39092e38722cdd1070b3642a2403c8071a9523de9f8822126b123c6762814f02923aba475d4b51ea600da46bc9691b023c72467d00f1c0a05247d448ab9f76051479b48a3a7fe363242dc229042a4252403c80704421fa2425d68b05cd212683d814d1ee120f687390d307a23a4a3f2d0211c3a05247de47dd866608fc18247d58faa08946d747d59de205147bc459b8b36445a3dac4c70f3d1eae01e803b00051b9e6f08e1f0b36383a365ce191c1a166c6ef469da23242ac2cd91088cbf313c88b90c50bb244322bacc8d0cbe31ca286d3d92a7d129e86c90810ab243ca229cd9d1eb510ee10b82ec886b134c28c4433a632336452b44199aa255da089c91f02262a7a203c5f5089d0d56254850e86271eac8bb4189a31e4794080818884f3021c041826884734b1462292bb04f208e2188c1752b9d076632c81d8857305ec3d441bb88321a0a082c2b9047a0c2c3f884ca8187041406184ad06aa06ec5cc831312f506ee1aa81bb018612bc0828311080e2c341ab84d30cba23644d493b506262682203cf4f13310c460828bbd0cba134c5868bcd11b20d5c1884355820a030c2568b090376030c257810516760c3c061849b09b610e422f8357020a2ef432e88d9179a0c469da8bc48377030c25381051cee2e9a082c105018612b40dd831116860c4c4a143118376030c25784a7020a101c21a831108660d5221acb45168e10ce26988d8880f06ec06184af020a05845a7831106aa2c341ab865d2b8e4cdc72d435586262522188c4a7062625120ddc0c302c2041425384ad036206ea17cc357020239320ddcb451686472ca3095c706ae0dd499b8b48820b030c25681bb020a54c20ddc1050186129c25782f903760d5426988d90186041425381bb061e0c445364355880e0dd4a308313062224620ddc2f9018612bc253810506aa134c46c81ba86ab10d426d884885f3187c0b082f90c721e4c3ab843b0866030c21d84a705f239941aa443b820a312a17cc0c3095e129c08281612b2a187c31c87930eae06ec5868357275e29c20ddcae1062a2a22082c105018612b4a3a82f90186129c08281bb087610f62d688aa8877187c0b086390f261d5c1aa8b0d06ae4ebc3f24355861e53ca0ddc2f90186129c08281bb09a623644ab41bb85f2030c253810502c2187c4ab81bb12b50be606184af29020416061810505f212b4b2042f98186129c082849b09b60d5417c84db11b210ec187883c88770dd446b8e7f022e182c43b81f309d90be646c82f886ab136c0618161020a39941aa44339cf22c321aac4af0c3e18e43c9875709360be421c845f06ae0c3c9d78b2485f30c3cae04105818612bc256861f02c218d408282f915be2e445c986390f321d94a528b950c2a1214a1791d51ab62e6a17cc105018612bc253863505f2187c0b0861709b610cc31c87990eca10d4a1788d9106e0d546ad8ba4886b23645d044338c3e0584219861f15ca52945dc4105818612b44ff80c3095e129c30f816109b6280c4e88a01055e23640824433820a0abc5738ae103773c7c99b4105979618e43c9851f266e1e241ab81ba8187030c59d830f0209105e18a8b3a820b2f54061c105018656744788ac8820b105c08280c31f65105e08280c3127e2b22082c0c3020a06c61878ada820b030c5648161036204145a485ad0c7a1e4c7a08b43022211347b081e11f922d2a0d8c0c310b618d417e8161020a2d243738ac9168618f40888793089a3d840f08df6820b279c564851f03d6505a061c105121e105c0618105036205842d6861f0c6e1e6433287650c6a0bf46a382911ab60c4c2ef85b108664e947e490ed074215d2219c30f1269105e082890f018604140d881610c3e18dc3cc8765082e187c31b87990eca1e4c39288f71ab6316c08e863505fa1214789895712aa23aa20bc8f71ab620dc62d43858a561ed21aac4d3097e236421e8abc8187030ca468105818618d417e8355070a04141538975020a0f6a1c2c43b06ab0d5406181610c6a0bf408282a715260e1420b8a67051642ca20bc355020a27441c2c61f062a2a1ca818a8a820b06c408282078c2a3092082c355070a10cc0b080c30362312c082861f0c6e1e6c3a887990cca1d9410382911ab655442ef85b1082e54241638b27082a2be220bc635098a1f743ea94e3162d081e4ed81bf0f5254244e9410582da187c31b879b0ea21e643b287930e7a2c2c594884d109606fc286850f07ea10d459095d7233e13941ab810511d22bec20b95cf02be121434e8b35040e02ca21ac635098a1f7458c4433870a0d540d880c302c2312c30f86370f321d9457689d11ab610cc2428ae8886718d426287dd15c10e16187838506aa06c40b08c4b0c3e18dc3cc87650f261c945078d5b086612145cb8bbb105a2ec2219c63505fa06821c2c0c306aa0c3c30f8bb317350d56061863505fa10cc1aa843508a60a441c282a7097e42c22cec8371671)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f498587930f3208dc8e387250ede19943f09367293626245a28bea8b3f07640d7459daa56059c27f44ed89ae4e9a223c2b306425194223860526c9111e1598321261650d442542e7a9be0b9a216c11d2152417c74b8f390496242a1ecc4d30a2a1464259963686c30ad46e641d986420ce20d7c1af03b23d041b041d983b20f648d881d907b2058431e87930e4a2dfc5b38adb105a2dca1ecc1af0c2a135c9fc836183b2593454241e386f20da443541d9835e078c2d69283085a06bc0ec836103c6058430f85ad07b25794223828104ca08dc52e91c714b1111e31c87990cca17846df842f0b662962217ca45082a28621ecc1610c721e4c3878357085e022c1ec8a1d082a0f5c52283b714790f661ec8a1c885f0d5c2e981610b5a09a41358087047a0a046df881b1f9205a44f684ad1f0a060a216c1d903c6030c3f18a6086c306bc30a84d727f2078eb1481d983c606bc0ec8f410211078e0d78e6503b3076433381af0e0616b430a81e3175605847e4861f26e21e6433287930ede27b46df85dd05022b7c1328add046e2f842d08c1a83b312b40ec41e38cce076424d81af283228aa0ecc703122213b4295851b0fbe058430f86370f321d943c9876f0b5a199c0ec859f13da08dca928dbe83b3058430f86370f2616741578703122213b428d87890a5618542d681af0fbe2eac215891903b22fcc56e8bf083b310bc216861f055e058431b87910dba5b6c3cd87510f3219943c987250e1e1b5431a891706c2111c16081e30f523ffc404946d258e0654b6e81d8923331a456e8c66922f114415f82fb208124461ab87df0e0616b42ce81610c3e199c7e4929d0b92086448889ed1b7e418c10f909c9223187c31b87930e4a4fd23efc7030b3a199c0b0861f0c6e1e4c15787df06ae13b428d878918e610ac62047df82c2187c31b87930e4a31cc8f28c408e0706bc08487db035e04242ce861f02c218dc18a87930e4a1cf45568aa112ee06ba2cec6670e061f7c59d8b3f15ba16723efc1af0e06042473281ae8e07199c38185ad16763f2459f8add16711c0e0d78109035e058438187db89365062381cb3b0c3e2bfc58786390f261cf439284d71646573c6de918e8ccf030c3f181af0a27169430a96b8857337fc95895de835f144c15c81af2bc2594410c80c30c6a199c14f8e3b25320c5c5ca88f48ccf144c48682b98572144e06181af1bfe577c9588e3b2b0d0ae60d782b9018624440d781610c3e18dc3c987252bbe1f8c1ab89168573030c0dcc49b2bc216946ff8702835f06bc5328911035e06e4a6c8b0a837306bc59f81af062e26bc49c82af02c23d242d68991085650247e489aa835f06bc0dc8317139e2b2c59d831712422b441db8b2728f62b5a0dcc94f124e250447a890d128e0edc593947b129906be0d7831712220ae40b0861f03710ae60d78317121206bc30f83170572540c4c742b9835e058430f8639062e1e643b28d5b135a06bc18a83170a565a9449241b98c721e643b2897b2a722c9c4bc41af927a2cec0b080c30656187c31c8a6f0a2606bc56e831903720d5caf28b3883732cec56e8667057206e45348af9090a2bd215ccb3b126224642428b1283731e6c3a887930e4a12a415c9498835f2cec3cd87510f3219943ed87df11e6276c4e98319095220247ff87a90b6a16dc0dc81af234d144e5378b3b0c3e144c4f28add14e6579449a4a739676058431c87930ede1cf418c95e515f229cc276851b0c1a2c7cae783b702ba2ea2593c5ad1f91144e5378b3b13ca2b7449e83570cce0c6459c8fc90c9e16b453684b9058e144c2e64a6f92222cec4ea8b4915ba16b47e48b0694cb3a1c56c4a31862e250a490c31914c9245e5a48317062a479448b491186ea244424d8f5692230dd49f0891092332ca456e8b2692230584537837506a624648e795e50c6a244417d821b1d9d2466486955714c92446140861f0c6e1e64332891914620c5449085e1082a2442518cb3b1e922b7451849db9726276a4a4c31712912e5617d93e297270c5c47e4b9185f620d2537c375097e3d5a498ca6f12612d2e2568b499fd2558248cca6f12320c544984a6f86320c5c5374b4586320c5c59d93f314e5144e2078512812703440494b438c5a239a514d3551d4517ae2e888110bd5167e4f6859f16c630ccafe8a28966b18f43c987250ede11444f6859f18792c8656e8a8490774d5496e428d907612b42f78560850f0a1c14648c5810e008c04181a50af22312584c02d005e14d2581c58b13652bee8d9923304cd2a5626295ba850f0a1c5eb828715292bde8a8928a95db5bbc7bc4ae9990616146454ae59436162c6034a5b94b6162c6544ae1945a30bc2c58c3e8e6b189439a47f780ae1fda56fcc23082a2f8a4bcc8f912f2356c4a14763876e1d8a54ac28b1529260e4f8841513d125ce4c18971086225ca3b1d3a10ec6356a56ed5972aaa356a564d6d52595260e215842913052b0e39186dd05951cd639a953e957b272c18c8906953f3fb47b781491b812a4e1458dbe95174abc6ed4a898e520edca3748219042426a543cc2f095631ea533c8251dad283e1a594249097212c1834a0b8c3e15823f8c23f0fe128161af94c30f1d280e636919f186123c618287f10651228e47888a31ae52806b058c8c93ff14742af93010a7d27f605d85ce93db) (ReplayFast.packedGroup 6 0x17ce8988b3a8be305842e181e112a6187c899851f1361170e05b94c4889f0d7c227458d932a0c5c592450394da0c6449743618a660d821fdce4b0c810636042818c867f02ec19f419b83360fea20cc0db1ccd0a4e0848f48851b0aec71a428589c2140a108c2b51b2d0646a008210821f038453b40b782c20a3414c824101fe02dc2c685f10526005c50e888f17f230140f5851f0322475c91c941717de300430f849b08322d7a00bc32b1dba005c40b88151492297453084af082a18f499687990f3619943a8880928da1ea42db85b5032a39c200bcedd09b607ac00b851f1cd2505c899875d0ebe126c2f9861d0e2a1b6c16081011c9a4b8c1ab8e6b18c61bb462840179dba07ac8eb8c891956238c4728415233212bc31e9417265a040c08787990bde148429182850cca45c400b88090dd2170a149ca5117fe31f464c88d311a205b41208edd193a1054257863d265a1e4c3cc879b050a0a4c38786650ea22024a3685b518da0edc1e992c10f52065402392108be302dc14685f10ee207ac3818bf917ce301425491308e0707ac29e851f1cd2505c89987550c3e1dac8d8930b046e168c257966e8a7b322429e8c3c8be302dc14680ff18fa30c4254863d0f261c9407f882d18d9163605b828d120a03fca6681eb062e267c4d8851f0ac312bca0b40b78b1a39942c680b70be228745178a5d2e621d7439587db0ac117c62c680b7051a0a640f587030be230245f38111233117c626b8911187a310428f8e69233244cc3aa81010be21cec0c295a1183924461af87db1c15163605b828d0532163448284d30c2e503c0f58317136226d428f91992266040430e93751319163605b828d10960c5c0378980816f0a3448b8e6501fe0a6414689171932244c05b930b0b1a2e0412f861f2536040450140b797fe30c44898635122254ac636815d23c602dcae749138c6a244a48bc0ff2999244e19c96830675163626b865104d2180c185830502fa0ccc6a68cfa86271d5c18944b386064d7a146c29901fe2ccc4f28aff0b1a0a342598b2d0a7a2c3c257863d0f261e6c3ab87511c122cfca368b3b275e0d5ca308be889670a3407f8b3313ca163457f829909ae2cec3818b3f00de2c3c489861d163a12cca0c49138b1a4cdc9b883570f262c3439e8b1d259a13847e1478d83b24a0a146c0ff16662bfc4f2858d053224f41468b2d095e06dc31e87990f361d443d4878d167d0a3657f80ff05322cec59989e50b1a24f41468b0f09a6185c328891303b34c2c12981d8922727942c68635283a2b6c17d933706ae2c3458e8701097e5b5c6d3491189ae09440c3830322891e3659d85a90e3f0a7c5a6470389ae4dbc2d492cb0a2a525440592c885331e3414c8315062e042449242998e060a6438f8e6513f21e3653d878d0632042449e478d85321c0c38f8e652b0d1c7e3c695d90f1a55d418a80f515420d7c38f854290970c5c4b7478d81ea27945878a7b15fe0d7c9c8871f8eba1cac256856186be59c42b0429982c20a62289c5130b1258aa289c9c30b1e2ada14cd62901fe144c38f955b221e1e3418a941d05311e3655a8a85153629ec30f83170c7224943c9879b1dba1f1cb5a8751158a04041ab8e4d093612d4555946c8ee328bc524853d14391c7e28980ff2ab61c7cb1295990a7a57a238fcab5153614f455045138a2658a2189c35f0625144e6db85128e0703fcaad45138e0603fcaad871f2832144cb1284b927220d7c5758bee8e3f2a1454d8aa1095a282a381c0ff2ab645fc381962506be0c644b7470381fe556c8bf910f0a86144e3ad87990c720c54a0e4457873612e46ca42e786be150a14cc771167506e63c68388835f269c18b8b3283432cec0f58a5281ff03fc593884a81ff144c4258f41034206e407f81610c6a172417f829881ff212c2d685510e3e212c28981b90c6a06840d78803056605841ab8703006205a40f1830b046e5a94305851b166a04047b180ff098a0b4c87641a190961c7c0dc81af0c2a18d4b4988d51bce18140d084570cc5068638f884b11aa379cb4981b9035e058430a86350c0a0b9c17f81350341212e38f81b918951f7e09a8d448e3f144c26b81b90c2a4fe454b47038b5a0acc1bc881b12fe28a44be466781a21c7a2cecbe722d62fba289c1b92989115e09a82e785fe0b9a223c60b1c224e2a0dcc1af0642111c2d681b9035e200c985823d03c61542223c447064206ba223c339037206bc2238513021256a42ce93ac888f58fc0dcc1af064206e2173c60b1d6906e60dc8375035e0b9c9f0844685cf06e41ba93e103720d4c19c81af1f3a0acca9587dd006205aa15cd30b2a564d541734299a1e612b44f641b9853206e42d08b4a853306bc22b829902c206e40d782b90b4316b430a8f7e885b530459d42b98c7a1e4c3b7930b1e9224dc11b948f12390a660d796930572594414c860d1c761f740ec4299ad26594410b8298837306bc190842d093610d40d781b908af14acb5283c6837306bc21681b90c6a0acc985823726aa372c31891431226471c22b442d9b6e06bc190842c8b3f534459c442d835e10b42d68fc905664c2c9aa8dcb0c0a5a92216c59f0b4210b22cfc1af2d2645ec985442d8b3e02a40d78161085a4c2ca95823f00623e74b518518885b5a4c8bd842c8b4312e40d78161078e38f47a48b49126e)) (q (ReplayFast.packedGroup 6 0x3f4a337cff100e202e4461448da0f20fd405c848d0e361c6433787070cee22a483380e101c639ec7f88dc9079a363c77688c382aa331c83d847f00d522a683c827104da41c483288a91cf62adc83988c30746372255bce75098e2ab61818fd29187398c72148a9a0ca41e406f8dc920fe371c8fb9026891b41e4064841d079a39ec070824720cd01d683c907d07ea01d473d80df01c2419c0cf8dc900c23fc483c83f501921c5c8908155198e3f4c411907a833f091c83c4075a0f241f41fa80c900f601d47b88063033e123203ac0751fe11fe639082479b8a41fa03ac07b20f241f41fa807508d21fe40b18061000237240719067115241dc3338241049a091a454c0611b925ba41d28517126241fc32380f511851fe683c80c90e2e10741e89073074241ec1d181551b9101d683e819500f641e41fa80c900ea12363a98717083a0f241e68aac80eb02d468780611b92038c1d283a300ea41ec28b87f9115205447679623072612342438eed22a21f7cb764ab595423bb2556c3bf20ed2a860b681710997132c7e94247848e409c8b29064953b01ac7b84a9b998e053c23e8dfd1dd92a4e0358eec951f363c7764a859fe23724663814f0d663bb253dcce50ca129e671b857291f323e408589d494ef3ba46b982211de929ce347889f0fc2471c8ef44078a821cac2034a6f949643ca381c4a50e0529a63dc82f9113d299e74990e71bf243c441e803b07ea024a532d0e7267a437c3338e928ceb0d041e7874f0cea024241cc61b1072545a376c6ed14cd16f600f9704877716f41dd441f8baa107a52ec97f2e8129562078514949b07e46848a239446295251ed0cd03ed288e5118a4d2b1229e2519d6c90989288e5278a4d1571248e4918e6e873b00bc1ce88ea9417185485d4a09a74a0e846f1483b856620ec7cd4a038222587a2c7c58f152527862fb936a8ef31de407f49db88d611c47de49c7ad92198a4d7c1f503e600da4d5c2f50c560bfa4d3c0992105268e1df83ac932b0f2c6a9834125b52646137821f28291f060c5818701de5baa1f7c3ef0f822b9c0f38a8e931f0d24248497d897a24c24bdc37d274925e623f813c92ef2a74ab18b0492df0c3c0f58a08853307e414c4433900610ca4a3c957002e25064d18c56922739041d644ffa05e13fa244c6151225120e244848322a124e61e8913b0d11035606a826f2df924d603f938e926304f409f801d017245022b5d0c30ad63e2c2358f82924b59f467f89251b5605446ba492599fe35746b04921a0ba430c10f9094923312842528a2291ab02e415547d584ba0a9a24bc0b52d1a235415541478f6e125c3ea814702a635f41138d788fab1f546e882271bd5125e24b814702a6363248bc9f1025a28ca231d45d08c51fc63f8816b2afd244e2d5912e92233b346d481451eb91916315864491d301840338df291c71a4408c884f1f1d238615b9180911f41d41ff907c90ff008c044887d810e4cd44704877ad164d7a429c54f0f1239fa1b0c23d06c11f6e3ed881a90a30dd422385488b8f213c2e348258c2a182c29687de8ff703d44ab47df8c62213c3ef80368fb7085c374454f8b5a14bc0f9854e8f13182ca4487fa8dd318c43744521856e14820ffc61506a610e471f84b5256645440ff47718a92152c02f85c68a4718bc29147159606241a381d34d23d10ae619082b90c5e3efa37ecb3b03d62cec0f689c68ddb000c412824d1df11ba615b96a680d301a48be813a8caf1bf41e2436f896a0dbc329c11706ee4e2a192c325066d17ce5eb830f167917c6605835f1885166e6ce8e99215a091c8644561a6a2278229ecd9120ad148eaa780ed2cf510ce159843287df14dc1f7452188823d2a133c0870106099a04fc09f06e6039a21fc0c50ba10ef60438f9886df10fc43b43558dc2407427c42f9802e030a158d307062a144a04ec4dd013a51c20ddc1a709fd03060b4830a813312b4ae9401782c2005c04c836f0182005c474964b0181040e32f859b2b96321a04cc0c1002e0264050d309014213740c380ef0b5e59741f640998132042406040998182005c04c80a10b5e0ef49d640998182005c1b6849b0131005e05b81e10182005c24d81030376506415885ef0c721e4c3e382f92d690ac6899861f0ac22dfa0ddc01703762f7405b81e10dda147c29e41bb802e1f6c06041038dd202da00bc537016e07840bd81bb0c7a1e4c3ab8e690562040c6028241002e030201ac0352941040e05b81e1037618f43c982b10f8e1d5c1aa94170a86148429180490206044443f887d0ca50d5605b81e10c7a1e4c3ab8e690a790ac605b81e10be506ee0dd8537016e03040f0817b0c7a1e4c3e38101253609849418635018202dc29b817b09ae0becb4c825b067506ee05b81e1283a586459d417b83f202da0bac4a916f1030606181610181041e26a9468818317c406084d90c2e36cc8ba40c1885a1dc42f8842d0e2a45d42d7851f165a2c3c49e941d15b6214c42b91330c724cdc02587930f321e6c1ae87250e7a1c0c3a88b3f018216d42db8b2308563f2c3c48175020e05ec15893390cae0d5427281ba8ee30c5c4a9851f0c3e14dcb9191328e2b17c426a863522ea16bc328811d0f961c5238fc31712a51c5617d8cdc8e0716bc38f46eda266505c30f91b08be305842f883170b861ba60f0941d10a1) (q (ReplayFast.packedGroup 6 0x260028dc900020024776815120f649bc1d390731fa63bb40b791fd20fa0e9483c888f01b6141c02991b31cf500260028dc900021dda002c071029e05546638eed20f603b403a907d000a002423f897902765a2c29180c51fa64924b74907320ee131c3cf9078801300140388cc7001e00240d483068013003c038815520f601d40a78eed198e03b409d80091cf612d4af540099fa6223c83a817101da04ec2348008801f01c40aa907b00ea223c0a78eed198e068c1008e7b001e05b4a6f400fa0ea5a2c23480ed0013116c839925b0df619dc9299078800b0acc0028e7b00e2055483d807520fa06540a78eed198e03b406991ef0fae5b5c4bc8fd308d241d4447817100223f4c838803b00f641f403080010cea496c83b86fb239a19dc342808f04e2090483383df05510016306860900e2055483d807520fa06540a78eed198e03b406980611a1e015400281a903463f4c15996d712f2002425a811a8013223c83a846900fa41c402a808302da00240ed8037067a0e248e6868504e2419c128823e801341d483291b91cba004ca15400585662a12000c0b5017200243048ff1000239ec06f8dc9000a05b40a78a851dda01544714005800239ec0709067001e41f47f890790a0e0fd400287f90d4900160008e7b004a038483380df001e41f47f89079001202e40e0832d20e20b7c5424001801e41f47f890790a0e0fd4064807b000a107438c87170e3a19dc35180430382024400080450076058c8138dc92466419c14180948087010c7768ff101722a82021d079001e41f47f8850707ea0324021817900a641cc045961d0121022e83c80bb07920f349e1907680cf47ac948405387a25874929402581be331a007d637004a3fc4007907508f6122c83d814b1ee1003e007907301be39ec023907907a211a473086fb0cee0392012c00f20e641e46e4802520ea331c23e907b184e067c73d402588f6122c424400fa0f2003c1f990750742122c1d188491b91003e007907b074e37240458ff0801f0094007849b00121824307805307461252029c0090c12183c16f80f7091649c2012cff120e200946e4805300ce0e9c83d4067804a3724071906704e2067c73d807b08d2002483c80b9016a05440a58eed1ee2122c3599075109e019c19e81b8833f037c6e48ff1004b022c012400f9b9205547f8400980123fc2002c00520f20f241a1400980123724007802582aa41ea004c0b901be39ec7f8800902da05e40b884cb1dd9002606f8e7b20f2002483983d1001e41ec7f8850901c6419c06492530cfe1c841238424801300241d190748013037c73d800f20f6001483c802520e60c0483c83f31fe2037c73d800f20f602e44de871b0e32473433b8d8f1dda0394004838908d211bc54e40e581be39ec0cf8ff0804b3fc406f8e7b20f203241e88047137a1c6c38c91cd0de619dc45b802510e602447b884451dda05b489f400fa0f20324007907501ca39ec1dd80e320ce3fc41ee907307a2011c83f85db181a1c6433b819e87bb0e9c1ddc07500090d0e1e6907707a25b7c839430187920f34b6f9076833f032405c8d8f156a0242072c00501be01d2045c47d02923dc203acff115363722007c00520f20e8423d907320fe003c73d80df01c237243e79067253e176c33883010e8e41dcb74855302c21652007c0bb000a41fc1d0907308f641e406483d1001e419c0718dc900ea026c840808b2dd241dc9328d5281370fdc20f408ba0e641e41e880050192343c2b48db920ee0fc420e8501080901d67f887190cee19bc547400f81160a041d280e4800b41e483e80050a0e3fc2002d07d00ea41d40078e7b1fe201ec033907907ea03240ca800508321a1404d8dc901c6091c8334005800a41e41fa83dd1b92038c833827104da41c4832819f0e321c1c33b83bb20ee0d0c1e6874f15590eee83c80c907764dec813916504820c0c454809487770f241e883ba87bb001483c83f50192026c38d841d07920f341e8907707774094839409b80e241e405c91cd02aa331c0a7907b1dda03b403584691cc2004622d9072800b019c83c83f50192420404d906701c63fc46e4800520ee0d0c1e6841d00221c6c38c84010e0e0eea002d0810136419c0718dc91fe2019c83c80b907ba10243cb87170e8a0014663814f08d22a4a204c09b20ce3fc40718dc920f20fd406480bb0b7224e483984010e3610741e493c2880302e48e6840124ce11a47b8814f15250f767f8908100f641e420c85d520fd026e03d806720f209cc2ec84191fe1003e03a907500ce41f483c80e120ce3fc400790770102026c84082730bb2106204dd07d20ee02047f880e120ce019c83c809b20ca09b420c82478bb641fa04dd07701c2037c6e49079013647dc6e493e31bba409a04dd07907ea032405d866b0ce61be439092172446108a007c0e120ce41e41fa80c9001e19ac33986f90e42026c20e8b2f067a0f242049080801f0384833907907ea003c123409ba0f203848338b2f21020fd406484230ba6037c6e487850aa627f2007cff101be019c83c83f501921c6c38b91cd0136058c890800f198e3f4c1c484692d15026e070906701be372483c80bb04e6420404d83c1067a480c3c2409b81c2419c136906501be372483c809b07ba459483993e300ed01d683e8075091a457483b48a982e2) (ReplayFast.packedGroup 6 0x3d48c58001194e15642ab82c30a6e02146f98dd91bf60e5c8d486b70e92493c2e74085802a0114000918b0d9203d46538557058614dc2cb80d10ba6172485240758c62074448f9150802b015c0228001058600946fc8075002a3a4c06890a280af0094022804300a61ba4318861500ae25fc7d791a103ee213c8a8808905d9005603a80251bf20114364804300a600041618537039e47dc3ed8e9321a600ec721841b21f219ac33690b321be46ec371826f041200541b283c9134501d602280251bf2010c02986e90c6201d46f381ff264640240a78f1280eb01d401286310086185404281d303a24544044c481090e0ec2042c053008a1ba43648043010a07d44128fae810b011436480530fb6434c03a8001004a1f3c02181f72b52015c02d85cf1c7e3c4c87987cb13da4a6c22490ed08fe037c48e4075808a010c02986e90c625b141768faf056a08440fb864f00b628f446c87cb1e25014e0228001058600942348085010e01e4041808900463a4c6fc90a321be3f6c065827500a601d47cb90f3032e03ac1fe40d1a48a390a029c025008a1b240298001010e008c85182751bf2020c74980cb010a3f6c04490df00ca462c234807501be21fc23f848b21da43c4257819a80eb02fc02286c90ba1014e044802321be020c749830d079a439a022c043004a11a40e680450aa60e6c16e82c311d2014c0428087010602240118e931bf2428c86f90d71fb6032cb7d83f90dfe47348aa87691f2e0b8c86581991cb9014e30a80450a56010c0e682dd004a599c1cd8ca2808b1e0c021c043004a57848c580452d2614bc02982191721014e02195df06f25a4c49d80ff231623bc4bf8c0b195a5784653852f0c0a182c09a8053072e085c24c96df081e01d2029c0432bc23042022c93b01fe462c02289cb00861f8cb314045927603fc8c5831513c5010e8c5893b01fe298c02295e5127618548c580ff00a618b43c0852b0d920b1c1b480c9008650d401296a905d6183c298830a8193295c9e04045927603fc8c58d9d004a03242e480448193010c01282a72b52173c3e194352616086a022c0450192388c1159062819308c41168dc2808b43246f8822f207d010e8c5893b004a4a74b52852b042e03fc5318d9d0b921f0a012d18b008624ec07f8045004a014e0438083009a16b4134404d8046020c0439357034a20aa012c053009a0de41d383a30086462c30a834d01c60bec17f8163004a193c28c83392356263a026c0430aa2193c46c893b27c201348c580ff0a9a032488f818b12450326297852d01fe02ec071823f078201343e0811d113e235c3768a9880a7010c02980c90a9a579429782168193014c8d98045008624ec07f918b06f20e9c1a680e32e2e50d4064864f0676146414390af206e427c4878e828193152c7e489c1104a0862029d1b3008a010c49d80ff23161b240299141069a15342a893e10c9e236402782a91d9e28b44e589e3022245ec3764053994e02ec07185cb1d9e046c50d83a3077e3552022c0432bbe0de4029914080870144382804300a201146ff9140812b0a1421095ca808b010c022805381c64bda022c04300a601444bf8faf054a4bda021c05300a2450405a897f01a2152432788d91f5e459452e800b0d9202ec2e592332366462c30a816b01920ea428c8393077e00dc24187c1008605845a580448087367404a8043222503260b5805300a2450405a897f01a2152432788d91f5e459452e800b0d9202ec2e592332366462c1d284b92646062c0c78d9d012a039488940959b3a1a042cd8095019205c40db8a0c831f11a40b08103031e05842a4864f03161f2c793855d1de9063e87b91051d324324856824522c505ae0298051228202d44bf80d10a92193c46c8faf22ca297400586c90176172c919918b0c2a329c0b584b9123905ae0b083a90a320e4c1df868b006e120c02240d180a601448a080b512fe3ebc05d80b92466002c364918b07460dd440d83a7039e597406889fd068e067c653816129f21f84796816b0fc23cfc77e8f051da63bd475f818f0475067e8a089fd02364c2c17d40d1a31601448a080b500a60bfc1ba965d1036073c0e183a3017648cc8d9800b0d9227f41a3811b194e06e407a90091e263a4c99a90a324a242ca029c00b0d9201448c5861500a60e8c1d380d102c6067c0ed914105fa27f408d41db80a20e8c1d381630373030c653419f8c2a014402983a3074e058c8c58179a4663ac20b8c9b30b0a241a0b1c02b00623eb208dc0df0001040e84891130aba43f2072d0930ab243fa06fd183094d03460298547071503265748a46812b286c2c28c0680a7002c02986e900661b24028918b2366450405d880d078248cc005833b012346cc061808b994e00046aa8a1b040a2d7203acc2118e9014e019802b001601448c580530c6204d44278fd705e1014e8c582fa808b145c081404382c2329c55e8585135100962a8854b06f20d3405a897e800b0fcc1e88004802721e49264011823a0464079845e801f03b422d400994563a6a002c0d1117e0242000cff1000200146e480091ee2050c88f8eec801341fc00480051b9200440079078802300146e4800120f605443bb8eec801f036cb4584690346208c1d38ab120ea41cc83e888f1cc2141c8e6871b1b8a1e5c20e90670baa0f2c84086e520ed)))) (q (q (ReplayFast.packedGroup 6 0x14c2022c0450c5a462cb094681862a2aa453f8aa50b0a08ca311d4f70766149cb2e91290a9512ce79c8eaf02963b4a022c0450aa6465c34591b30436462c8c3860709664a6c2bd86808967465c2a991b30436011488f915f01760ce44fe9419080a12cc31192830d01188e02285530b5a00d41cf908712b6188c2ba44b384d612cc1314623a32e2dbc3168c570467081415786230a3a07ac9b587550ebe1b7435f86db059608cc0a2950a8d170114316919723161a2c2d68c6316de315c62f851d26d64c046ad468ba30e462c0228553232e4a0cb2d914d04361a2c5b68575182a313410284ab21291a2e2c2809516d208147fc8dd502aa425a340cc6316de30646288585040a12ac84b4147806a35ec1d940458aa6465c8c586810c9e086c3208045053e2b2434586a50302051a352c29f232e154c327821b0d1615e41fa93768d1746cc90a826a808b154c32086810c9e462c28880448c8302ec151906a8a23154c8a08021094501162a986810c9e136c2f682a30c920ccc8c59187232e086c26b86050c1218b428896930f8a01149888306808b21bc32081eb008914462a9918b0a211a06b9f8675a8b20422337d1411bb5190620f8d9f1ba20814541462daa962c722f4c26b00a238aa2dcd4552645166e18b88fa8b2f0c544dd4595862e25122b4c35f2be6113a2aec317131115368d98051156514ce2818315213114c60f38aa48a473f646db8d848a1b2aac18c8509933e2634283c4e313251326ac882cf09921cd2278cd891ef20e8c2ac8faa899740e48348223127d129e7788143029e3de46e887d7250102260448f5087bb0f742538fef045a3fe2253c223043e3ff21eecfe11fbe089c7f6438f96aa0fec5ba84a709960f744f8858116ee0e3c91f8c290936280c5bc44cb929213cc27884cb1852141c91f8b768a0f2d541af85430ebe1b6c28e8111058217e450244f38c26381a278c3dd0c260e3c25e8c2916d204449b387290f661d6c1738b5489970e3c1ee44a783d627c21c7c38f165a005c5be89f1248207ac5bb85811292185c5bc8e690eaa1dac76e88cd16f62d542d983cd16e1127eb358640892b12949f3448f96760584734448d958231fa243d50f1661033e95580dd019e355a241c36b0069119e07a863880230044233448191f2043408888f288f7181472b446f8e56584221fd11d087e2792224c3b7059d10fe9fe89fb087e532451f443f87f628ba0b1c01d02c510ee4bd8fc8884b0dd442940f79c4a00d206dc0f701b510862998f94883f01c447b441d893e2a8a204c29f0fb910066c58a8682ef12d40bb4005808e00121ecc3210f1a0ce41ec82a8873b14ac30a85ad253a02945a188eb05660e721fec03f1e8a26421fac24f0bd90f761878b46879b14949b6411b8e4a1cf408d4171a31605c449d43bb86d24e921b7c43906dd0ea617a938c87270c8413841d583aa29821c4c58b03d6150c9bc82c0804f044401393f482e30dc4a718170868f161c7524343840a0cf610d8000865b580c2ef40af9e4602bc754430d85fe10ea065c0cb263e4652180ce4912510bae7658b3c85bf1434b6842cf8bd254fa15ad2e101fd0aae2d28850850713546d94275adaa0ce2016c02d0036217a123c861228e030a122d1f305f5036e167813c81530c5c57e40a5ad12152a049c5d3048e091497b8275275a14046db85170986024c05480a5033e174c123824525ee09d49d685011b6e145c26180930556029607f8161083648cc8738df92146402487880db0f2e018403f83f5032a1c5c3a9893504ee000486590fb12d1024e2e982410542047404980ff02c21fdc9198a652b1e299a049c11d0482174c44f8f111e1a3c4c1fa80231bce007401980a522820f140cf8d691e1600ec1e6809284eb091428b84c304ea1f8c17f4275848a145c26193ad25ee36dc12380a90ba6047417d82ff066609d4001807b0506248a155c9b7158e0234605428381fe058420d92331da635cc79e8f331dfa3c640308277083109d644f80ff08364c2a138c2b31b95091613882450b4a09d414185a5018a069c0d692f72d5e578412783088507533c1389637048a4dcc40581a7087e57848b2830884eb58dc3ff427189e2091460884f30b4a1ffc2f680e305d5091635a85a50bca00941758244848f0dc4a718e2f02e224ea068c2c31bf23a4c85180d10001091605f85d084770c8c19c405385ee014a108c6151aed080654189cf137607b44f941ffaab2294455d81e7166507a65118cfa80a7014c00041db873618b427584b5265106e626d88d8834b2d7c20a8b88833f227c89b419b821a042c5664199818a02ec05f94310ffe0aaa0cbcb3b02c24cda0c7c05501de05f408c4189a32251b20b8d2f724661694a0395f706a2244a0b5cee71de608846b8411b88560622075d27d091d037e5c48b850b662e1a044cfc71b4101d603a808903f20bfc8244089aab229c2042c9d703d229b203ac2b115dd015e38a89a480a7037c6534045981e12ac6244015808a1b24021918b0c2a1ba4000805300ae005407a8e25194e156404480eb13c602147458075006e016c71f8003022228b2075c015008a00048c586c901ea329c2ac855700a6009431880430c2a08a46f98dfb072e01d43ed85cf132e40d41d94089808a1ba40218053002a38944d79164810b011401286c9002a) (ReplayFast.packedGroup 6 0xfec02389e4812f129c7fa4047945e011c3249197008a001c91f814d0852025ca3182af0e46086c4fa838b0e5e062423b8f790ab23ef20c4c045008e465c003923f029a025c15781110b2e11a4375891713de4c0c4fb414d8c4218944fa40978222518c39686db0582078418a872b085214dc2fd851b03925a4c5308097025a0624b9989ba812f0c5408894630e5a1b6c160869702ae0564069803f03e21a9c3368072808f053450e40078c920114234919706c608cc0a6800713a60abc50a80450c4a08d41958f5f008e298404b820106ae064c2be91870c4e285a0c9ca190a3e30dc2188a12812f096412089d3055e1fac3f68625142210a408896d30d261b7c398877f02b24634165847508ee034c0c9827b07fe469c34296fd1b62177a023c14d046a001c12c81c7008e382404b4259942a274c0fc89bf03da3daa04bc9d3023e5b3c5084047829a001c0e3823513a6008404b8a1102223aacb7585270765001e0038047012f3824a7c4047812e001c0e3814d046a465c0228469008e48fc8c386050c82096402d96eb00aa188a12cc92523660d3472a8fa7079e25d47d84097800e071c8cb804508d20534023923f012e0964b2e89250c820d3212cc4db1c1219d204bc007038e465c0228469029a011c04b8201a8ba4f2204bd23f023e025c49241c7829a48fc3d28031003a00cc42e923b0766025e3209140808f04f45648284800f05340228469232e2984003945f26225b5c09e813f12b25be449882750af6060c01980c509ae48ec72283c10b9a3a240238e130dce10ba023c14f1d7a3cdc7908f2b0f6a3cba003c23502da19248cb832b1ebe071c1998f8901b2096c0038f6b04ee46cc25982590d823df2003c32b232e192411a83331ebe3e2406c8007048205b48d192151ef23624259826f04c20802003c2411f1205b404b8e5504ee3dac8d18f7904de1e8414a8007008e00ec3668fa70d62082c2788fbc84ef39547c481e10f462bb4131425b846a096c53041c794c208d40e3825b83f23daca0c8fb5082a20620e3c339046a3d7c0b68241053a096c20f8f6b04ee277427f8d890966034c12f82531caa3df404781c70d5113fe1a6911f1c9a3aac0888a2484ef0ce414e8233046a011413b91b3069a447c72a8e4d1f4e4a6c1af83cf14420b3c6144277846a0ce420f8f6b053a096c1208f5f1f3e05b46c480d30966097c1298e551efa023c13b81c70cf912ce4928235029a4a0c92694f70a4e06047d38e55079e1dd47d8441f853a515490a825d124a4a0c991425b807245046c4803f00763dac12d8e548313136c26b89ef13d627c4271818910590e2e23483638f5e4c4406d8306850b00746d64235808a04b4119d19713f508063e88e54829b184c8ac88cd0f6644d2055c1f91d563b94051c12d04010116022954b147502363c785f5089d011691f804481130c5448540458146465c022918b011a022437281e100e21a9410283190b75028e8c5855c8113462c022868b231601148cb82350b2a08d48cb8045046616f410c811d0d2202348c58089009e447c8af8119017636dc078839f20d6172c27f9087062e256c1428984811308148cb8045046616f410c918b014602ac044814d1ba2052c6bc4235a3162c720a6c41f029a05547a84233a32e01148c580a3011a02ac1198989162e314c08581eb0d7d08ce8c58045046624bc0519197159e081404680ab124a01c4299821b0fd238ec58c8b150b020d8c11a828104c60c0c19c4363a32e2b3c35c87611ab62cea18cc5810d7508ce8cb80452316028c04680ab124a01c418c86b5021608144c394570b0224541198e3b13150c6635f81eb04362dac1028ec31de2052c75040aba6225b5c09e893100620864403898c811b461c302808d23165a94055408d808a0fec08e83630146462c8cb8511256604f41c58503011a262418c8aa6811b53fc085808d096616145f6408d8216000c259808d0b0a2aa21c5d18b232e1444959813d008a0fec08e85a507162492298c09309bd14468c386050b5a15241b481f507f64a743249197008a04748c5847b124a1ebc4dc447b8b5a18144988afb2466021c19c8faf060657321b1c36308f311ec8c34363a31601148cb83630f0e07e4a2a85af027a2494028947315f50d8e022836308f20d5608e804f06a911e68c58479232e0d8c03885330a6224c402284f90dc61a042d3903301c61442371c7e10d7d14ce5678b1714da580458a4479a32e462c1b180a30436011471d85af04d6457cb4d84f908f20c5c5678b1716023d345964479925e26144a28971131655b44c34363a32e462c051821b008a11e4a2f93112dae4ecc403892f128a26244c3897306c511e623c91490dc511e68c580ab808a14ca051d18b008a465c8d980ab0436028a055d1870c0a395c05596a508f2549a051d1b3231601148cb80a30dcb1e1c36bd455027a2492051d1b32316011436b80a30dc613e402a83548dc7011436cc11d1249028e8d991970c2604f409f801d006602e406280a3073e16bc97783aa8daf46cc02286d700b25cd42bc46d7a3660eca0cdc19b1286044449346bf9d823b940a58e9e8d6f37440a88da08d6b2b3c08589448d4b1654567455d962e01142ae468b8aba2c5a203c1eb06be0b0436b86d90eb6101a316c1dd09210116aa58045230e189c62e453183d6)) (q (ReplayFast.packedGroup 6 0x54cad841df8cbe15d20a9d197008a001c0978011046602ac234840513fa086c32f8575222a425411390c28157054c0ef80b52366079c71d8045025e0044119919708d224c40038641223e02ac0f8864f040216040c587e0840307c432780b502a619048cb8045025e004411991b303ce38ec2348931223e02ac33a87b883e302d432091410042011423484a283bf011409780110466465c23480b51262077c0968fbc83bf02d40ef81e78a9a07e20efc045025e004411980b52366001c8cb8e3b1506417a0d9c34d050904fe5968c29085204fc63b8bf703d604442b4413f8c4204fc5ba9463055e04b41028ac2827f4c143ae872b28c502d60238011016a04fc1d883b3068a149c49240b5816a04bc0088109027e1b6205ad29d016a04fe0228469232e04fc0628dda816b01140978011046602d40038469232e13d43f2816b10b6386a0b5c5750b0a258205ac0b502a7461c30294070b4a011423483691bfe128a0a3c13d15924aca05ac3b3016a0d141d840b58c92011c00883b3028e461c3049197000e0e0c00f8059043238ec3ee8578802302d41008010816b054c00884db232e461cad186090c0a189c1dc857b202a05ac8d9834d22be0d9c05a833926be086c42e830303bd05ae00895a30af6045426d901506ce004426d91870772189c302860902a604bc003804508d2465c6ed80bb22a6079c0ef857904a63b7415441538022136c0a9945d02d6117a0a9c011040200d4023805f247e07f40e681cf0386004426d861303f209040f09197008a11a44ac816d025e001c8c395a30c320ee42bd8e09248e09740a987d915161724080835708d20f140d981f10d3a42ac710906f229507c6234857512c2276c5f48941071227fc15780de8367256c6f641538022136c0fc805f247e461c70495a30af604041dc825d03fa07340f09197008a11a44ac812f000e01c490a83a3080a054c4ad856b044e3fdc7bd814b2129054e0978047000e465c04a8b2d071e321415782050d7900460a981b32366014491983fb1c561e1c00895a308c107460e881cf29ea45a20d9c15307660114234919703660fec36b41b38f0e11740b5c5472499054e0a9846302a609d4003804508d2465cb6b86910b7a05ac0d991b3223e457c02780bb002248fc1fd8215073e193c135838706aa0a2c7f2846b1fd506ce1fd804508d2465cb6b800704ea05ac74681f103d604bc4a081b3094a16320f8c5bd232e08520b5c12f008a11a48cb8b2d17d212947dd812d124e06dc80f41538c9207c4199837702a60a3408c41538632465c02381f103ce001c1bb9735008a09d491f812f124a11a498896d7100e054c283899e82a706cc0b584a502a65bc435b41f183e2465c0f341f183e20c6613a812f000e01142349197236624c41d1834d247e0fec32095a301c6086c1ee8339063a0d54135864f08c2040418c8363012a256c116856a86c704bc0038b2d03d631f218cc00707ba09d40978047008a465c1458319165a0e3ca8582af0da61b748c6435584ea04bc0238007008a465c162828b06322cb41c7812d1eda11ac7b343198a0a14f2162c819036e246a145c9211ed611c48284275808a11a409784f4846b066c3f08205025a3de47ba8f731c8e309c7bb412f8a32193c16292f5232e0114234828b126246cc03884d309ae0474b1d8047000e145c2709637069a4504010927703ba09d408e831903d60d5446b8235025d0d564958af325462b2a18cc11d0f72235c5ab896b25462f7a162c28b008a11a490a80b901762742145d63b008a11a4545851683e315e400341c784ea2a0c0e381f112350a1690a8e5084ef088cb714275a77a066c3f087b9040a0c62023d69b008d07c69519284808f011423484f50c26381c02341e7a47e086a023c045008e2cb40f3800708d2465c0f896d7023a16f43be900b06aa1294746891b150606dc76841f1808a011c59684a508d2465c0f8893117d2096e79b8fbb0286407a0f8c045008e2cb425281e7000e11a48cb825b09f207c212dc13d00624acc5f48215036507c608e8045165a1294234919717d222ac12d41e783ce1e9c26e84d9023a0114023836d165a12943e5943683cf0db46eb8044838f07ac48d8a83254625da023d69b03e2011c23c81f8808f48fc0f884f3038e011c022846904ea079c13b85a72a820a8cadd84a3081a00843374277a32e192410d8333008a0e1c2348f9d027e08cc772904b20563dac162819a83cf07c427981c7008e40cc022823303cd09d62d592f483cf001c13a81e712163c0c1168f3884eb3b9481d890b05161a3a06dd45f01b6184212dcd6f1b1208d6096819a83e3071c2d787a703e208d432491870906181472b83b30cd251541f08373006e38ac0e78259866621d211ac04508d2465c8d992330bd211ec8c341f18b5e01140f891b304d6038c1a68469230e189c55f91b307c907c62d784f3038e011c022846909ea4bd40038045232e461c31382350f7207c42c087e0846b189c003804508d2465c11a81eb043625040b54235808a3b94119c4a1094a30a20f8c4690f72066c8ef81eb0c4a0abc28f8e69062e1d544b986608393102c3c541c7808e13cc08e4193823a06268d987c0829b047499188cd2565011ea2e86e0800f27944828045000e011ca0c8918808f011400384db094a14645244007800e) (q (ReplayFast.packedGroup 6 0x1fc853412ba6920cba068c84d105216b4040807b00fe0c5c3e695091116237c1eb85a306ae1494068407990f601e43c981330122005c4648091002e04ac1208793026622f459d861502a62eac3e441538f261c3c040807b11824b043e49509111104ce3b7808100fe168c2fa873d00fa020426888b8825720bc18a885680f31e4c3b7887b00f24b1420b87930ede21ec03c92c50e7a01f40408827025622cc95c878d113504ae43d879300f21dbc962884680f31e4c46988e50e7a024403c807d010201fc8e388db10ae0c5441782b3261608f498b8789114a4ae445c41059cd24be496240918122041208cc1111851043e95c8896820b21ec075c30f10ad024604888ed016b130c0034091918e23b404880b5000e020426084bd11224ff41678862816b02d442b40d1a74a236a05ac08100fa4ae439f8727105902460038091097a229a048c83f0122224c18b87bf014f095c9414091800e126c309808100f60444a3187290e5a1c4c34b93fd062e219c3df812d230a381c0ab83d51105022e77f8f81028a379201bc8211221004601580110ac6197427581db02660cfc27d4011805600440538037002e022c1ba8eb1053e36742e482fb14dd00de05387e301160dd4053801106ee0d9c25a925f087202d406896270af6193c64f81610b861634257809104ce210ca2a80368123024487640d18b92029c008808b06ea497c015861708ba034417d8a4b21e6367493680b681a3029c008802b1d6102d625a8434814f00440458375005602d40538583002200ac17e808b096a497c222850108d2030c2298d9d0b92329c25887370e721be438d958f21c222bc86c83a321e643a46fd857d01ae0fc421140b58186121a053c08b06ea029c3d8802b06ee0d9c05a836f108608f447840b58022258c01580c2814f0044045837506ae497c01580a7061e2cb405a80c3166102d659f80c3194e2bf420a82eb0b81029e015808b06ea00441ab925f01862f4c65385f3171a2f245da85b30afa029a008c4b5005600447294091849e0962045c0b508b2022c02d84b528c2497c01584390d224f2c0768091077e18b2048ce5305fa12d42c8817728a6394c17e925f012102d625a954b011600ac17d972f0765022e01580eb1ca600ac0bb95a50c9e497c22c946101a24494134821d01d612d4348808b077e07741e08775016a1242045d1250b86022a075c0d108b212d414e911f07650346ad2864f28c2497c22c802b096a09ac94c847301721accaa582fb0b2102a6054896c81170bdc04540b581761dda01bd69503a200da015c02b0c2e0acc0d980b50c6210e471440b588b2518402d93650d8e12d421c90230d0d025601581b3056618c421c8617006a2bda015c1b3056618c421c8617016a00ac5848610805703aca3083670872194c01581150c62185c01b81d7087203ac329946106ce00ac08a8037016a046425a925f036605ac15986310c2e04149d18a6b072e0e8c1df935105fe595c41a85d1012a20440878a4b01a1025613296d91002292c04a93351489041608c816b056618c47d2925f01d6518421c865306ce00ac08a8037023206cc15986310c2e122c9a8830b02fa09a413185a9288a0a3a05ac0eb28c20d9c21c86530056045408280b5006d041608c8497077903ae01584b5087203ac22f9015025503ae01584b503660acc31884390c2e134c22e9365020a054c29a802106a203ac1a494be82a712d421c86870736456c1d5402b896a497c0d982b30c6210e430b962702a611649b2857b0c9e0ddc01582791db2069a08cc4b524be06cc15986310872185c08c93650392589c0a9857b0c9e069a0e4c6170c620acc21c811903664d9458486c706de4d449854119896a10e434381350566185c98c8e2d039204641b794df2a55046625a84390d0e04dc09a8563003602fc08c963909f50726b1384590c9e0ddc13c8036838f18c409a852106060bc20d9c37528c2005415993650a5e10e4108816b0c62085c7eb8270825704ac08c41a78a6a2bdc00f856082d712dc318918682a70d9c22c413f91ba00da015c02b096a04ac3188135097a12e40a9813f05fe25a407a8965113e3b1a015c135027e1104343802b0c2604ba015c135088204ac318813f092600ac00e8441006604d434380310fbe05ac25d82fe82d704d42208521034e18c4af7415387460e9c994413f827e010c09a8153074e12f40958031261608fc3f188a301ea4c1c18b8056827f007401881fd0066007401580310c2a04fa0a9c631088204d434387fc827f15142e3412f826a0adc0188631061904ae7e0811d06ea185c09a863108821a1c47040b587361082055c11d00461eec789409799ba1942023caaf18c9001e91f8006808b07348e140078156011409780110466465c23480b51262011c003815301c64f548af81b30256025c27a825b02d6258409f8205108104ae8cb8649008a001c0978011016a01c48d98469126208cc0558153066648cc9ea915f01c60d340d99141004204ac01c81c72dd20e7caf895a904821f2c0018f2f286e199a0e3c0b502a6038cad8412b89c2072492a81c7046a3cec12080031d563cbc7908f251e2e09fc0954153816a054c8a081df00420724a4541dfa32e02d40a99141003e08640108045000e04bc0088233242a02ac234892103ce48140ef41e7816a) (ReplayFast.packedGroup 6 0x4edc7cd40eb85fe005204cc29115e101f603e84670c36026401580fb013203ac71c843908ae04d430b8432820b07d41bf80fe813303d431e84ad161e540404c80f508ce186c31e8c39020a126ca0c83c6820b38bc07cd6ab016d01f607a807c81d7026401580f50c7a126c233861b123a10e430b856307361a1c2108163026e03ac05f84fa81d710e47c98fd12c45026607a80990c7901e603c841881af01e453e40c980f2049a059c07907cd02a603c80b2811701e4341406d80f21962026c079234d01060548d28802b14ac02694072de618bca32801505c60eba00ac52b009a152402094070c5e5bccaa380150faa0acc8b3938d01ea18541768213001601b402d818d163501b6143808a809b0da400a802306f2213c31786150a560134210804106fa4c5c2a39045072101361cc8015004618bc30a852b01ea0e84323804106fa0da41bc884f262e195440d806d0b7e0ba4aa781a9018e26bc2e68dff15dd010600a80230a56185431796932bca1e041b48a5700820e841d186551036084c53c4041802a008caf283690c2a14ac3c08a57109e5a942109010802b14ac30a80410192108400a9693271a57943c096a506d2013440d884f201a295a00ac52b002a032606483990a56035c1d094070b99035e06b80c906ea43b4323839b07321734073c0930cc5035e32380410192538c1df90df21ce15b41cd83950a56185431795e521a60ecc1e58051111a213c71940c9808218bca23806d21ce0e54295857329c60efc06b83a10746032206bd0df29c614acb7990d3286a0f2c99a938d1805032629585730c2a191c1d9837910fa032432a881a808301042958779002b5a7458d800b1bf2005415983750a5618543179317141e03e4b2c8f97028a3c4a020c01501ce16c4a718399072a15b400090e70a4614dc16190ed07420e948698df90782010406b90df132a0d041e5863d06ca1e6437a86f70cca46b433989df0bbd039e295877929c614dc31790f30ae6511c0058399072a37e487383f70a4643b41d096f321a650d41e08041266a1c2486f40d386be07ac20385f70bf21504a55844e81a32f2c8d28b9e819b2c8c0738c7501a201e459180cd16e60abc0738c75093612f426184c1188e31ac60e93d70c4a04b42148111230a5b4c396872b09d2139c34986df0e621b6cb08815702b20b2c8c684770582034c13d855b0cb5033659180e7019a31d2073cb23244e05840758c6d01ce532c0758c6d020a2fd460e85ad0c2a31c41878bb7175631ac254863d0f3219940858c470fc631cc20a88091cfa16c41638c6e82171e4c39286150b5a2eac9eb8c6a820b03ac63688bb106e10940088c6f18d6311c59587990cca039c5fa831713260aac6398f4318e103ae38594fd002e03ac3c9863d0c721b4473584a900563072075c7571cd231c2073d5092995034600394fc819b4ff4a7e40a9912a3372053d5ed023902768e29322801300240b284010afa329a04dc89f01ea29a202bd72f2366024419d829d069a4504010804f00ae193c2d7818b016e46cc1e28d550151015e8d9833b053a4504027801f069a029c06880910fc6090402b8f131d8e3b6c78380031e1a292c111853b252203341e8855300021bbc33f8f090e425af404d8f1480af46cc19d829d2282013c1a680a701a2024402b8a27013a3e845344057812202dc02b9049107a2bf40f58bfc80af02443f180b714964c1c2a9810b02222b84943801101ce0e94726805681cf13d44ab90471d22435487290d103d61bba068c0910fc629848d980d106760a7491980a7069a4504027930700460cdc0758edb1e0e000c786853b0baa0f4478a8a151016039ca3c8a4081d7042c08880eb016e241c5698a2c81d716bc513809d09010346068855304824024075829d067503ae8d98e93069a4504869804f1e26054494990ed0cf20e948e690e70d12435a068d1b304820cac06890091d260cec14e9141003a013c78981510286297c94990ed1f2e19ec8fe86a321ce070487840d181221f8c525833b014f0a74919834d27c102463f18643271a001c9fe860501220cec10d829d000203444be923322825a9402780a704463f8c7b281431db503469fe86430c52161c048938d0fc6034452c87e3271a4ff432186290122161c068821b000208a46bf85c91bf603ac2ea8df481d731640968b8281a3086c00085570b923662053ca6114a215f452c4091a7fa190c31485871f2e0cec804829d0122450402781431e2502469fe86430c52161c4b440818646059c11d8185030e2e7499f830880ff1604982407b92ae421c653407981d6024403c807f10ae024430f88710122186c46d807901ea18f404082b300f6234c256838511490206291809080ff18e40b0809080fb148c31e407b902e23940f5810480f321ec3c9876f00f201ec46587930e7a024403e8081014e01fc0688017021e22c2068d30b0642106c19c407f8f261cf43b7809100fe034400b407f80fa01fc45888c92af2221489685f526c5034604880a703c21dbc3ab92c5091e0c54b558826814f1dbc39e809100fa020405392c5116602dc95c95791135029e048807d010222c495c88972af2029c2e1407b8f261dbc38780d10fc60244095813300f6459407f407b8c2a16943288091025604cc0b0808100f63a542d283e1292104ce04881610102))))) (q (q (q (ReplayFast.packedGroup 6 0x52467540e58c9a185430986170c960474072412b8bfe1b0a081c615108a07e430981031a5a33ec0b08a228207184c17d407980f2040c422864b006217fc74e82970d85040e30982f70c2a07e40ff8cfa80f301e405fd0b711a9026e30a86130c2e33b404d8cd280f301e442296852d1a397c30a81f90c9a184c05f40798062185430980751d3a5114120855308d2184c30b839b05fe221c6b58cf31a4e34941f9916302920e346918ceb0df604d433b965d25263252018c0310c2a184c52580790062021a073c6150c262932043c6130b9236746a140839a9232fa03cc617006218540b085c91a8627b403c841b1a12020c04382f900fa1e4c3ab876f182e039c59d81eb03a9039e28e82370c9a192c2d985a3275e2cfc60483b506ae07b41f582511589021e64c85b31939020e0b085c91a86185404180871921020e0b0841b1a1208dc30b85c91a8627b4326864b05f201f43c987570ede06849d7973125760d5c60083b51c8a0faa03cc0310c2e05842e48d4313da0a0468b80791942185404180879342324a041c61713da058417c807d0f261e643ab86652e6230040438083065a2cfa043c1610b320be403e87930eae14fc0f093af06ae1dbc164964a810741b418b921880f3185403c85b3193a2cfc17c807d0f261d5c03f8a6080f3185464c8c7108562cec30d816105f2147403e87910cc20af489940318c2a211401880870106008c3348d091a2e33441258830806301e401881031cbe22b407394268207185c03c80e30eee211432686150c2607e408183a723665884152817b1446062c684809b19ad040e018807901c62272075ca2319ad00c603c864d0c2a184c30b864b006247748d980970f82026c6964031908a03ac8da80310bfa180c309824481d7184c09b82fb20c10396534809680f301e407240e7881a361a072c613108a193430a81f9017f353c44382ff07de33cc0a48155037e33ac694881908fa145203cc6130c2a21140fc80310ba617f430180bf01ca329c5118cb919ee33ec030833319e20bc467e815504f6341423e847f1a0e340403c85591a7503964228031017e18540fc80f51a12211430a81fe817f184c30a81f905f632fc67d80011446088400b9134806302fc3c186170436085c00f8031023e039465f82d7196a20cc65b40e581ce03d407240e7908a18543098a2319f6335c0a7814505ae339a072cd2d05ae228a05fd22f042d02f62a9834280f7081477a405389ae4e1200dc01b020500be8c5802f27fa014c0a380bc80a700542d2857f005e4bdc029807a817b00542d2857f005e4bdc03dd6512d261814204864280a74bdc01783fb002a48cc959932300a60ccc8804053802a16948b2857f060900be00a85a5005e38044e093a52bc20de40fb402f8b4a00bc9d2852b01d500be97b80152d0e533a00dc0e50aae15548424015a53a1f8c0498615002a006c073929d0c2a024c3f18015003600bc1ce902f0bd6103ca67402f8c2a024c3f1929d002a006c2d68405005e40bc3ff402f802a024c30a87e3253a039c00dc087003600bc4018053017a02fc27e4015a53a1f8c2d68615002a01ec40182b30ee214b4295812b135e462c097412b8086005203dc0150086005403d85ad07ea4df43f188f101cf0aec6f3407b83ea4a743f18615049e23c430786090c1a5bcc0298345093250b44ec405391e2183430488e710ea02f419440158b5a014c05296f30a964a741b4807b002a56cc40e88751bce210c07e9355262e5bba00ac217234646fc00a407b80f6014c04996c91b26185426f940e80f7014cb79807b01ce03ae313923f074215da073d6f30fc638c494e81e31c4e024c07380b9064e091c17b89c714662662073c7e301d60ca203dc0532de60da42d680a50a961f8c03d8e311bce210c0b483f5061501ee02996f306d25b246c985ad014a4a743f180930256039c969839f065202f4421815900f5039e02996c91b26056440180530256379c15985ad0a961854073861101fa281a073c5ad00a6152cb6480930fc6364c0a980e709be200c15996f306ae0f7c30a82e502ca05dc75b85e312c610440b083a107461f920bbd6911025059616a830304aa05944ce816b862e2fa2095d6f306d216b4052854b10ea093c97b40538b5a1834029830507ea1814029812b0c2a14ac305829b02d61f8c1a9893b02b2258a0b5c7e304e2030a095c60d00a60c1cb4a856480a71834b4a8053003a379a029c7e300a6024c0b58edd2a1214ac0a980bb0c1a5a5429685ad12fe05a418583f50aa20d5c2f285ed0b6238048b082510946060c24d84c502021144394876d02561ef40b8c0cd191232141e68bf88257442c095416b8fc6014c969809301761854a07852b0c0a1834305929d0b5a0a6c0b582ff061a59eca6f801d061645041fa8835036a401c3fd900882d7024c1fd817109bd014e306852b0c0a1854afa805280f71744b4a80b9064e091c10c807a80a714ac30685d12d2a18143f185ad0bce0a847009147048e590c029412b812604ac596416780fa25520b2c97308961cac3cd807d136d058e38f8ada82b314c4b9f4153ac822e7a099c4e3092904ae21f89d6824f1e24087c1f306c1042e30782ad272a119207dc62f002a04148f682b3064203ea082c8030b5a14ac1dd8105002a185452b8faf01fa18d4a9582fe81f7) (ReplayFast.packedGroup 6 0x349469187f50002002c67d853b02c2326a01cc6170239007600e801f801e356200ec01d001e01142a9803f00b2007c65e8d151a1a5ca435691bb0cd6003c30a8617251e01cc67c8039007a515408f8cda803f016401f80450aa6007400786150c9601e40fc9455048242e400f81c300be5ca40338d1104de30ac35891bb0d9a19ac14a832b00c1019e00797290c9618540fc90b90386007c120945514c2154c32686170bb6019c195807500e600f408f8a7a80eb19ac33891bb0d9e30ac14a826d1a15019e309864b001e18540fc90b90386007ca2a855300c219ac8dd8c2b05fe0002030c61700e600f408f8c9480bf01640408a6080b3007402f806100b1017e007801d00cd00fe00e800f007e017c033cd0d0106348202fc03f003a017c030c231044a344a02fc03f003a016665d8083198900fe01f91f7039e4a8402f805b007218540fc8241003a003c5308059019e02040308d11199e09bc03980cb0ce21b3ca0f40618bb634c403b866d0cee4a446684059801e347465e8ccb1a36019c03b403f808a154c00e800f0c2a17fc2fe86130c2e192c03a8a6100f2347465e8cf91a1a00fc0e2857700c23484120826b0256371c10683950cd6162429d91bb15c228e468d820b00b20e8405883831a3e0f2424e93c680f3007403a8a6100f2020666185db198901e600e807514c201e468885db1a2501e6022801d00ea298403c803f0aa63d1461640799a06176c684407580ea01e465c822519ed01e6115812880eb003c65e8cf904423432030c0450aa6007400785ff0bfa15cc2bb857914c2018403a85db19863444681972904fa30b203ac6130c2a298403a800f0c9a192c67c8a2302f61624a6b83e3012e0e8468f40618c2a0182022c01d0c2a184c5258cc51a26184c30a8a4b1a76003c690822514c217642e48d42803b003c30a86130c96080c0228a4b26aa33146908d3b003a01e468482650456288c4e489c51386176441c4079801e185432581cd00f1007630a824103f20072022c09b008a021c30a81f900c307fc6844045813e026c30a856d198a34ec6a180610bb229841158d2d1a1202e402291bf010234c46688d2f014e33b2043c09b198a026c0438d34814f0f440ce80d6810f027c04d8553001e192c69d83ad017209ac6848b37007e021c69c922b242d027e04d800f1a41026e04d8613001e0bec8f882fe8137003c68c85530136027c2eb85db1a7a15b469983ad014e02e602f8d66814f08c400797290c2a184c3258d03007e1e7469b8b37199e09ac12685131445027e04d823114c1026e66185db001e193430a864b14c208b465c81cd1ace01140fc805f07da32c485c8cc12dde0f4407a8158812f185430986171496293c512839b1469021e11588548107003c11482271979020600786150c96073416b96ef00f342e40fc4031945a0d7c50d401d9a2e0924684400fae5601e400781611a59003e0408079001e184c01885fd0c060bfc17d833301ea33d400e82f1243e026c41d401d80621934325813b00d6007453d9161029e3312040c61700f2184c018864d0c9602fc04182fb01ea33d4040811d14f6051c0d181ab19de35040b785150a11020605f864d0101020e696833701ea06b407293ad020501e603c86130c9a185430b8083108a07e409b8a23010e32e491881930f82227c66b408799e2184c17d864d0c2e053c04b8cd7034604c4053408380f2021c05f800f0552027c02b83370352020a04fc617017e00c432683330172027c040811c813f1854309861715c24c1c08880310c9a3354669814b1066338c9189141069a1f04262819f013e337c67083d102b102e630982fb0bfa0b5c7cd40878c26193430b864b19ea34b40a282fb19da068c09895ed023a227c53d40798c26003c30a807914462114063809b1496021a04dc00f006219343098617073255a452a8a9480f3184c018864d0c2e0e0403c88450c26003c018864d0c2a185c32580c701720644a2a921526465a6409d809b113e04d205cc0310c9a185430986171a12341452584c507322954ab44079801e184c018864d0c2a185c0fc82a91a9e20141c08d8714aa1314682400f8c2600c432686150c2e02e405d80e301c20e040b282a3053a01e40078a2319e232e404b814f00d6335a007c6130c9a185432580b707da0ac4326864b198a33d469f814f029229ec0078cec82ef03d417d416581c602e4018861305fe33cc443814f010601ac64a4103866e06b40818d2a82b31854309877282071854309894680f31854334886d03f100c603c812b0061025e30a8617029e052466985b919d1020e0418cea80f3040c04b82d700f233d40a3cced028b19343258149028633148af8a7a80f3040c04b82d70c2a184c07a8079108a07e45118cf119d205240a18cb922be335a03cc6130206025c07a82d7006218542ff839b2bc6509c207807903f2207c5118cf1197205246744079804601e4301902f10d9025e018810300f2193430a85ff0c26185c3258d2d01ea04dc422829d260e2b841cd95e30222025c08e94f7064a1a3418f8193150104de30a861303f207a209accb302923352081c13502063e7430982fb103e04da09ac0310bfe04d49ea86c2826b04d4062861305f604de65f8cf30c9a192c0a78149012e1acc675413580f20a74b95861305f632fc19b8cf324e6)) (q (ReplayFast.packedGroup 6 0x1e4c39e806d023601dc618406d802e31f45ff808b00d9023600b803118fa033464e8c9900fa1e4c39e952b028e057461895cf02362ffa037c0172ab501b60b28c568093012426b80b101720a62024c16d002e0424120806f01720234061832b1c1203345c088d119322ffc618861f095210ac31d87930e4a1cf47e591e523ea573c074804906b213940af869b0d3e01b418d852925ad023608480b901f2020e00b960880df04243f180170d5d012e03b85c2805758a4037804b002a29840b08241005628bc4f288150952241431e95090f321e6c50e830f0cca1d44026406f8096005453081610056140403b801100de10bc51b81fb019901be025801514c205842d6802b2d7e01dc00885230c7a1e643328a1d082a39f452c404b802e2942015c8691212005c5288a490056024c88e8031008100ae4f28317062a273406189090062292200bc2f901ea01f43c9875702b2005c2e181e11cd25304247401785f201f43c9875701ea012c08984db0106005c24787c7020201bc130818a802f00ac30781e10c0e056409582f901ea033400b863502de54141db82ff21bd020e941804a80df00ac025843909b60be403e87930e7a1d5c07a80cd084e39a42a1848f06ae1f1c18781010e0205bc5d68bbd09c6020a015c2f9011a01f43c9875701ea012c0ac81310b8605ac08b811500564f241ab93af280601ba015c08d016e00ac0f5910a8057012c089802b02b204c42e1816b022a116c03e87930e7a005c59d8e7f165a56fc066416b816e012c0ac81310b86023403e87930eae03d49c58357275e25bc59d413183c202de07a807d0f261d5c2a18357009639a4046848f0f8e3d1c4af408d82b202dcb55811280df2cec18781311799005e0378171002d01be0ac951c80970be40ac804b011a05acb30806e82d701f43c9875701ea1e3c2f7816a811b012c03e87930e4a1d5c07a8171011a0d7c3c782e70bde0afc0cb417182b202dc0ac80f500fa1e4c3ab81e11cd230120b7c159016d01be02580f502b201bc5c7416b80fa1e4c07a835f0626065a025c04b02b22f9a025c0cd056601f43c9876f0e7a1d5c07a8113048205ac4508c3d0a3e4ebc1db936300960d6c11b8239061610dcad0416b80fa1e4c3ab80f51cd230f20acc113019e01dc0ac803d022505663e5815905f201f43c980f50f8e07ac5c9815905f201f43c980f50f8e07ac81882f900fa1e4c3928fcb0199046e254811a82b30be408985af02b21354030415980fa2cec08980f50f261d5c9d78357091e07843b7851f05922cb403b8b0f00fa1e4c39280cd0f963f2a089c16b082e05ac54b8159002e01f43c980f50a6e05ec59d86fd0f8e55e4094811282d72a5c00b807d0f261d5c07a816a82b32a5c00b807d0f261d5c07a815902d755647344159952e005c020893681b3279c0b84031840e135c01891b31b6a4a6c28c804f151900c601880b50676036417d4031a832135c030825f030e03340ae929b1b6a097414f80b5007a126c25c84bf10ee02dc64f845b02b2233c0188a9e82b32b8452d87ad15c900c60f080b7193e5cb40f58030829b04349c984a12a89036626b81d900c102a625e8006811711a40b08b8111a22ffc30f84af0c6e1e4c3cc879b0e4a1cf4332875110123ffca3687a9134216d42db84e1032a03642b1808b015230c434c86f109de463c73695ce828f2ccc222814702b200ac0a693fd2a25059606689412e0d05660ac93fd0d5d05660158c7d029b327c62b8bff0a46187420a894122e1051e8a48c30828b32746558c41028a3d04a464145900610941fd8077024e06cc985952b046e05740668575028a301c6ce84ce828b01f43c9873d140104ee2d682b303e608f4ad5930b1451049e40182b3024e4c5a09bd12717590136a3688091ffe100c139804c826b58ec62e40098012053206dc00901b504c600484328257002432b4069801201a2094c0090f65041e00487f282070024a1740eb80120b6a073c0090add0396004921281bb002416c40d780125bfa067c0091199032e0049658818f00245d540bf801257d205cc0092c2d02c6004940e814f00249e0409f80124a3204dc0090695025e0048610810f18946af40838e821332040c0091c0d01e617d90f080ef4524083917280eb0444033c44d1ec10186004865080bf05ac284404da8da1ea4007819500990166214846f28c50116ac682f480830c84084833706720acc985952b0fba39140b483d92c9100fe0e792b30fe100f600482828073169449d94e306e20dac1bd86aa803f16b400eca09000d003e06e81bd0a1d002600e86150c96002402881f92542073c57d400980120074007864d0c2a184c325801f074e17b48d9826b07da039c5118cc902b1007e00f8039112a11a408080090c26185c44f8663003a46cc94d40398012007400786150c26192c6828a23236609aa00fc01d0c9a185c0c9864b001e007c13580090c2a184c07540098c2e002401e87ca80130024326864b007a00e453d861302ed00f630b801d0c9a062200fd1b30039002600e800f1a32007c6968009074a356469385db1a5a003c68c801d0c2a17fc2fe8613149629842bb822d001633ea004cd291a5a007400786150c26185c300866308d20104b7580ed0d0e3564004401f9a5a003c68c8d27003e140400e86150c26176c44c83a5074e) (q (ReplayFast.packedGroup 6 0x20a021ce0d098e3852020d0192026131c7e64015810600540204017862a010a00ac0152c5a005a021c01500e9010600a8108807310c40994015802a00c4049401581660334025808100be03fc00a80170072147c1db804300ce54ac024802b055e011c0088041011610ac1e987110eb21c9c7398fce808f036402980471dd5012e066815d0102017c00a801700720edc07f804b002201044d387ac8097012c06c8053094a1d2a021c30f0055005604980cd1e8200c4a8480150072010c07c835700ee0194242810500dd019601c8065011901de00a80c300ed03e630296f280ef0c8440181e2808703e42a9807706420304b55804280ef005401c950900cb017c03280770ec6012207cc031002a542404680f901f6041602f80ff80ca105402540fb8062542401c85ad274a12141ab806f80be0edc1e9870d0e7601bc02580410ef6014a07cc5ad2d563f2203cc07921b500861cf92490066008443240f59f22050c8014079a1ca131c7ea406f80de446c03c40e98982001a06cc04b09c6014a00fd3fd003d030e087813a818320ec3f740b983f21f1453b82c5016f358c1148ed481671f8c04940998576030204ac5c50bc9024e015830f00cd00fe18b803e802f005c64f4047802e011a046c017194d022e00b85f08107005c491407d802e164a03cc01718c101de00b8a6280eb005c563406f802e322a033c01717b5019600b8cae80bf005c6054053802e3192025c017191d012600b8b8a8083005c621403f802e26da01cc017195900ae5a080178072012400b8065036603ea00bc0490072005c26d80412e66042200bc06500fa1e6c3a887930ede00e42228053008201240158017261600fc04a85ad0fc60514291804b23ee019c04580d900be51b2033c4d92d2d00fe032803900a60124159930b2a560c8415c93b729be0bc4302803f0569019601c8053008201240b0802b0c6a0dd403b80ff03c2019404987e30022019c31981670f261b540378317136226b404189b480df136c08596950a9e111c3c4809680cb012401c807701fe01040b08635106e01d4032850d09ea01e2032c041009200e441b8108807301040378c29009200e404985ad02c20194291863d0f261c9406394d50895019601c804900ca1214049406f811a0124020805300ca00e4049806f0b5a3f240f087e3013254a45159017188102662d68161090a538c9d2852306ae18f43c9870f0e4a167420a83d301990236024804100ca00e40498161165a2c3c254863d0f261c942d68485274a220458e406f82c2541c31c87930e4a30f403780cc80eb0b740e686c880cf05840b387990cca2cb459f8b3b016e02cc57c40398072012404c950901fe07840b08041002a059c3c986d5011a01940158075167602e4a85817500cd02e60208065011a012401c80150132542407f81e1005601d40888b3a80eb05840b387990eca1e4c05c8b3f018612a403a40c788560332061cc8122f23e8c5bd40b98172321456e8b7e8173059c3cc8665016612a40b3879300ea2ce2059cadd034a39f204cc04900720054032802b085a53b42cf808395ba058a01cc065008200ac08480392b8e247449b8f4901062c8201cc041021201242d2803909be0182046c041011a04245a4408d82c201040b387990cca1d946148065009200ac00a89ed16ce0234a848099101230ec7d18c3481332f847d18be2811b00ac0328b6713da05840b387990eca51fc7d1951e80cb0104029804902c200ac00b8635058601f43cc879b0cca1a5404c808d26160c8411b80c30b924d5405c811d14e630a44f68f1b1dee01948b981450bbe17742578225082602cc0ad40c3820a0cd205cc05326160accb4a83212a56023404c804100924d5405c87790c0a3b8205cc635046e29cc08e807d0f2607840e7917303ea02e40e38a0a8173058420e852300ce2c72046c0410132014c0468048816f580c404408d80fa1e4c3b7873d02120acc985952b2d2a542408280cd047a05740b480ff03ea282c04680d88133014c3f18093808245ca046d1e928b6317a029c0530082012400a8c4a80a70104024802b00a60234a6285ad2506030c03e87990cca05840498b3b020a02641964093aa12030c1878105173e0334061807d0f261dbc392882d01b10236a888b3e80a7312c020c04109120122020c049012600ac066804100a6023405b8b3f15b62cec42c8add073a2ce205bc0490126030c018802b062e26d43e989b112a62b741ce89ac811b030c018843d011a212c57f408d82c2148c39986370f261dbc39e8725018600c41958093016e0c5c4da898100de023205bcb3b127a2c3c188918e80a7012402080cd012600ac03e87930ede014c07d808b016e2cfc59d92bd167102de066807d0f261dbc39e830f011a2f64655899b2af644b2046c317011a00c45e892bd17a902364d892bd1359022e03e87930ede30146048c011d92523c148823726162e3a029c04901fe01040fa81f300a618c402494c5020a085c1c94053809206cc31a803100a60acc082812f14150106024809322ea022c0208a968117012407f8635018605e48ba804901fe031c2a3941909724eb41d69637081606ec27640838b66163a037c5ad090a4e9429194f080db049c0a940498092005c0d7404981060124015801719323274037803118fa03340468b812b2e) (ReplayFast.packedGroup 6 0x304c3b18c5c809b005c007805f00ae30a400380010062007c8ac82f316a2105424d80cd01522d8cad38b608063005c007805f00020bcc0338a31002e019c157803100be007c0078057185202dc4b380cd0152395c4b8851b099100c6007805f16920f2402b805f0b42007e00b808d003e003c02f8057185200041798067009a0204018831712860abc06684c90a3e51fa026c00f00be30c200fc00f00be2f9c00b801f0152003c02f8c188063003c02f972700cd007e007805f1862003c02f80571852105400f858b00ce07ac234803120b2017c2dc8f330286406a018c017003e162c03381eb00020bcc82c9455027a3eda00fc00f00be28ba007c0670222005c033800709360c5c010800f0b5a013402c80cf019a10ac018918f0e521c8c39687250eda199436d874d003e0074031946d09c601d40548c5c80eb005c2d685d300020bcc2c2808501be2022031c5ad0ba6018c00b800105e6019c5bb8c7f2a160edc0f096a5091a567a031c01700020bcc04292bd16f1007e00b80070936463c39686db0e4610ac2d6800105e6018c5aa801f010a2fda031c0170856019c41687230e5a1c9436d874d0152005c39785ad0ba60004179800709360074031808516a6138c0d2850a80c73174a9f8b58803b005c00082f30039016600b85ad00020bcc00380590152282400b800105e6019c4a68c5d055e021ca314059802e000402f811d253a174c17985530b0a086403d894f0b66172479f404d802e019c026806300b201d4066801f120620b4215890116221c8a03ac0170b5a019c06780cd105a10ac00f87230e5a01d450b4063802e16b4003849b00c600c4066842b231e007c391872d148601d636d808480c701d40004059809a105406685ad00ce20b421587290e461cb438986db2a1602140f08551164e0d5c1e98a52809b005c00082f300ce23d401880cf019a007c4f889e913ee20b454489f4801f005c010806700020bcc003849b018e53740488031019e024c0078983002e033c03380070936537452880a90e5a1b6ca85804d082a2872026c03100ce46f402c851f1489003e00b8021012200c40678067000e126c06394dd01261c943a68a510e52199418a800f002e02a4063800105e627ec00b8067000e126ca6e872d0db6542c29c80591475003e00b80a900020bcc00380670936017c1958f330bba1784b6b94f70b7209cc7db852720b2018c48b90f503de079402696dd001e0d7406489e88127005c394875b000e019c24d80530126028c0548c57010f005c39686db00ce0b0434b87230dba001c24d80868147005c00082f31701024e00b800105e6019c1578b808123005c03380070936031ca6e87290eb60c5c00082f301220abc47a80531295024600b8067000e126c06394dd0e5a1b6c34b87230dba0b0405480170002017c08e8067062e001c179863f0122024c47a88ff00b204b429c851b01b63aba049c01700020bcc033800709364eac4a58087825a56040434091802e019c18b8007093623ec9d58986810b019ca85954d2aa5015e05a80168043005c05a810913f2019a000c01727fa012c042805f00021f8424080bd0335000600b80b308d2021402f811d0096019c02b809301b2000405580911e26307c2ac85571e123c54902840d006603dc09e8edb0042028c7524093a7fa005a02bc01700ae4ff40744057802e021402f811d01863c2400380b5016611a409284711e2210147638289074e485402b8093058a3b6a074c08500be04740598469068d0366025821a8187005c003804b010a017c08e83a51ad24ff47898229067902ce00b805f0186023450f93fd0165030e033811100ce0c5c00b804b01523174061808500be047406c898b005e261c2c08f1281b3005c05480850096317402f80c3023a161478940c3802e021403380a90b3502de18b80668167012c02f8c5d017a2d82049c0171c9e190a042c0170122005c05a81088103005c05a808080cf02140338afe810b005c0498085005e2cca042c0171676021405a8b2d000e126c59f84152b4e0332049c05f161e005c04280b5165a001c24d950d0e461cbc04980adaa7e0332049c01727fa2b6a042c08d1639019e00b80b50102005c046805f00ce04740428b33005e4ff472b893b0a36514c59d8093160224bc58c8c5d13ae2b3c086858500f5024e00b80b5165a017c049892d160e27545858acd036e16141028ff8812724f400b80b5165a001c24d81b713ca4e4c0a6872915ae2b643b286210b0a16cc059855e810b005c05a8b2d00ce023402f94e327fa2c545828933015a2b52033c01700ce017c05a948527fa2cb408e8b49127a14dc0fc808d036e043404980851d81024e0db814d15b5019e59f805f023a024c03389e50b162b8c49e40b3821a06dc9c9872d23261a5c238815680cf005c05a8b2d011a0bcc03389d711e6273c056c1b70299019e00b80b5165a24f408680668127017c587408d8152005a045d01b1c2e05247db4079878201e2041c119165901de3b38749237619cc10580ad00e501d600b80070c7e54ec47e406f94ee09dc05b406780be04742c581b71da501963e5805f81d2005a029c9e12755012e9c68016807f1e5457d402ba47e005e0158017007d012607e8442808f15c462e40159d1e3f540b98f0c8023004402396550029011eb2a80110372)))) (q (q (ReplayFast.packedGroup 6 0x16e482c802d209a0eb494f866b2376083c2a98557240a416a016c001050200b42934033802e009425e94f7044a18ac101828100e200bc530803320b2231449d85d720b600d402e84550742213c04b904f277e03541fc9052806b0eb4af292048067005c25e94f70c560a04038932301da03cc07880cb262e15141d6808b240a175c75c81491f71009600b862b00e200942dc93230272032a00cc0090032005c00084c10022009490483fc804b41540aa8fe68033005c00084c107f601c400680111fba19a401a81d3135600641d94009802e003400484c107f60094b87908d02aa3fca016c6c507b500260048025800e08c4115905880130a0400680250b72005c02d801100e2462c1d983ad0c7e53dc08e95d5023e00243be80ed019603bc1df97330a560604066927700824ddc0a493551eed009600b800d004a00441408071005a424401180f7006600bc8c5854514c2175c84980371036032c04f863f076100de00081f307b500ce02d8fdd03f251541c181cf273e0482012c28104620094848802d802e0734b8785450f06189c065802d10350096848970f23a616b49d282e0801b005c799800d004a00bc00380371ada08bc0194037802e00040068f33004a001c0378f012d0a46d4017802301c6487c7778223006707e477140258002003479982a71e0201bc1ed400d8002005c019963b007e019c02884691e66001c0378f01001a235427e8f31004a0332019c001007e3ccc003806f1e02235400b80010066019c02884690022011427e40338002019c02884691e660044003806900de3cd4780800d11aa00dc0198f230aaa32942c58c9680670e7c01980eb028100de79880511d5202bc2368f2f074a00da034c5cf00cf0004799921b1e0201bc003403f8002005c0288469002200bc2d485ed0bca00fc062809500ce06642068f311e4611ac797863f00d100fe00b8f3307d200fca9d84c30a2e1824817403f807e033400b8007005e01442348f3309ea3cc42718c7d0b02011a01fc0171e660fa402884692c7601d4067803f019a0f0cb4581ab1e523aec2638f3080eb00044b28ecc807f005cb1d85a90bca17b400380511e6601d4777822304523b8c01f8d6c80eb11a466684f5015d019e00080510d4216a40cc85e5081a02ba028c01723163ccc033806f1e02003403a80510b02315a03ac001175a3b340df8c5080df089c118822d1dde35b40058ee280cf005c8c58001026d014600b84bb02690096271800718fa162c646400d802e00bc0008017004a14ac31385530a6e3ccc00882a70b5a5a9421d83bb014a00340c88d6d1df61eac0288eef237e21d2028c229039601dc03e4025802e000401280112436462c6ed863f2c863b3441087af0181009600080e3054e486c1a685ad004a5bcc2a8860d0c0a014405f94a880cb0004a804063897a005a02fc0170956462c5804059a316005a02bc2272051003600b824f001a00bca1d400d80020032024c049212208bc1168dcf009b457c26540498446088410f8e1722be4302018d53b002d009eac68016802b000417a8011802e00446fa812300610046801801521c6052c0a88f911e1a03b48ed80112dd5005600b802723660e9c26084bd002a03d4786804f2dd653dc08e914101de4d7c05d919b080a01e40664015802e000425e84c1004e46cc80191db2d163c340c18015010606fc18040398246005a018d003002e01c40aa814f218e438c78684bd2dad009e00b84c3002e4e248718645004e3c34b6b8f910296400a013c151200500860df8da8803f0004a62401d802e0004260849e801f000454b400780024472002d241002d000e17a80018072005c026800500ce000400180070936009a002c017005e1f8c0184001802e0004179801f001e019c18b890d0fc62542001c003009a0a7c0104003802e001c00e83a500020bcc4be91b30152017c00f811d001e1f2c0268003005e40cc3f181ff03f23a7c7718edf2ad6001201cc05f003e52ec033401d803a005c00080390c1e0bccb7780a900be086c185834f009100e600b800700020bcc31f80a6803b00e400e804d803e003ca638066803b005c02f80b5003e047400e8067005e0a7c04480b88073017c00f811d003a01943db4031803e0e1c033401f802e02d400b801f019e29d40078292803f007c00b800f00020bcc5c480390e5a1b6c018801d001e019c02f82af009a30a4041840700b231e2026c01700721cb436d87230e5e003c02f8057009a016600b801d001e001c00082f300ce0444a8581e105265ccc9f096a5164e0e9c306821b00de15e40bf8333060d015e00b801d00ce00e41578031001e01640888407010e015a02cc01700721c8c397800f00be013605480ad182900e601c804c80af02a462a404d802e003c00082f300ce017c5b2811126ce02a45b64039802e00c406680a900be003c01c8c29189a020c9b34039801e019c02f882d1876112460a4031802e017c0078067003e2f94088803926ce00c201cc01700ce003c00082f316b60abc02f8be502220074043803181522fb200fc7e3021100760078a61003a1f8c8e7401d801e29843f18109002e019c0078a61005e001c24d87e3239e0c5408389c2801f003c02f8a2f0062007c8ac800f00be2f9c00b8031003e015c08485ad003a0334026800f00be30a420a80390152) (q (ReplayFast.packedGroup 5 0x1c00e8005001a00240058011000a0034004800b0b7201246dd4011a2be16e4008804920b10046265804900ad00160068011000a013c4078013023a000ca7b95d505a221aa009c07d002900160068009002601f4002821a8027002c00c802f00b601cc008802f00e25c3c6dd82cd04260474a7b802100520094070807b031e06040094029ad7a039422a83ac804b01c4012864f02fe033426e85e500b2366c27a804300f20f02012c01105a20b3470b970f1b76009470183ad0a7600a2010c819004201da014c0cf016201841df807500521b2c5fd402fabaa085a000c00100d9005e017801681030004068407d916a005a009c013002d01ee0008e9c80f3000490d407780020fba03ac0012e1901ce00b80012c8501c6b1d801680df00043a1406b8002527a034c649002d019e8c3801680bb18ac00b405b8c4e005a02ac4c1002d01460008b8e809b00044ae404780022eb2022c001173d01060008af0807f00045e7403b80022a4201bc001169d00d60008bd8806700045e5402d80022f52011c00117a1006e0008bc08033002cb878dbb1bd208b470b400b802e0fec00c801b00b607348e9800b0b5a385c1c880f301e21e0c98b91a28037000400b802f0036385c6dd822d1bd20a9c94e8b27042d006e00880012dd60bd4aea80f301e240b200cc019009240a482c8dbb044e013200cc01700020fec0178019054e4accb75802c8033000400b85ad005e0064008918b07f61bac011802d223e47744d594f7019a02ec21d84f70b960e7c00d8047217e4444113908e805b385c6e782271bd1008e8af8032803300d400b4009802e003403880190012001c011802d00661e1c01ac3fb023900ce0008017049e00444d580330b72035c2608455076500ce00b83fb01324c8a016c049205208a482c4023802e00040038009003201c400682a7236a5a14017918b005a01ac011402d802e462c91f8dda8047005c260809d009200b2004c015002e002400c9069218208a4011800d002218aca9d8037006a0b4c0194037800206d47fd4035a0d242d413d82c302da00dc9558e85006a00ec335866d237619dca1e8209011e40e40e182ee806f005c01b8ffb0982055485e4037802e015431594f72bd6213c7874035a5563a1401d807280673e1c0a48ffa805b3da40a48fe68033005c038800d0022006406e821708aa575426083b28033003400c801100e2005c31582d1059a00941d983ad097a13041ca856701ce032c2214025802e084c315805d01360a3409f4019802e00041d4821a8013002400c83fd0586005200cc01700320024112826f00e2003400a82c329ee047401284bd0066) (ReplayFast.packedGroup 4 0x10459d805900e22cb40df9173163a007c06680cf04860edc57f4001802e0002001c5d300030074001800102220192001c0590082000c00c8b2d0002001458e831d037e0acc005400580222b6c58e8041001a2cb2001c0030009004600e801304662c02006c1bf05be0332002cb3f003a00043e5800f003a00040028b2d02022c3c020800709560a4400a841526122bfa002c02715b5000600e8001001e0094006800700222ce45998585167617242d98f3f023a081ca8480050fce2cb2008c011000e00942c5800d008206fc0174011801a00240104001800e0034012802900e22cb40df802f0b16004400094e31665004600e8b2d0466017a000c025001a003c0388b2d005206fc017858b002200c400e8001160900c60df8aff0f521d34392918f019900be00e800f004a0034769811d000a02843f34029801a0102012c00d167d00860188b2c8033009c008400d80b20c3c00e8003008a00dc01a804700ba1284003803100364d9c39487250eb61d340298033001a014475680cc802b06fc19892d4802712ac041400980ba0042001c0090586000a008c003001300e4004400d801e542400f400b860e03340ae87028013012c003806900aa018c0048047008a00dc02082af0c4a04b4b6986df05960814011400983620c3c1a18b38800b))) (q (ReplayFast.packedGroup 2 0x240818315007500260038005062e0132003c007001200040194009861e0012003c01d000a01940028111000a001c00484ab01a60c3c037801b007a0142004c1eb00fe1d743af872b0db6368a002c007000a00045994005801e00740048067093601640028b0f163a2ce428e85811b4a2bfc067801e800b) (q (ReplayFast.packedGroup 1 0x1403580330252000c0048007019a002c011801d00b2011c022802b093645ac391873b0036446c02883b70059002e00e80808013001c0028071007e) (ReplayFast.packedGroup 0 0x8005061e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34170 : (runProg 6 (evenMask 217) (s34170,get4 s34170 0) p34170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4167 u84 84),(R (R Z7447 u28 28) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5118 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4520,(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨Z2225,Z5844,Z2225,Z2225⟩,⟨Z3382,(R Z6980 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4916 u84 84),(R Z7830 u116 116),Z440⟩,⟨(R u93 Z1484 93),(R Z5373 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3649,(R Z7123 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z696,(R (R Z5020 u63 63) u127 127),Z696,Z696⟩,⟨Z1758,(R (R Z5498 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2670,Z6755,Z2670,Z2670⟩,⟨Z3828,(R Z7238 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4230,(R (R Z7484 u80 80) u116 116),(R u65 Z23 65)⟩,⟨Z973,(R (R Z5149 u84 84) u109 109),Z973,Z973⟩,⟨Z2054,Z5769,Z2054,Z2054⟩,⟨(R u57 Z3032 57),(R Z6881 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z293,(R (R Z4585 u63 63) u127 127),(R Z7641 u116 116),Z293⟩,⟨Z1224,(R (R Z5276 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u12 Z2246 12),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3449,Z7040,Z3449,Z3449⟩⟩,⟨⟨(R Z491 u90 90),Z4934,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1580 93),(R (R Z5394 u90 90) u109 109),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2515 57),(R Z6526 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,Z7148,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R Z5043 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1846 100),Z5618,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6780 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,Z7262,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4284 u90 90) u109 109),(R Z7523 u28 28),(R u1 Z39 1)⟩,⟨Z1076,(R Z5172 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z5787 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6898,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4659 u117 117),(R (R Z7725 u104 104) u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u100 Z2282 100),Z5998,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3519,(R Z7068 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z545,Z4955,Z545,Z545⟩,⟨(R u1 Z1666 1),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6702 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R Z7173 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z782,(R Z5066 u84 84),Z782,Z782⟩,⟨(R Z1920 u117 117),(R (R Z5637 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2850 u63 63),(R Z6804 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4092 u109 109),(R Z7293 u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4330,(R Z7564 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1121,Z1121⟩,⟨Z2185,Z5814,Z2185,Z2185⟩,⟨Z3327,Z6926,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4716 u117 117),(R Z7758 u28 28),(R u71 Z363 71)⟩,⟨Z1381,(R Z5343 u90 90),Z1381,Z1381⟩,⟨Z2401,(R Z6150 u104 104),Z2401,Z2401⟩,⟨Z3579,Z7089,Z3579,Z3579⟩⟩,⟨⟨Z621,Z4988,Z621,Z621⟩,⟨Z1730,Z5464,Z1730,Z1730⟩,⟨Z2635,(R Z6733 u80 80),Z2635,Z2635⟩,⟨Z3784,(R Z7199 u80 80),Z3784,Z3784⟩⟩,⟨⟨Z864,(R (R Z5085 u84 84) u90 90),Z864,Z864⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨(R (R Z2904 u54 54) u64 64),Z6825,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7400 u80 80),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4177 u84 84),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u1 Z7 1)⟩,⟨Z938,(R (R Z5123 u84 84) u117 117),Z938,Z938⟩,⟨(R u71 Z2019 71),(R (R Z5751 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4539 u117 117),(R Z7621 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1194,Z5238,Z1194,Z1194⟩,⟨Z2232,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2232,Z2232⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z450,(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7840 u116 116),Z450⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5378 u90 90) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2472,(R Z6394 u116 116),Z2472,Z2472⟩,⟨Z3665,(R Z7130 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z703 u94 94),Z5024,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1787 u36 36),(R (R Z5507 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z6760,Z2677,Z2677⟩,⟨Z3835,Z7244,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4243,(R Z7496 u104 104),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5153 u84 84) u117 117),Z980,Z980⟩,⟨(R u57 Z2086 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6886 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z297,Z4593,(R Z7683 u116 116),Z297⟩,⟨(R (R Z1231 u84 84) u87 87),Z5282,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2254,(R Z5869 u117 117),Z2254,Z2254⟩,⟨Z3491,(R Z7048 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z499 12),(R Z4939 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5400 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2525 57),(R Z6554 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3712,(R Z7158 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),(R Z5047 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5622,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2813 126),(R (R Z6788 u80 80) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4052 u84 84),(R Z7270 u116 116),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4300 u90 90) u117 117),(R (R Z7529 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R u30 Z1081 30),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),Z6906,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4679 u117 117),(R Z7732 u116 116),Z334⟩,⟨(R Z1364 u28 28),(R Z5314 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6046,Z2313,Z2313⟩,⟨Z3545,(R Z7075 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z551 12),Z4959,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),Z5437,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6715,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,Z7184,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z821 1),(R Z5070 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6808 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4107 u117 117),(R Z7300 u80 80),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,(R Z7583 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5197 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,(R (R Z5819 u109 109) u117 117),Z2189,Z2189⟩,⟨Z3339,(R Z6934 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4727 u63 63) u127 127),(R (R Z7762 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1389,(R Z5347 u90 90),Z1389,Z1389⟩,⟨Z2408,Z6178,Z2408,Z2408⟩,⟨Z3613,(R Z7093 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z631 93),Z5005,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1741 100),Z5474,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩,⟨Z3799,(R Z7210 u104 104),Z3799,Z3799⟩⟩,⟨⟨Z877,(R Z5091 u84 84),Z877,Z877⟩,⟨(R Z1974 u104 104),(R Z5717 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6834 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4140 u84 84),(R Z7407 u80 80),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u84 84),(R Z7467 u80 80),(R u1 Z15 1)⟩,⟨Z943,(R Z5138 u84 84),Z943,Z943⟩,⟨(R Z2024 u104 104),Z5756,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6871,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z269,Z4555,(R (R Z7625 u104 104) u116 116),Z269⟩,⟨Z1200,Z5242,Z1200,Z1200⟩,⟨Z2237,(R Z5853 u117 117),Z2237,Z2237⟩,⟨Z3430,(R Z6998 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z456 12),Z4926,(R (R Z7846 u104 104) u116 116),(R u12 Z456 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5382 u90 90) u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2481,(R Z6430 u104 104),Z2481,Z2481⟩,⟨Z3674,(R Z7134 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z710 7),(R Z5033 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1792 100),Z5608,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2689 u36 36),Z6767,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3858,(R (R Z7252 u28 28) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4252 u63 63) u127 127),Z7500,(R u65 Z31 65)⟩,⟨Z989,(R (R Z5157 u84 84) u109 109),Z989,Z989⟩,⟨(R u57 Z2095 57),(R (R Z5778 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4627 u109 109),(R Z7693 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1250 57),Z5293,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2263 u36 36),Z5954,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨Z531,(R Z4945 u90 90),Z531,Z531⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5406 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6622 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,(R Z7164 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5627 u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2825,Z6793,Z2825,Z2825⟩,⟨(R Z4060 u90 90),Z7279,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4308 u90 90),Z7548,(R u65 Z64 65)⟩,⟨Z1105,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5801 u63 63) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6911,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4689 u63 63) u127 127),(R Z7745 u28 28),(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5319 u90 90) u109 109),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6094 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3551,(R Z7079 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u12 Z559 12),Z4963,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),Z5454,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),Z6723,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3762,(R Z7189 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5075 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R Z5646 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6814,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4116,(R Z7304 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4367 u63 63) u127 127),(R Z7588 u28 28),Z141⟩,⟨(R u7 Z1137 7),(R Z5202 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2207,Z2207⟩,⟨Z3357,(R Z6945 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R Z4904 u84 84),(R (R Z7766 u28 28) u116 116),(R u65 Z421 65)⟩,⟨Z1393,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨Z2432,(R Z6294 u80 80),Z2432,Z2432⟩,⟨Z3633,Z7103,Z3633,Z3633⟩⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨(R u100 Z1750 100),(R Z5481 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2660 u116 116),Z6745,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,(R Z7217 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z887,(R Z5095 u84 84),Z887,Z887⟩,⟨(R u7 Z1981 7),(R Z5727 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6838,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4152 u84 84),(R (R Z7413 u28 28) u80 80),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7480 u80 80) u104 104),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z5144 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2050,(R (R Z5760 u63 63) u127 127),Z2050,Z2050⟩,⟨Z3018,(R Z6877 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z288,Z4568,(R Z7630 u116 116),Z288⟩,⟨Z1206,Z5266,Z1206,Z1206⟩,⟨Z2241,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2241,Z2241⟩,⟨Z3443,(R Z7036 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4930,(R Z7852 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6494 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3690,(R Z7143 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z719 7),(R Z5038 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1797 100),(R Z5613 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2732,Z6773,Z2732,Z2732⟩,⟨Z3862,(R Z7256 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R Z4276 u90 90),(R Z7517 u104 104),Z35⟩,⟨(R Z1044 u29 29),(R Z5163 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2112 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6894,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7715,(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5301,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z2273 100),Z5974,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3508,Z7062,Z3508,Z3508⟩⟩,⟨⟨(R Z540 u76 76),(R Z4949 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2564,(R Z6666 u116 116),Z2564,Z2564⟩,⟨Z3727,(R Z7168 u116 116),Z3727,Z3727⟩⟩,⟨⟨Z773,(R (R Z5057 u84 84) u90 90),Z773,Z773⟩,⟨Z1893,Z5632,Z1893,Z1893⟩,⟨Z2832,Z6800,Z2832,Z2832⟩,⟨Z4082,(R Z7286 u104 104),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R Z7559 u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z1112,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1112,Z1112⟩,⟨Z2175,Z5808,Z2175,Z2175⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),Z4704,(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨Z1376,(R Z5324 u90 90),Z1376,Z1376⟩,⟨(R u126 Z2391 126),Z6118,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,Z7084,Z3569,Z3569⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4984,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1717,Z5459,Z1717,Z1717⟩,⟨Z2623,Z6728,Z2623,Z2623⟩,⟨Z3778,(R Z7195 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5651 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,(R Z6819 u28 28),Z2888,Z2888⟩,⟨(R Z4124 u84 84),(R Z7359 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4466 u63 63) u127 127),(R (R Z7592 u28 28) u104 104),Z194⟩,⟨(R u7 Z1145 7),(R Z5206 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2219,Z5840,Z2219,Z2219⟩,⟨Z3375,Z6960,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R Z7821 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5368 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6358,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3642,Z7107,Z3642,Z3642⟩⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨(R u100 Z1754 100),(R Z5490 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2664 u116 116),Z6751,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,Z7223,Z3823,Z3823⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5099 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4161 u84 84),(R (R Z7421 u80 80) u116 116),(R Z4161 u84 84),(R Z4161 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4168 u84 84),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z917,(R Z5120 u84 84),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z5748 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z6858 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4523 u109 109),Z7612,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,Z5216,Z1184,Z1184⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨Z3384,(R Z6982 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4917 u84 84) u117 117),Z7831,(R u12 Z443 12)⟩,⟨(R u93 Z1487 93),(R Z5375 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2459,(R Z6382 u104 104),Z2459,Z2459⟩,⟨Z3651,Z7124,Z3651,Z3651⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5021 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1763,Z5500,Z1763,Z1763⟩,⟨Z2671,Z6757,Z2671,Z2671⟩,⟨Z3829,Z7241,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4231,(R (R Z7486 u80 80) u116 116),(R u65 Z24 65)⟩,⟨Z974,(R Z5150 u84 84),Z974,Z974⟩,⟨(R Z2055 u36 36),(R Z5770 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3033 57),(R Z6883 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R (R Z4586 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),Z294⟩,⟨Z1228,Z5278,Z1228,Z1228⟩,⟨Z2248,Z5866,Z2248,Z2248⟩,⟨Z3472,Z7042,Z3472,Z3472⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4935,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2516 57),(R Z6538 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3707,(R Z7153 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),Z5044,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1848 100),Z5619,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6782 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,Z7266,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4290 u90 90),(R (R Z7526 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z1077,(R Z5173 u84 84),Z1077,Z1077⟩,⟨(R Z2131 u109 109),(R (R Z5788 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4665,Z7727,(R u71 Z329 71)⟩,⟨Z1341,Z5310,Z1341,Z1341⟩,⟨(R u100 Z2285 100),(R Z6010 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3521,(R Z7069 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z547 12),Z4956,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6710 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3739,Z7177,Z3739,Z3739⟩⟩,⟨⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨(R (R Z1921 u109 109) u117 117),Z5638,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2851 u63 63),Z6805,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4096,(R Z7294 u80 80),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4331,(R Z7566 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2186,(R (R Z5815 u63 63) u127 127),Z2186,Z2186⟩,⟨Z3328,Z6928,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4717 u63 63) u117 117) u127 127),(R (R Z7759 u28 28) u104 104),(R u71 Z366 71)⟩,⟨Z1384,(R (R Z5344 u90 90) u109 109),Z1384,Z1384⟩,⟨Z2402,Z6154,Z2402,Z2402⟩,⟨Z3603,(R Z7090 u104 104),Z3603,Z3603⟩⟩,⟨⟨(R Z625 u29 29),Z4989,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1734 u36 36),(R Z5469 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2651,Z6734,Z2651,Z2651⟩,⟨Z3786,(R (R Z7200 u80 80) u116 116),Z3786,Z3786⟩⟩,⟨⟨Z866,(R (R Z5086 u84 84) u90 90),Z866,Z866⟩,⟨(R Z1971 u104 104),(R Z5713 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2908,Z6826,Z2908,Z2908⟩,⟨(R Z4132 u84 84),(R (R Z7401 u28 28) u80 80),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4178 u84 84),(R (R Z7452 u28 28) u80 80),(R u1 Z12 1)⟩,⟨Z940,(R Z5124 u84 84),Z940,Z940⟩,⟨(R u71 Z2021 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6868,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4543,Z7622,Z247⟩,⟨Z1195,(R Z5239 u109 109),Z1195,Z1195⟩,⟨Z2233,Z5850,Z2233,Z2233⟩,⟨Z3390,(R Z6994 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z452 12),(R Z4921 u90 90),(R Z7842 u116 116),(R u12 Z452 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5379 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6402,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3670,(R Z7131 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5026,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1788 u36 36),(R (R Z5508 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,Z6761,Z2679,Z2679⟩,⟨Z3837,Z7245,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7497,(R u65 Z28 65)⟩,⟨Z982,(R Z5154 u84 84),Z982,Z982⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6887,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z298,Z4600,(R Z7685 u116 116),Z298⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5284 u63 63) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u12 Z2255 12),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3495,Z7049,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z500 12),(R Z4941 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1606,(R Z5401 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7159,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),Z5048,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5623,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2815 126),(R Z6789 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4054,Z7274,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4301 u90 90),Z7535,(R u1 Z45 1)⟩,⟨Z1082,(R Z5178 u84 84),Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),Z5797,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z6907 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4683,(R (R Z7739 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5316 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6058,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,(R Z7076 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z553 12),Z4960,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1695 65),Z5438,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),(R Z6716 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3758,Z7185,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z5642 u63 63) u127 127),Z1925,Z1925⟩,⟨(R (R Z2874 u87 87) u117 117),Z6811,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4108 u117 117),(R Z7301 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4358,Z7585,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5198 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2194,Z2194⟩,⟨Z3351,(R Z6939 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4730 u63 63) u127 127),(R Z7763 u28 28),(R u1 Z398 1)⟩,⟨Z1390,(R (R Z5348 u90 90) u117 117),Z1390,Z1390⟩,⟨Z2423,(R Z6194 u28 28),Z2423,Z2423⟩,⟨Z3618,Z7096,Z3618,Z3618⟩⟩,⟨⟨(R Z647 u109 109),Z5006,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1744,Z5475,Z1744,Z1744⟩,⟨Z2657,Z6742,Z2657,Z2657⟩,⟨Z3800,Z7211,Z3800,Z3800⟩⟩,⟨⟨Z879,(R Z5092 u84 84),Z879,Z879⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6835,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4145 u84 84),(R Z7408 u80 80),(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4184 u84 84),(R (R Z7474 u80 80) u104 104),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5140 u84 84) u109 109),Z958,Z958⟩,⟨Z2038,(R Z5757 u117 117),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,(R Z4559 u109 109),(R Z7626 u104 104),Z270⟩,⟨Z1201,Z5244,Z1201,Z1201⟩,⟨Z2238,Z5854,Z2238,Z2238⟩,⟨Z3433,(R (R Z6999 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z459,Z4927,(R (R Z7848 u104 104) u116 116),Z459⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6442 u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3675,(R (R Z7135 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1793 100),Z5610,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2690 u36 36),Z6768,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3859,(R Z7253 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u90 90),Z7506,(R u65 Z32 65)⟩,⟨(R Z994 u28 28),(R Z5158 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2097 57),(R Z5779 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u127 127),(R Z6891 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4635 u109 109) u117 117),(R (R Z7695 u28 28) u116 116),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5296,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2269,Z5958,Z2269,Z2269⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨Z532,(R Z4946 u90 90),Z532,Z532⟩,⟨Z1637,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6634 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R (R Z7165 u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u12 Z769 12),Z5054,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5629 u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2826,Z6795,Z2826,Z2826⟩,⟨Z4062,(R Z7281 u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7552 u104 104),(R u65 Z65 65)⟩,⟨Z1106,(R (R Z5183 u84 84) u117 117),Z1106,Z1106⟩,⟨Z2164,Z5802,Z2164,Z2164⟩,⟨Z3317,(R Z6912 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4691 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),(R u7 Z339 7)⟩,⟨Z1373,(R Z5320 u90 90),Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6102,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,(R (R Z7080 u80 80) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4965 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1703 65),Z5455,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6724,Z2613,Z2613⟩,⟨Z3763,(R Z7191 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5077 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5648 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z6815,Z2878,Z2878⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7322 u28 28),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4434,(R Z7589 u28 28),(R Z164 u36 36)⟩,⟨(R u7 Z1139 7),(R Z5203 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2210,Z2210⟩,⟨Z3359,Z6947,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4905 u84 84) u90 90),(R (R Z7768 u28 28) u116 116),(R u65 Z422 65)⟩,⟨Z1427,(R Z5363 u90 90),Z1427,Z1427⟩,⟨Z2434,(R (R Z6310 u28 28) u80 80),Z2434,Z2434⟩,⟨Z3635,Z7104,Z3635,Z3635⟩⟩,⟨⟨Z657,(R Z5013 u109 109),Z657,Z657⟩,⟨(R u100 Z1751 100),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2661 u116 116),(R Z6746 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z7219,Z3806,Z3806⟩⟩,⟨⟨Z897,(R Z5096 u84 84),Z897,Z897⟩,⟨(R u7 Z1984 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z6841 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4154 u84 84),(R (R Z7418 u80 80) u104 104),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4190 u90 90),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5146 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2051 u36 36),(R Z5763 u109 109),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R Z4575 u117 117),Z7631,Z289⟩,⟨Z1207,(R (R Z5267 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2242,Z5860,Z2242,Z2242⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨(R Z488 u76 76),Z4931,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 (R Z1521 u29 29) 30),(R Z5388 u90 90),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3691,Z7144,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z720 7),Z5039,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1799 100),Z5614,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2735,(R Z6774 u104 104),Z2735,Z2735⟩,⟨Z3863,Z7258,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4278 u90 90),Z7518,(R u1 Z36 1)⟩,⟨Z1046,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z5783 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6895,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7719,(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5302 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2274,Z5978,Z2274,Z2274⟩,⟨Z3509,(R Z7063 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z541 u76 76),(R Z4950 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2576,(R (R Z6682 u104 104) u116 116),Z2576,Z2576⟩,⟨Z3733,Z7169,Z3733,Z3733⟩⟩,⟨⟨Z774,(R Z5058 u84 84),Z774,Z774⟩,⟨Z1894,Z5633,Z1894,Z1894⟩,⟨Z2837,(R Z6801 u104 104),Z2837,Z2837⟩,⟨Z4084,Z7287,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4320,(R Z7560 u104 104),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5188 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2177,Z5809,Z2177,Z2177⟩,⟨Z3322,Z6919,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4707 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),(R u7 Z343 7)⟩,⟨Z1377,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z6126,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,(R Z7085 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4985,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1718,Z5461,Z1718,Z1718⟩,⟨Z2629,(R Z6729 u116 116),Z2629,Z2629⟩,⟨Z3780,(R Z7196 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,(R (R Z5652 u63 63) u127 127),Z1955,Z1955⟩,⟨Z2897,Z6822,Z2897,Z2897⟩,⟨(R (R Z4125 u84 84) u90 90),(R (R Z7360 u28 28) u116 116),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4467 u63 63) u127 127),(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z5841,Z2220,Z2220⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R Z4912 u84 84),Z7822,(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5370 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6362 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3644,(R Z7113 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u30 Z664 30),(R Z5017 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1755,Z5491,Z1755,Z1755⟩,⟨Z2665,Z6752,Z2665,Z2665⟩,⟨Z3824,Z7224,Z3824,Z3824⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5739 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6847 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4163 u84 84),(R (R Z7439 u80 80) u104 104),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4170 u84 84),(R (R Z7449 u28 28) u80 80),(R u1 Z5 1)⟩,⟨Z926,(R Z5121 u84 84),Z926,Z926⟩,⟨(R u71 Z2016 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z6861 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4531,(R Z7613 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1189,(R (R Z5221 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2228,(R (R Z5846 u63 63) u127 127),Z2228,Z2228⟩,⟨Z3385,(R Z6987 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z444 12),(R Z4918 u84 84),(R Z7832 u116 116),(R u12 Z444 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5376 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2461,Z6386,Z2461,Z2461⟩,⟨Z3661,(R Z7126 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5022,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1765,(R (R Z5502 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2673,Z6758,Z2673,Z2673⟩,⟨Z3830,Z7242,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4232,Z7490,(R u65 Z25 65)⟩,⟨Z976,(R Z5151 u84 84),Z976,Z976⟩,⟨(R Z2056 u36 36),Z5771,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3034 57),Z6884,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z295,(R (R Z4587 u63 63) u127 127),(R Z7651 u28 28),Z295⟩,⟨(R (R Z1229 u84 84) u87 87),Z5279,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u12 Z2249 12),(R (R Z5867 u63 63) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3475,(R Z7043 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z493,(R (R Z4936 u63 63) u127 127),Z493,Z493⟩,⟨Z1585,(R Z5397 u90 90),Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6542 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,Z7154,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1853 100),Z5620,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2809 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3881,(R Z7267 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4292 u90 90),(R Z7527 u28 28),(R u1 Z41 1)⟩,⟨(R u30 Z1078 30),(R (R Z5174 u84 84) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2136,(R Z5793 u109 109),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6900,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4670 u63 63) u127 127),(R Z7728 u116 116),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5311 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2291 u76 76),(R Z6022 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3524,(R Z7070 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z548 12),Z4957,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1689 65),Z5434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,⟨Z3750,(R Z7178 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5639 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2857,Z6806,Z2857,Z2857⟩,⟨Z4100,(R Z7295 u80 80),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5193 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,(R (R Z5816 u63 63) u127 127),Z2187,Z2187⟩,⟨Z3335,(R Z6932 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7760 u28 28) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1386,(R Z5345 u90 90),Z1386,Z1386⟩,⟨Z2405,(R Z6162 u116 116),Z2405,Z2405⟩,⟨Z3609,Z7091,Z3609,Z3609⟩⟩,⟨⟨Z626,(R (R Z4990 u63 63) u127 127),Z626,Z626⟩,⟨(R Z1735 u36 36),Z5470,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,Z6735,Z2652,Z2652⟩,⟨Z3789,(R Z7205 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z873,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z873,Z873⟩,⟨(R Z1972 u104 104),Z5714,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6829 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4137 u84 84),(R Z7404 u80 80),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4179 u84 84),(R Z7464 u80 80),(R u1 Z13 1)⟩,⟨Z941,(R Z5125 u84 84),Z941,Z941⟩,⟨(R u71 Z2022 71),Z5754,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z6869 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,Z4548,(R Z7623 u104 104),Z267⟩,⟨Z1197,Z5240,Z1197,Z1197⟩,⟨Z2235,(R (R Z5851 u63 63) u127 127),Z2235,Z2235⟩,⟨Z3425,(R Z6995 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z453 12),Z4922,(R (R Z7844 u104 104) u116 116),(R u12 Z453 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5380 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6406,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3671,(R (R Z7132 u28 28) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z705,(R (R Z5028 u63 63) u127 127),Z705,Z705⟩,⟨(R Z1790 u36 36),Z5606,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2681,(R Z6762 u116 116),Z2681,Z2681⟩,⟨Z3840,(R Z7246 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4249 u63 63) u127 127),Z7498,(R u65 Z29 65)⟩,⟨Z983,(R Z5155 u84 84),Z983,Z983⟩,⟨(R u57 Z2091 57),Z5776,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4602,(R Z7687 u116 116),(R u7 Z305 7)⟩,⟨Z1235,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1235,Z1235⟩,⟨(R u12 Z2258 12),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3498,Z7050,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z503 12),(R Z4942 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1614,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R Z7161 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5050 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5624 u63 63) u127 127),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),(R Z6790 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4056,(R Z7276 u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4303 u90 90),(R Z7541 u104 104),(R u65 Z62 65)⟩,⟨Z1088,(R Z5180 u84 84),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z5799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6908,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4684,(R Z7742 u28 28),(R u7 Z336 7)⟩,⟨Z1369,(R Z5317 u90 90),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7077 u80 80) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z555 12),Z4961,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1698 65),Z5440,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),Z6718,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3759,(R Z7186 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5643 u117 117),Z1928,Z1928⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6812,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4111,(R (R Z7302 u80 80) u104 104),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4362,(R Z7586 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5199 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2196,Z2196⟩,⟨Z3352,(R Z6940 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4731 u63 63) u127 127),(R (R Z7764 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1391,(R Z5349 u90 90),Z1391,Z1391⟩,⟨(R Z2426 u63 63),(R Z6226 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3620,(R Z7097 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨Z1746,Z5478,Z1746,Z1746⟩,⟨Z2658,(R Z6743 u104 104),Z2658,Z2658⟩,⟨Z3801,Z7212,Z3801,Z3801⟩⟩,⟨⟨Z882,(R Z5093 u84 84),Z882,Z882⟩,⟨(R Z1976 u104 104),Z5722,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6836,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4147 u84 84),(R (R Z7409 u80 80) u116 116),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7475 u80 80),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5142 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2044,Z5758,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6875 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z271,Z4566,Z7627,Z271⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨Z2239,Z5855,Z2239,Z2239⟩,⟨Z3437,(R Z7025 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z473,Z4928,(R Z7849 u116 116),Z473⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6450,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3677,(R Z7136 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z714 7),Z5036,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1794 100),Z5611,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2691 u36 36),Z6770,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3860,(R Z7254 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4272 u90 90),(R Z7510 u116 116),(R u65 Z33 65)⟩,⟨(R Z995 u28 28),(R Z5159 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u57 Z2099 57),Z5780,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R Z4644 u109 109),(R Z7700 u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5297 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2270 100),Z5962,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3505,Z7056,Z3505,Z3505⟩⟩,⟨⟨Z535,(R Z4947 u90 90),Z535,Z535⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5409 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R Z6646 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,(R Z7166 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5055 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1871,(R Z5630 u109 109),Z1871,Z1871⟩,⟨Z2828,(R Z6796 u28 28),Z2828,Z2828⟩,⟨Z4072,(R Z7283 u104 104),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7557 u104 104),(R u65 Z66 65)⟩,⟨Z1108,(R Z5184 u84 84),Z1108,Z1108⟩,⟨Z2171,Z5804,Z2171,Z2171⟩,⟨Z3318,Z6913,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4692 u63 63) u127 127),(R Z7751 u28 28),(R u7 Z340 7)⟩,⟨Z1374,(R Z5321 u90 90),Z1374,Z1374⟩,⟨(R u126 Z2388 126),(R Z6110 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,Z7082,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z564 12),Z4981,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1704 65),Z5457,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6725,Z2619,Z2619⟩,⟨Z3775,(R (R Z7192 u28 28) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,(R Z6816 u116 116),Z2884,Z2884⟩,⟨(R Z4122 u84 84),(R (R Z7357 u28 28) u104 104),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4438 u109 109),(R Z7590 u28 28),(R u100 Z180 100)⟩,⟨(R u7 Z1141 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2212,Z2212⟩,⟨Z3372,Z6953,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R Z4906 u84 84),(R (R Z7810 u104 104) u116 116),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5364 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6342 u80 80) u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3639,(R Z7105 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u30 Z658 30),Z5014,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1752 100),Z5488,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2662 u116 116),(R Z6749 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3808,Z7220,Z3808,Z3808⟩⟩,⟨⟨Z909,(R Z5097 u84 84),Z909,Z909⟩,⟨(R u7 Z1986 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4156 u84 84),(R Z7419 u80 80),(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,(R (R Z7482 u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2052 u36 36),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3021 57),(R Z6879 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z291,Z4582,(R Z7632 u116 116),Z291⟩,⟨Z1222,Z5271,Z1222,Z1222⟩,⟨Z2243,(R (R Z5861 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3446,(R Z7038 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4932,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6514 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z7146,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,Z5615,Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),Z6776,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,Z7259,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4280 u90 90),(R Z7520 u116 116),(R u1 Z37 1)⟩,⟨(R u93 Z1054 93),(R (R Z5165 u84 84) u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6896 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4651,(R Z7723 u104 104),(R u71 Z324 71)⟩,⟨(R u30 Z1293 30),Z5304,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u100 Z2276 100),Z5986,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3512,Z7064,Z3512,Z3512⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R Z5415 u90 90),Z1659,Z1659⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6686 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3735,(R Z7170 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u12 Z776 12),(R Z5060 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1898,(R Z5634 u117 117),Z1898,Z1898⟩,⟨Z2838,Z6802,Z2838,Z2838⟩,⟨Z4088,(R Z7288 u116 116),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4326,Z7561,(R u65 Z70 65)⟩,⟨Z1115,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1115,Z1115⟩,⟨Z2180,(R (R Z5810 u63 63) u127 127),Z2180,Z2180⟩,⟨Z3323,Z6920,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4708 u63 63) u127 127),(R Z7755 u28 28),(R u7 Z344 7)⟩,⟨Z1378,(R Z5341 u90 90),Z1378,Z1378⟩,⟨(R u126 Z2394 126),(R Z6130 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,Z7087,Z3572,Z3572⟩⟩,⟨⟨Z599,Z4986,Z599,Z599⟩,⟨Z1720,Z5462,Z1720,Z1720⟩,⟨Z2632,Z6731,Z2632,Z2632⟩,⟨Z3782,(R (R Z7197 u80 80) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5082 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨(R (R Z2899 u54 54) u64 64),Z6823,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7367,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4513,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5209,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,(R (R Z5842 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3378,(R Z6969 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R Z4914 u84 84),(R (R Z7825 u104 104) u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5371 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2452 u127 127),Z6366,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3645,(R Z7116 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z683,Z5018,Z683,Z683⟩,⟨Z1756,Z5492,Z1756,Z1756⟩,⟨Z2667,Z6753,Z2667,Z2667⟩,⟨Z3825,Z7234,Z3825,Z3825⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5116 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6850,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4164 u84 84),(R (R Z7442 u80 80) u116 116),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u84 84),(R (R Z7450 u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z935,(R Z5122 u84 84),Z935,Z935⟩,⟨(R u71 Z2018 71),Z5750,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4536,Z7615,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,Z5237,Z1193,Z1193⟩,⟨Z2230,(R Z5847 u117 117),Z2230,Z2230⟩,⟨Z3386,(R Z6990 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z447,(R Z4919 u84 84),(R Z7838 u116 116),Z447⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5377 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2463,Z6390,Z2463,Z2463⟩,⟨Z3663,(R Z7129 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5023,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1782,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1782,Z1782⟩,⟨Z2675,(R Z6759 u104 104),Z2675,Z2675⟩,⟨Z3833,(R Z7243 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4239 u117 117),(R Z7491 u28 28),(R u65 Z26 65)⟩,⟨Z977,(R Z5152 u84 84),Z977,Z977⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R Z4591 u109 109),(R Z7676 u116 116),Z296⟩,⟨(R (R Z1230 u84 84) u87 87),Z5280,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u12 Z2252 12),(R (R Z5868 u63 63) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z496 12),(R Z4937 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u93 Z1591 93),(R Z5398 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2524 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3710,(R Z7156 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5046 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1859 100),(R Z5621 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2812 126),(R Z6786 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4050 u84 84),Z7268,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4299 u90 90) u117 117),(R Z7528 u28 28),(R u1 Z42 1)⟩,⟨Z1079,(R Z5176 u84 84),Z1079,Z1079⟩,⟨Z2145,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2145,Z2145⟩,⟨(R Z3121 u116 116),Z6904,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4671 u63 63) u127 127),Z7729,(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1363 u28 28),(R (R Z5312 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3525,(R (R Z7072 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u12 Z550 12),(R Z4958 u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1692 65),Z5436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6714,Z2605,Z2605⟩,⟨Z3754,Z7179,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5069 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5640,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6807,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4104,(R Z7298 u80 80),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4339 u109 109),(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5195 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,(R Z5818 u109 109),Z2188,Z2188⟩,⟨Z3337,(R Z6933 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z387,Z4724,(R (R (R Z7761 u28 28) u104 104) u116 116),Z387⟩,⟨Z1388,(R Z5346 u90 90),Z1388,Z1388⟩,⟨Z2406,(R Z6174 u80 80),Z2406,Z2406⟩,⟨Z3611,Z7092,Z3611,Z3611⟩⟩,⟨⟨(R u93 Z628 93),Z5002,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1740 100),(R (R Z5472 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2655,Z6737,Z2655,Z2655⟩,⟨Z3793,Z7208,Z3793,Z3793⟩⟩,⟨⟨Z875,(R Z5089 u84 84),Z875,Z875⟩,⟨(R Z1973 u104 104),(R (R Z5716 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6832,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4139 u84 84),(R (R Z7406 u80 80) u104 104),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4180 u84 84),(R (R Z7466 u80 80) u116 116),(R u1 Z14 1)⟩,⟨Z942,(R (R (R Z5126 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R u71 Z2023 71),Z5755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R (R Z4552 u63 63) u127 127),(R Z7624 u104 104),Z268⟩,⟨Z1198,Z5241,Z1198,Z1198⟩,⟨Z2236,(R (R Z5852 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3427,(R (R Z6996 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z454 12),Z4924,(R Z7845 u104 104),(R u12 Z454 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6410 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3672,(R Z7133 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5032 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R (R Z5607 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2684,(R Z6764 u80 80),Z2684,Z2684⟩,⟨Z3854,(R Z7251 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4251 u63 63) u127 127),(R Z7499 u116 116),(R u65 Z30 65)⟩,⟨Z986,(R (R (R Z5156 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨(R u57 Z2093 57),Z5777,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4618 u63 63) u127 127),(R (R Z7692 u28 28) u104 104),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2261 12),(R (R Z5872 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3500,(R Z7051 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z519,(R Z4943 u90 90),Z519,Z519⟩,⟨(R u30 Z1620 30),(R Z5405 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2542 121),(R Z6594 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R Z7163 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z762,(R Z5051 u117 117),Z762,Z762⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5626 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2818 126),(R (R Z6791 u80 80) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4058 u90 90),(R Z7278 u104 104),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u90 90),(R Z7547 u104 104),(R u65 Z63 65)⟩,⟨Z1103,(R Z5181 u84 84),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z5800,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6909,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4688,(R (R Z7743 u28 28) u104 104),(R u7 Z337 7)⟩,⟨Z1370,(R Z5318 u90 90),Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6082 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,(R Z7078 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z557 12),(R Z4962 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1700 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6720,Z2611,Z2611⟩,⟨Z3760,(R Z7188 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5073 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z5644,Z1931,Z1931⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6813 u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4112,(R Z7303 u80 80),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4366 u63 63) u127 127),Z7587,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5201 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2198,Z2198⟩,⟨Z3353,(R Z6942 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4732 u63 63) u127 127),(R Z7765 u28 28),(R u65 Z418 65)⟩,⟨Z1392,(R Z5350 u90 90),Z1392,Z1392⟩,⟨(R Z2427 u63 63),(R Z6286 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3632,(R Z7102 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z653,(R (R Z5011 u63 63) u127 127),Z653,Z653⟩,⟨(R u100 Z1749 100),(R (R Z5480 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,Z6744,Z2659,Z2659⟩,⟨Z3803,(R Z7213 u116 116),Z3803,Z3803⟩⟩,⟨⟨Z884,(R (R Z5094 u84 84) u109 109),Z884,Z884⟩,⟨Z1977,(R (R Z5724 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6837 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4150 u84 84),(R Z7412 u80 80),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7479 u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5143 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2045,Z5759,Z2045,Z2045⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,Z4567,(R Z7628 u116 116),Z287⟩,⟨Z1205,(R (R Z5246 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2240,(R (R Z5856 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3439,(R Z7032 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z484,(R Z4929 u109 109),(R Z7851 u116 116),Z484⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6486 u116 116),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3689,Z7141,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),Z5037,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1796 100),Z5612,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2692 u36 36),Z6772,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3861,(R (R Z7255 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4274 u90 90),(R Z7512 u28 28),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5161 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z5781,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6893,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7714,(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5300,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,(R Z5970 u80 80),Z2271,Z2271⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩,⟨⟨Z538,(R (R Z4948 u90 90) u117 117),Z538,Z538⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5410 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2560,(R Z6654 u104 104),Z2560,Z2560⟩,⟨Z3725,Z7167,Z3725,Z3725⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5056 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1879,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1879,Z1879⟩,⟨Z2829,Z6799,Z2829,Z2829⟩,⟨Z4080,(R (R Z7285 u104 104) u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7558 u104 104),(R u65 Z67 65)⟩,⟨Z1109,(R Z5185 u84 84),Z1109,Z1109⟩,⟨Z2173,(R (R Z5806 u63 63) u127 127),Z2173,Z2173⟩,⟨Z3319,(R Z6915 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R Z4696 u117 117),(R (R Z7752 u28 28) u116 116),(R u7 Z341 7)⟩,⟨Z1375,(R Z5322 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6114,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3568,Z7083,Z3568,Z3568⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4982,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨Z2620,(R Z6726 u104 104),Z2620,Z2620⟩,⟨Z3776,(R Z7193 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5079 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5650,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2885,Z6817,Z2885,Z2885⟩,⟨(R Z4123 u84 84),(R Z7358 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4464,(R Z7591 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5205 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z5838,Z2213,Z2213⟩,⟨Z3373,(R Z6957 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4908 u84 84),(R Z7817 u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5366 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2449 u109 109),Z6350,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3641,Z7106,Z3641,Z3641⟩⟩,⟨⟨(R u30 Z660 30),Z5015,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1753 100),Z5489,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2663 u116 116),Z6750,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3818,(R Z7222 u104 104),Z3818,Z3818⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5098 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5733,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z6844 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4158 u84 84) u109 109),(R Z7420 u80 80),(R (R Z4158 u84 84) u109 109),(R (R Z4158 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,(R Z7483 u80 80),(R u65 Z22 65)⟩,⟨Z971,(R Z5148 u84 84),Z971,Z971⟩,⟨(R Z2053 u36 36),Z5768,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3022 57),Z6880,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z292,Z4584,(R Z7633 u28 28),Z292⟩,⟨Z1223,(R Z5273 u117 117),Z1223,Z1223⟩,⟨Z2245,(R (R Z5862 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3447,Z7039,Z3447,Z3447⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4933 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),(R (R Z5392 u90 90) u109 109),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2512 57),Z6518,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,(R Z7147 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5041 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,(R (R Z5616 u63 63) u127 127),Z1817,Z1817⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6779 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,Z7261,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4283 u90 90) u109 109),Z7521,(R u1 Z38 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2123 121),Z5786,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3107,Z6897,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),Z4652,(R Z7724 u104 104),(R u71 Z326 71)⟩,⟨(R u30 Z1305 30),(R (R Z5306 u63 63) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u100 Z2279 100),(R Z5990 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3515,(R Z7066 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z544 u76 76),Z4953,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5416 u63 63) u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6694 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3737,(R Z7172 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u12 Z777 12),(R Z5062 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1919 u109 109),Z5635,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2848,Z6803,Z2848,Z2848⟩,⟨(R Z4091 u109 109),(R Z7290 u116 116),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4328,(R Z7562 u116 116),(R u65 Z71 65)⟩,⟨Z1118,(R Z5190 u84 84),Z1118,Z1118⟩,⟨Z2183,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2183,Z2183⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R Z4711 u117 117),(R (R Z7757 u28 28) u116 116),(R u71 Z361 71)⟩,⟨Z1379,(R Z5342 u90 90),Z1379,Z1379⟩,⟨(R Z2396 u109 109),Z6138,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3574,Z7088,Z3574,Z3574⟩⟩,⟨⟨(R Z620 u29 29),(R Z4987 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1729,(R (R Z5463 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2634,Z6732,Z2634,Z2634⟩,⟨Z3783,(R Z7198 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z859,(R (R Z5083 u84 84) u90 90),Z859,Z859⟩,⟨Z1959,Z5711,Z1959,Z1959⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6824 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7398 u80 80),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4515,(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5213,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,(R Z5843 u117 117),Z2224,Z2224⟩,⟨Z3380,Z6976,Z3380,Z3380⟩⟩,⟨⟨Z436,(R Z4915 u84 84),(R Z7826 u104 104),Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6370,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3647,(R Z7118 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z685,Z5019,Z685,Z685⟩,⟨Z1757,(R (R Z5493 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,⟨Z3827,(R Z7236 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R Z915 u90 90),(R Z5117 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4166 u84 84),(R Z7443 u80 80),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34170 ok34170)
