import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35965 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 81369229459476) (lf 90117)) (node (lf 3422904355) (lf 1080958476085461016) (lf 3422904355) (lf 3422904355)) (node (lf 4899512329) (lf 9150539933640156676168) (lf 4899512329) (lf 4899512329)) (node (lf 7584145509) (lf 855780694075883568) (lf 7584145509) (lf 7584145509))) (node (node (lf 81000834017446539126980612) (lf 1138712) (lf 7010483408616565243930) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 8855473099850629562452) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 972858889278226440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182728842672787832836) (lf 126452897726522) (lf 1071947978161569828) (lf 10182728842672787832836)) (node (lf 105015777091735) (lf 9150449846254446313516) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 137999044263944) (lf 48934106603545) (lf 48934106603545)) (node (lf 761917) (lf 96762392346632) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 1035945571368353878) (lf 7453340383171314171946) (lf 85837127663781805736280076)) (node (lf 141300197695649) (lf 1116998268757737530) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393756454942) (lf 1130534358420930582) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 720652911562194956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3482023) (lf 972858889278717972) (lf 1204359)) (node (lf 1035923583015338118) (lf 1080969471201902616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 13422641224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098313) (lf 138003608961118) (lf 8121098313) (lf 8121098313))) (node (node (lf 647179) (lf 1080949681804935196) (lf 828755800259641370) (lf 647179)) (node (lf 16040452267) (lf 9150449837458353291292) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 9150666042126304673878) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 765696601867108360) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 1116998270033264704) (lf 882809985133166628) (lf 84022336846697872777953286)) (node (lf 34638710399019) (lf 8855392013067104190508) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426767385) (lf 1130484879725854732) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 107756837699592) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1138778) (lf 972881985465417790) (lf 2214846491)) (node (lf 1017928978064244931) (lf 131948912263226) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 12986944728738600517664) (lf 1130494776672829472) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 765688907164893196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 792716001010810902) (lf 4630814725)) (node (lf 58827831877675) (lf 13690830872) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 8855446073854818779212) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 138004682096710) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 747685501624156192) (lf 1695919)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 9150666047623862812768) (lf 121510599237829) (lf 121510599237829)) (node (lf 991349) (lf 999887084514967560) (lf 991349) (lf 991349))) (node (node (lf 48929945346057) (lf 13422878792) (lf 8191120071929467584550) (lf 48929945346057)) (node (lf 1564735) (lf 9150666019036560490540) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 1130534357749841932) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 666609713080860684) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1080990363735162982) (lf 107757508804676) (lf 14966579355)) (node (lf 125907571875973) (lf 900825485704495168) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 138000118136868) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 8781559983183671934988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 109955994812427) (lf 972878684648833046) (lf 221195)) (node (lf 24741897609229) (lf 123152416636952) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 8265105231896812109908) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030076833871) (lf 882782497342062600) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 96767761850508) (lf 1035927978913873974) (lf 7969849211738563002400) (lf 96767761850508)) (node (lf 1507476) (lf 9150666010240467468316) (lf 1507476) (lf 1507476)) (node (lf 103367511432038939215151126) (lf 136354877866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 91264163037192) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 1026937272601968724) (lf 909818389160575014) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 9150593966940080570422) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321693) (lf 1130534358286712852) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 693631310845132812) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 16643981323) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 1035933474525855808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15839568068) (lf 1130514568285077542) (lf 15839568068) (lf 15839568068)) (node (lf 3375445) (lf 7010456383720266088468) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3440993) (lf 7453250299084138692628) (lf 548871)) (node (lf 15235080355) (lf 112155286781976) (lf 15235080355) (lf 15235080355)) (node (lf 5973286921) (lf 117661166649416) (lf 5973286921) (lf 5973286921)) (node (lf 8121098343) (lf 138000521019440) (lf 8121098343) (lf 8121098343))) (node (node (lf 112710479126669) (lf 85771235573788) (lf 720660608143589402) (lf 112710479126669)) (node (lf 3154468903) (lf 864776894657544220) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 131955623329876) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 747680004065902600) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108525670547) (lf 1105978) (lf 972870983906312228) (lf 117108525670547)) (node (lf 105015642742935) (lf 8486403088396713525292) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 137999849668616) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056413) (lf 107764488110088) (lf 2056413) (lf 2056413))) (node (node (lf 88521223397517) (lf 14362402902) (lf 7969903260431649685546) (lf 88521223397517)) (node (lf 1153027620231053472) (lf 1035937872303685690) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123160269340878) (lf 765696606900404250) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162411) (lf 855760899175383052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3539315) (lf 6272586621870053474326) (lf 1335435)) (node (lf 3288653861) (lf 954873077803057176) (lf 3288653861) (lf 3288653861)) (node (lf 113813212455107) (lf 954875277229064268) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084331) (lf 1130514569895690302) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 10469212171) (lf 7453250302382673575962) (lf 1187975)) (node (lf 1450033) (lf 7896107269240841109532) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 15033172058) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 84667764260872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546408279781031942) (lf 918844284475113544) (lf 107756837699620) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 11543461932) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043093) (lf 137998104821772) (lf 136903762043093) (lf 136903762043093)) (node (lf 3252619) (lf 111055641034760) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 123154631311456) (lf 118759604551750) (lf 2080595991)) (node (lf 55531042054213) (lf 15301640250) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 1130500274231050272) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522875) (lf 8191120057635816423436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7010510428015306260502) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1035944469373550616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 8855464088253328293964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 138003608223824) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 100064886734902) (lf 999887084515000352) (lf 2214731789)) (node (lf 1080969475564880016) (lf 10469720092) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990910679573217476) (lf 9150621013826612281444) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 12348325896) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 1026932874555457612) (lf 792724798580326438) (lf 48930482233353)) (node (lf 35738356211759) (lf 1080963973643714614) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 137998641692692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 666609715362562060) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 15435874315) (lf 1071967769371164742) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 8486421113790339317824) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 138001863180324) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 5903633724897170210836) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 116557561364504) (lf 7453367393773962166294) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 1035953265466703896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 1008922871206723668) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058063) (lf 999876089398525960) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 909815091028377632) (lf 1812127763)) (node (lf 34638307581975) (lf 100067101294636) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 137998776573974) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956054201) (lf 1071947978161569800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 711654513434574986) (lf 1080980468130512980) (lf 1071947978161831974) (lf 711654513434574986)) (node (lf 35738356260913) (lf 125356540198966) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 828747003226963980) (lf 3522841) (lf 3522841))) (node (node (lf 123705863938193) (lf 864776894657298456) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899528773) (lf 131954281152576) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 1130500274902138922) (lf 6912794663) (lf 6912794663)) (node (lf 3490133) (lf 7969687075554907602964) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 7969849205141493235732) (lf 548899)) (node (lf 1368103) (lf 136347495383064) (lf 1368103) (lf 1368103)) (node (lf 1769673) (lf 8486529204579442917448) (lf 1769673) (lf 1769673)) (node (lf 991335) (lf 972874284790382640) (lf 991335) (lf 991335))) (node (node (lf 7526974222789667537028) (lf 963856091224653852) (lf 101165404815386) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 10469457948) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 14362034262) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837104) (lf 855766396733407240) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295474325) (lf 900825483422728203) (lf 909823886718533668) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 8412634126500250615852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 138001460477960) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754267504860) (lf 122058139484168) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 121506840682645) (lf 125353654517850) (lf 7969849220534656024624) (lf 121506840682645)) (node (lf 5033746499) (lf 14227767354) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 1130507970409906202) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391789) (lf 7231871351402665394188) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3424633) (lf 6493974572352735019030) (lf 1597603)) (node (lf 401447) (lf 1035937872303685656) (lf 401447) (lf 401447)) (node (lf 112163810721930) (lf 9150539935839179931724) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176133265261609034) (lf 138001863196740) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302667) (lf 900814492534374444) (lf 909828290133966874) (lf 1302667)) (node (lf 7583834161) (lf 918820091930968092) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632852) (lf 131948912394330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 765699900402040840) (lf 2023603) (lf 2023603))) (node (node (lf 963870385950048390) (lf 109960491647048) (lf 118753162035236) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1026915280154820652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622493385) (lf 1130500272888872972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 130849266253832) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 15033524320) (lf 999917876880851032) (lf 6375596055)) (node (lf 125907571876035) (lf 868410) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345441441) (lf 137999447277600) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408193) (lf 909828289194442764) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 85771235328024) (lf 7453250300183650320406) (lf 581639)) (node (lf 783720904639398026) (lf 14227767320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 8855473095452583051340) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177901) (lf 675616911396012040) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 7453250305681208459296) (lf 3288473609)) (node (lf 1466531) (lf 8855446047466539712540) (lf 1466531) (lf 1466531)) (node (lf 990910679573102740) (lf 15301689444) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 5369004040) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421438472) (lf 1117004867103031372) (lf 909828290939273254) (lf 10330573015638421438472)) (node (lf 11732417495893935505438) (lf 9150485880549023481910) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584816600607743361050) (lf 1130500273425743892) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 5682272791614206427148) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 1106026) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 138003608223780) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 828744804740546580) (lf 3342667) (lf 3342667)))) (node (node (node (lf 24740957921293) (lf 123154631229464) (lf 909809593470238742) (lf 24740957921293)) (node (lf 130303739125901) (lf 1080990361923141656) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 8855446078252865290324) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 720657306387382280) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161191059) (lf 12214951990) (lf 765703198936973348) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 94564040261676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571222) (lf 138000118751274) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708208312) (lf 93463186325512) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1286173) (lf 14228217940) (lf 8191327237512327004198) (lf 1286173)) (node (lf 1441187619047604256) (lf 12214681654) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832803997) (lf 138001058545686) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7453178237092054122508) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505680) (lf 85769020735512) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453641) (lf 8412634141893413404744) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 138000118366250) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 7010483405318030360596) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 972858889278636052) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 963875879145439256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 125357748158536) (lf 50032947060803) (lf 50032947060803)) (node (lf 925797) (lf 138001461477438) (lf 925797) (lf 925797))) (node (node (lf 139275) (lf 1026906486276390940) (lf 747682205236772890) (lf 139275)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8855464093750886432854) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525040) (lf 972859988789870600) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 30238247673875) (lf 963875882433953856) (lf 1071953475719790628) (lf 30238247673875)) (node (lf 16711622839) (lf 112161729380396) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 16844980232) (lf 66526426865689) (lf 66526426865689)) (node (lf 17248952545) (lf 104458973855752) (lf 17248952545) (lf 17248952545))) (node (node (lf 990879889489084556) (lf 136348502523994) (lf 972874282441506864) (lf 990879889489084556)) (node (lf 14161584323) (lf 123151745499194) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 137999044706330) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 6494019602851450667020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 720658409120333846) (lf 2483101701)) (node (lf 303113) (lf 13422362648) (lf 303113) (lf 303113)) (node (lf 44535388921869) (lf 1008918473160212556) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 1130534361507938372) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433735) (lf 1008900883859898412) (lf 84667764621338) (lf 1433735)) (node (lf 132504104607919) (lf 7896161312436369653788) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237843) (lf 8855464099248444571744) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859795) (lf 882793492458504200) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 828755801064947750) (lf 13745439023113)) (node (lf 4094124061) (lf 9150620983040286703660) (lf 4094124061) (lf 4094124061)) (node (lf 1008925627905638600) (lf 137998105100300) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211529) (lf 122052099571720) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1117018061242564708) (lf 972881979022819390) (lf 12819112095)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564941984) (lf 1130522264463933472) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522881) (lf 972854491232124940) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151881) (lf 100064886702104) (lf 7969786155846221561878) (lf 4899151881)) (node (lf 1417261) (lf 14362001432) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 13691076684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 747674506507681800) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5436219409) (lf 100064886997046) (lf 792721500716531744) (lf 5436219409)) (node (lf 12416606357) (lf 8855473069064303984668) (lf 12416606357) (lf 12416606357)) (node (lf 47834326425623) (lf 1080990361923174502) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 765703198936973320) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029725442067) (lf 963886877550231636) (lf 7453340380972290916390) (lf 50029725442067)) (node (lf 106115691372703) (lf 116560447045686) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 137998641971220) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 7231799293808627335180) (lf 3326229) (lf 3326229))) (node (node (lf 87045020344130017658339344) (lf 16107233392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687883331) (lf 1008911876761583680) (lf 56630687883331) (lf 56630687883331)) (node (lf 129757741859012) (lf 138001058676774) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178833) (lf 7969669061156398088212) (lf 3178833) (lf 3178833)))) (node (node (node (lf 42334217674757) (lf 9329000472) (lf 8781650060673777647638) (lf 42334217674757)) (node (lf 1062946280693907596) (lf 1117024657037197336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 1026937270387376212) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 101165002031112) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 9060433978) (lf 91264163037220) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 7379562415175108132908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 16845283408) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1071950177184858120) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 1008923970718318603) (lf 7969786166841337839658) (lf 15944730714125)) (node (lf 141300197744825) (lf 900825483422728250) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 7010483400919983849484) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 900814488306286616) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 112163608428616) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857387704486) (lf 1130534359763107882) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359067) (lf 7969714097152671875092) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 747678906701889556) (lf 155653)) (node (lf 6644129827) (lf 11543085080) (lf 6644129827) (lf 6644129827)) (node (lf 5973352521) (lf 116561655005256) (lf 5973352521) (lf 5973352521)) (node (lf 8121016421) (lf 855780694478536752) (lf 8121016421) (lf 8121016421))) (node (node (lf 81000834017453136398098442) (lf 774704907143184412) (lf 7231844337501482516506) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 774704903854850076) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 126458065109076) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 999880487445102600) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980732527781374738436) (lf 9329000506) (lf 792726996127137828) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 87969184874504) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020074998952721350716) (lf 972874282441244680) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85837127663780156267462668) (lf 117657073172566) (lf 8781505956480817807402) (lf 85837127663780156267462668)) (node (lf 141300197630113) (lf 12885426234) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913148743045081579550) (lf 1130491477735243802) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227943) (lf 7969714092754625363980) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3359091) (lf 999880487445594132) (lf 1335431)) (node (lf 1035927981061849222) (lf 1116998268757737496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 9150666034429723279432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991345) (lf 138004682702958) (lf 991345) (lf 991345))) (node (node (lf 647199) (lf 1116978478555529244) (lf 7010528444612839030810) (lf 647199)) (node (lf 12819226791) (lf 105563585773596) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 131955757547606) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 855768595756695560) (lf 1007699) (lf 1007699))) (node (node (lf 84023517438318590189256710) (lf 12886007872) (lf 972881979022753828) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 116559775957036) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297449857048) (lf 1130485979237498892) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3187075) (lf 909834881834975240) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 1026943869671735392) (lf 999903583229689918) (lf 2214846487)) (node (lf 1613893) (lf 737338) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 1130496975696117792) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 972859988789985302) (lf 10000375941)) (node (lf 58827831894059) (lf 963886874261880856) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947140) (lf 123158993305676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 138002265931850) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581133446) (lf 11543830572) (lf 765699900402073632) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 116558702215196) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510599237781) (lf 131956428636256) (lf 121510599237781) (lf 121510599237781)) (node (lf 958565) (lf 91262015537160) (lf 958565) (lf 958565))) (node (node (lf 18143619751945) (lf 954875280517398604) (lf 8781415882289246978086) (lf 18143619751945)) (node (lf 35738356244535) (lf 131952938975276) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 1130485979774369812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1117019160485757030) (lf 972885277557702724) (lf 12819095703)) (node (lf 125908377247941) (lf 109964048269376) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 138000520839204) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 8191327223218675843084) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 109960491499544) (lf 999900282413105174) (lf 352267)) (node (lf 59926403964941) (lf 1080987063388209176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8855401042256591503444) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 76970511663112) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1204243) (lf 1035927979182309430) (lf 882793493264105504) (lf 1204243)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 16107044970) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988264583256) (lf 91264834125832) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 91264834388006) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 123157516910646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 1130488178931875862) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 6125012663782550487052) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954589) (lf 16644137080) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 126456722931776) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 137999850012710) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 693635711173345300) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 7010555462912068419604) (lf 155659)) (node (lf 12013887651) (lf 6040272920) (lf 12013887651) (lf 12013887651)) (node (lf 14497161412) (lf 13422510152) (lf 14497161412) (lf 14497161412)) (node (lf 7584145481) (lf 1130514568956166192) (lf 7584145481) (lf 7584145481))) (node (node (lf 95118293049477) (lf 900805696441352220) (lf 7969714100451206758426) (lf 95118293049477)) (node (lf 4228243499) (lf 900805692213379100) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 136353669906516) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 765694402843820040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408787) (lf 475147) (lf 101166881308708) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 900814490588217388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 138000118136840) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105581) (lf 12348604424) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 14362001419) (lf 855785096081817648) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 109958276907066) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1008928926440472734) (lf 1130496975293464602) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 909804095509135372) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3252619) (lf 828747003898052630) (lf 1597579)) (node (lf 2617548809) (lf 963880277192015896) (lf 2617548809) (lf 2617548809)) (node (lf 113263389532354) (lf 8265096220299510841420) (lf 113263389532354) (lf 113263389532354)) (node (lf 59930564976683) (lf 138001460625470) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302673) (lf 10470121500) (lf 765696604417376282) (lf 1302673)) (node (lf 4362477613) (lf 8265042150715703230492) (lf 4362477613) (lf 4362477613)) (node (lf 963886882651390098) (lf 1080989262411497562) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056439) (lf 999883785980035080) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 954873081225707592) (lf 107757508788260) (lf 118209782145171)) (node (lf 34638576050203) (lf 8855446056262632734764) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509769) (lf 1130494775330652172) (lf 123709622509769) (lf 123709622509769)) (node (lf 3285391) (lf 5369282568) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 1080987065200279648) (lf 122058139484230) (lf 4228112411)) (node (lf 55531042086981) (lf 126450951569466) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 138001058627616) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 85771235328007) (lf 7969741119849947774998) (lf 73735)) (node (lf 90068884532267570048622602) (lf 116555346771992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 9150611993433217990732) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 138004682096720) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 864791193073483830) (lf 6494001599448057430048) (lf 3288473613)) (node (lf 1080969475564863632) (lf 8412724189696705167388) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990910679573217428) (lf 126459138850916) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147479) (lf 104457765683208) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454868) (lf 1035940073810214988) (lf 7969786164642314584102) (lf 10330573015638421454868)) (node (lf 34638576148527) (lf 12214288438) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 1130494775867523092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 15436177510) (lf 118753162035270) (lf 1318945)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 16844898340) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 675621310382129172) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 117656804573208) (lf 882787995705966614) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 1080989262411497496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 116555346821204) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 1071933684510195720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 972865486348484640) (lf 10134659219)) (node (lf 65425170161703) (lf 864785690750566444) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 137999045009434) (lf 122610110881943) (lf 122610110881943)) (node (lf 140754200477912) (lf 792726996127137800) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 86871888846986) (lf 1117009264881107028) (lf 8781559997477323096102) (lf 86871888846986)) (node (lf 35738356162593) (lf 8855473083357955145782) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 1130496975025029142) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454621) (lf 900805692213133336) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365639) (lf 138001058709546) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 6272613642368306118676) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 475160) (lf 3691307043) (lf 3691307043)) (node (lf 14497161412) (lf 1026930673317609544) (lf 14497161412) (lf 14497161412)) (node (lf 843849) (lf 1130525564072607792) (lf 843849) (lf 843849))) (node (node (lf 7527046280383705464964) (lf 85770967400476) (lf 6272640667264605274138) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 7379562406379015110684) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 8855446079352376918102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990128) (lf 82468069883912) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295408773) (lf 918839886428602432) (lf 96762392346660) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 918828889097732140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 138001863180296) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018097) (lf 882809985133166600) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572181645) (lf 126453166162010) (lf 8781505959779352690736) (lf 121506572181645)) (node (lf 5570617411) (lf 117653784674362) (lf 5570617411) (lf 5570617411)) (node (lf 122609909481630) (lf 1130511268944838682) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457325) (lf 747674508655378444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 828750302432985110) (lf 7158066364012550996100)) (node (lf 319497) (lf 109958276907032) (lf 319497) (lf 319497)) (node (lf 113263322349706) (lf 116561923440716) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288176133265261609002) (lf 138001863278660) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433739) (lf 900814488306286603) (lf 999900282681540634) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 8412634117704157593628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974708232082422267924) (lf 868442) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056419) (lf 792721498568917000) (lf 2056419) (lf 2056419))) (node (node (lf 963870386419851398) (lf 1008916276754251848) (lf 122052099571748) (lf 963870386419851398)) (node (lf 94905178115550791936065562) (lf 8855464070661142249516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930389) (lf 138001058463756) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 111056043720712) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1035953267949748324) (lf 882809985938522174) (lf 6375858207)) (node (lf 117111747289283) (lf 16107044922) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942040) (lf 1130514567882424352) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440961) (lf 7231979437793722482700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 94567328481304) (lf 8191120063133374562326) (lf 1237127)) (node (lf 95669055742090) (lf 1008923970718318616) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 126457528238156) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 693631310173929480) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 8781415878990712094752) (lf 5435957257)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 118753161674760) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 13691314252) (lf 101166210482214) (lf 1269787)) (node (lf 11732417495893667069982) (lf 109963377180726) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810525) (lf 138001058529300) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 5903633720499123699724) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 868363) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806341) (lf 138004682096676) (lf 6778806341) (lf 6778806341)) (node (lf 3375437) (lf 7010438369321756573716) (lf 3375437) (lf 3375437)))) (node (node (node (lf 42333143965709) (lf 125353654517784) (lf 972859988790345750) (lf 42333143965709)) (node (lf 130304007577741) (lf 15435874328) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 131957436039342) (lf 81366276538376) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10403111059) (lf 105562444922938) (lf 792724797103849508) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 94565114003500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004270019068054) (lf 138000521404464) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140754200232120) (lf 909820588183601160) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 18143888236565) (lf 117656804606038) (lf 7010555475006696325162) (lf 18143888236565)) (node (lf 1441187618913386528) (lf 9150666024534118629430) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832738461) (lf 1130507970141470742) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 693631313797922828) (lf 3375389) (lf 3375389))) (node (node (lf 1008911880453079196) (lf 1080949679992307736) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5973286983) (lf 8486421118188385828936) (lf 5973286983) (lf 5973286983)) (node (lf 135805726941351) (lf 1130514568553513002) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 720657308937617428) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 999880487445512212) (lf 1335429)) (node (lf 127005875298467) (lf 1026926274868150296) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829040083011) (lf 8855473093253559795784) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121000009) (lf 16845832262) (lf 8121000009) (lf 8121000009))) (node (node (lf 253969) (lf 1035913685262712860) (lf 7453232287984164061210) (lf 253969)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 125358687682646) (lf 6107603027) (lf 6107603027)) (node (lf 1007735) (lf 999881586956746760) (lf 1007735) (lf 1007735))) (node (node (lf 30238650343447) (lf 105562445135936) (lf 104465953177636) (lf 30238650343447)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 138003205521416) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952513) (lf 972881979022753800) (lf 17248952513) (lf 17248952513))) (node (node (lf 990878240020267148) (lf 136348770959450) (lf 8191327243009885143088) (lf 990878240020267148)) (node (lf 15235326147) (lf 125351037190202) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1130525562596212762) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 828755799320117260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 7969714098252183502870) (lf 1409392645)) (node (lf 401417) (lf 1008918473160097816) (lf 401417) (lf 401417)) (node (lf 42336231399437) (lf 13690945612) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 138002265882694) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 909811792493494298) (lf 1695879)) (node (lf 132504104607917) (lf 8412670146501176623132) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 125359358771296) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859763) (lf 87965628104712) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346069) (lf 1035937874786959432) (lf 7010528451209908797478) (lf 48929945346069)) (node (lf 4362575917) (lf 126455380754476) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570708) (lf 1130514566540247052) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227913) (lf 999917870841004040) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 15301640203) (lf 999903577189695550) (lf 14966595743)) (node (lf 125907840344261) (lf 7896107289032050409536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909216) (lf 1130525562998865952) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3547567) (lf 909804095912099852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 9328607256) (lf 8191147084731138834454) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 737304) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 9150666036628746534988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 765688905285599240) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 8781442900588476366880) (lf 10805715085)) (node (lf 1507506) (lf 126454307012636) (lf 1507506) (lf 1507506)) (node (lf 65427317907527) (lf 15435907174) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 792724797103849480) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 116557561413716) (lf 8191210143922015158310) (lf 50031738724379)) (node (lf 864796144030826654) (lf 8855401025763917086774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869853) (lf 1130514567077117972) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 7453160222693544607756) (lf 3162391) (lf 3162391))) (node (node (lf 87046200935750735069642768) (lf 16107044875) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98530627489893313900199942) (lf 8855446067257749012544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15839568098) (lf 1130507971215212582) (lf 15839568098) (lf 15839568098)) (node (lf 3211601) (lf 8191029990041315360788) (lf 3211601) (lf 3211601)))) (node (node (node (lf 42334217805837) (lf 136348502523928) (lf 6125039693076896153626) (lf 42334217805837)) (node (lf 129753983303820) (lf 16107044888) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040714443) (lf 8855464092651374805076) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946257) (lf 855765297221763080) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 9328869434) (lf 91264834125860) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8412580083304722071596) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 137998104625160) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 101166881308680) (lf 1007675) (lf 1007675))) (node (node (lf 18143888187405) (lf 1026938371845161046) (lf 909828291207708714) (lf 18143888187405)) (node (lf 106115691323553) (lf 105559156588602) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034719) (lf 137998776270870) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178785) (lf 7231844329804901122060) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 954857684640038936) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 7896161336625625464904) (lf 5436416069) (lf 5436416069)) (node (lf 135255434215590) (lf 101166881873968) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391835) (lf 8191075026037589147668) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 747678907372978196) (lf 286725)) (node (lf 11476983971) (lf 12214255640) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 8265105225299742343240) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913040457) (lf 1130507971886301232) (lf 6913040457) (lf 6913040457))) (node (node (lf 86321394720901) (lf 819740903148535836) (lf 720660607472500762) (lf 86321394720901)) (node (lf 4228259887) (lf 9150359765465805717532) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 14227947604) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194609) (lf 720658405899026440) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182981046451145187332) (lf 131950724382778) (lf 855777391849848868) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 137999446966280) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 1071953475719790600) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 1080981567373705302) (lf 7453367404769078444074) (lf 85837127663781805736230924)) (node (lf 1153027620231119024) (lf 109957203165242) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025162959) (lf 137999044345882) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 765688905285795852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3391859) (lf 5903651740395191353366) (lf 1597575)) (node (lf 1035927981531652230) (lf 12885426200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 131954818023496) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925769) (lf 1130511271360757822) (lf 925769) (lf 925769))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 7231889373497756303386) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 7527172387765978988572) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 84667093172232) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 12885426187) (lf 999903577189629988) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 117659287601196) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622509781) (lf 1130488178260787212) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 107757508788232) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 107764488208452) (lf 4228128799)) (node (lf 46734412161093) (lf 15033172026) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738332016672) (lf 792721503199559712) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440955) (lf 765688907835981836) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 6494001593950499291158) (lf 13221601413)) (node (lf 58827831861283) (lf 1008922871206674456) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947084) (lf 8486529206778466173004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 1130525565817438282) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 11543085067) (lf 855771894291660832) (lf 1187857)) (node (lf 1080961229026328720) (lf 9150548916650155622428) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 136354475212896) (lf 119311307415701) (lf 119311307415701)) (node (lf 958549) (lf 93461307228168) (lf 958549) (lf 958549))) (node (node (lf 48930482233365) (lf 112159514902604) (lf 828759099599880230) (lf 48930482233365)) (node (lf 35738356244527) (lf 136350985551916) (lf 35738356244527) (lf 35738356244527)) (node (lf 51133398212635) (lf 1130488178797658132) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1117019160754192486) (lf 909834882237677636) (lf 14966579351)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 16845832228) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 8781623033578455236620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 112159514787864) (lf 7969849206241004863510) (lf 614411)) (node (lf 26941055082509) (lf 1117015860944044056) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 909804095508938760) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 100064887128118) (lf 87966299504672) (lf 1543675923)) (node (lf 34638307680295) (lf 136349911810076) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110882003) (lf 16643981418) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956299961) (lf 972868784883023880) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590957989897410068490) (lf 116557561544788) (lf 972868784883286054) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 8486529194683838267446) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820701) (lf 1130491477466808342) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 6272586616372495335436) (lf 3375385) (lf 3375385))) (node (node (lf 123708011454623) (lf 819740897712504856) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 12885770304) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 1130525563401519142) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 7453178241490100633620) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 7969786154746709934100) (lf 286739)) (node (lf 15235113123) (lf 123151745237016) (lf 15235113123) (lf 15235113123)) (node (lf 14497161412) (lf 9150593976835685220424) (lf 14497161412) (lf 14497161412)) (node (lf 925799) (lf 138000521101360) (lf 925799) (lf 925799))) (node (node (lf 112711552966797) (lf 918820095219302428) (lf 765696601867190298) (lf 112711552966797)) (node (lf 7449468971) (lf 85767947239452) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 1008923970718351446) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 792716001010696200) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537312389) (lf 1138746) (lf 855780690384781348) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 109962706092076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 138000520839176) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105565) (lf 12348686344) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230797) (lf 14362435670) (lf 855780690921766960) (lf 121506572230797)) (node (lf 1597507) (lf 13422362682) (lf 1597507) (lf 1597507)) (node (lf 123160269340830) (lf 1130500273828397082) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244331) (lf 972854491231846412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3375481) (lf 7010456384819777716246) (lf 1335443)) (node (lf 319525) (lf 109957203165208) (lf 319525) (lf 319525)) (node (lf 927853687049044106) (lf 8486457149184428113996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801067) (lf 1130525565012131902) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 94567328596012) (lf 7969759136447480545306) (lf 1433745)) (node (lf 7583703085) (lf 9150485866255372320796) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 15301640282) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 87963346403336) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 954873077803057163) (lf 5369282596) (lf 819742003734659206)) (node (lf 32439015923739) (lf 9150593961442522431532) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930391) (lf 765688910721662988) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 118753161953288) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 15033491552) (lf 118759604551760) (lf 6375596059)) (node (lf 112713432342723) (lf 15435874362) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025179297) (lf 1130507970812559392) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 136348770959367) (lf 8191102048734865047574) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1080980466318344216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 125358016593996) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 1130534363252768862) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 7969741125347505913888) (lf 5435957261)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 1080989262411546724) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 4697915400) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 112159515033676) (lf 855785095410728998) (lf 10330573011789929414664)) (node (lf 34638576148511) (lf 7379562420672666271798) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608357357961290) (lf 1130496974890811412) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 666609716033650700) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793625) (lf 131950724382826) (lf 122052099571782) (lf 53328528793625)) (node (lf 7822338331541218279556) (lf 7896161332227578953792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 138002265882660) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 6124994653782087483412) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1663115) (lf 9328869400) (lf 82468741365782) (lf 1663115)) (node (lf 97318390292621) (lf 1117018059967332376) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 14227816532) (lf 5302214727) (lf 5302214727)) (node (lf 131957436235982) (lf 675621309442588680) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403094675) (lf 12214919222) (lf 1071944679627030560) (lf 10403094675)) (node (lf 65425170161687) (lf 900814488306401324) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568621101266) (lf 137999447662624) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140754200477880) (lf 101166478606344) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85772310036618) (lf 14228185172) (lf 972868784883367974) (lf 85772310036618)) (node (lf 1441187619047702576) (lf 126456051843126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 792716006044074006) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7231817308207136849932) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 1026906483658555416) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852103) (lf 7822338331533634011208) (lf 48933703852103) (lf 48933703852103)) (node (lf 65428391780423) (lf 1130507971483648042) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359063) (lf 6493974571253223391252) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 882786896194338836) (lf 1106053)) (node (lf 3691372583) (lf 900825483422728216) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 8855464086054305038408) (lf 1663051) (lf 1663051)) (node (lf 8121098341) (lf 1130534360165761072) (lf 8121098341) (lf 8121098341))) (node (node (lf 7527046286980976582794) (lf 85771235835932) (lf 828753601236353050) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 864776896402423836) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 9150593984532266614870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1153054011731837104) (lf 909809593067159560) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 954848892909928580) (lf 954868683179196480) (lf 972874282441244708) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 8855355984270085161004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 16844898312) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 104458302767112) (lf 17249018081) (lf 17249018081))) (node (node (lf 720662262378037388) (lf 9329000538) (lf 96762392526896) (lf 720662262378037388)) (node (lf 6644359235) (lf 1008923970718318650) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 137999044624410) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7453232280287582666764) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3506553) (lf 7010483406417541988374) (lf 872488965)) (node (lf 3288637449) (lf 1080973869248479256) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 8855401037858544992332) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 1130522266879852612) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695883) (lf 954857688331354156) (lf 8191210137324945391642) (lf 1695883)) (node (lf 106114751783085) (lf 8855355975473992138780) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726246480931749908) (lf 16107044954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 101165807435784) (lf 2056403) (lf 2056403))) (node (node (lf 7896026205551422750854) (lf 1008916277022687304) (lf 999917870841004068) (lf 7896026205551422750854)) (node (lf 4362575931) (lf 9150611975841031946284) (lf 4362575931) (lf 4362575931)) (node (lf 136903762026697) (lf 1130507969470382092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 999910174259494920) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 125353654567012) (lf 7969876249829001691198) (lf 10805829787)) (node (lf 125907840311491) (lf 16643981370) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 87968782614560) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473729) (lf 7453367388276404027404) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 100064618266648) (lf 8781415873493153955862) (lf 1368199)) (node (lf 94569476931722) (lf 1080981565829988376) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 1080976068272013388) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 720652908340805640) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 828759099197227040) (lf 3288604689)) (node (lf 12282388643) (lf 123155772080156) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 131956697071716) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 122052099211272) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 13690830859) (lf 999900283486847014) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 112162400469046) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321755) (lf 1130507970007253012) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 675616912335618060) (lf 3195157) (lf 3195157))) (node (node (lf 53328528744465) (lf 1138794) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412670172896167501956) (lf 12885639232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778560549) (lf 1130496976098770982) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 675621312663830548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217707533) (lf 126452897726488) (lf 999881586957221910) (lf 42334217707533)) (node (lf 96768634470540) (lf 131948912394264) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731143) (lf 123159530176596) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 747678904554258440) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 112159514787898) (lf 101166210138148) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1116987273641410604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621101206) (lf 138001460928574) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056315) (lf 972870983906312200) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236557) (lf 117657073041494) (lf 792726997603581994) (lf 18143888236557)) (node (lf 106115691389105) (lf 131953610063926) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008927826794610844) (lf 1130511268676403222) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440925) (lf 7969687071156861091852) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079184) (lf 10469212184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964745) (lf 918844282260521032) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255904018658) (lf 138000118448170) (lf 135255904018658) (lf 135255904018658)) (node (lf 3539287) (lf 7453205263087864905748) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 909808493958610964) (lf 1597573)) (node (lf 127005875364007) (lf 1035933474257109016) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 9150620998433449492552) (lf 58829979623499) (lf 58829979623499)) (node (lf 991333) (lf 138002266783818) (lf 991333) (lf 991333))) (node (node (lf 253963) (lf 85771235967004) (lf 8191102050933888303130) (lf 253963)) (node (lf 11745452199) (lf 864776897476165660) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 720660604922314760) (lf 974947) (lf 974947))) (node (node (lf 47830836387863) (lf 1026926277485690944) (lf 12348604452) (lf 47830836387863)) (node (lf 16711688377) (lf 8412670155297269645356) (lf 16711688377) (lf 16711688377)) (node (lf 53332287234073) (lf 138003608223752) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 999903577189629960) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489035404) (lf 1106010) (lf 104465953243198) (lf 990879889489035404)) (node (lf 14161633475) (lf 126450683035706) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 1130534358689366042) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 7010528436916257636364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 8191075027137100775446) (lf 2483134469)) (node (lf 1400875) (lf 1080976068271767576) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 8412724216084984234060) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742797) (lf 16844980294) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 94567328989228) (lf 7969903251635556663322) (lf 1433759)) (node (lf 132503030833297) (lf 8486457122796149047324) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 126458870415456) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 87966299193352) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 109960491778120) (lf 765703200816054310) (lf 18143619768329)) (node (lf 4362575901) (lf 1080958476085968940) (lf 4362575901) (lf 4362575901)) (node (lf 1117012018962530504) (lf 137998105182220) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 15301959780) (lf 972881979022901310) (lf 10671579287)) (node (lf 125908377215173) (lf 900825484630753344) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214430691488) (lf 1130534359092019232) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3162439) (lf 7969903243938975268876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 105562444922904) (lf 855785094336987158) (lf 1138699)) (node (lf 26941055131661) (lf 1026943867054456856) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 131955086458956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929895) (lf 792710503452475400) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 855785095008075808) (lf 11879456909)) (node (lf 12349489300) (lf 1080949679992946716) (lf 12349489300) (lf 12349489300)) (node (lf 52232641372183) (lf 9150666050922397696102) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 101166210138120) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1008922873824018516) (lf 882796791127900198) (lf 50031738740763)) (node (lf 105565935550638) (lf 117659958689846) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510321749) (lf 137998642053140) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 675616915288408076) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 16107266160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369781444) (lf 1130511269750145062) (lf 15369781444) (lf 15369781444)) (node (lf 3244369) (lf 6125012668180596998164) (lf 3244369) (lf 3244369)))) (node (node (node (lf 80999653353768227677749252) (lf 1105944) (lf 6272613645666841002010) (lf 80999653353768227677749252)) (node (lf 129754184654988) (lf 16643981336) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 7584211025) (lf 81368558239752) (lf 7584211025) (lf 7584211025))) (node (node (lf 1220629) (lf 123154631229498) (lf 972868784883023908) (lf 1220629)) (node (lf 101717107957911) (lf 8486367059599694495788) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 137998641561608) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 855780690384781320) (lf 893021) (lf 893021))) (node (node (lf 33537319477269) (lf 1035945571099918422) (lf 7231979454286396899370) (lf 33537319477269)) (node (lf 106115288670369) (lf 1035933474257109050) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001951) (lf 1130522263792844822) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211553) (lf 720652910891106316) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 1008900880973791256) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 135255904018598) (lf 101166881923120) (lf 135255904018598) (lf 135255904018598)) (node (lf 3440987) (lf 792714901499183124) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 828755799856988180) (lf 548869)) (node (lf 12013854883) (lf 105557411708952) (lf 12013854883) (lf 12013854883)) (node (lf 5436416009) (lf 9150548940839411433544) (lf 5436416009) (lf 5436416009)) (node (lf 843877) (lf 1130511270421233712) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 7453205266386399789082) (lf 95118293082253)) (node (lf 7449485359) (lf 100066027552796) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 9150666041026793046100) (lf 53331750395977) (lf 53331750395977)) (node (lf 7583965233) (lf 82465788182536) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312403) (lf 136348770959418) (lf 909820588183601188) (lf 10537312403)) (node (lf 100617327796375) (lf 7822320301741961707564) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 16844619784) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056429) (lf 104465953177608) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397525) (lf 1117010364392734806) (lf 1071950177185087530) (lf 88521223397525)) (node (lf 1153027620231119008) (lf 1026930672914726970) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025162911) (lf 1130494776270176282) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 792710503452672012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3473779) (lf 6125012669280108625942) (lf 1204363)) (node (lf 8486322024707295297670) (lf 918844280247222296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 136352864600136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991305) (lf 138001460543550) (lf 991305) (lf 991305))) (node (node (lf 1187979) (lf 10470088732) (lf 765696603746287642) (lf 1187979)) (node (lf 16040583343) (lf 7822320292945868685340) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1035951066443415642) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 909811792090447880) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 918844280247222283) (lf 1071961172301299748) (lf 84023517546408279848181766)) (node (lf 34638576115755) (lf 94565114265644) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441764553) (lf 1130491476795719692) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 972885277557686280) (lf 3219847) (lf 3219847))) (node (node (lf 6375612447) (lf 1035951068926492768) (lf 12348686406) (lf 6375612447)) (node (lf 55530505183301) (lf 1117018059967332410) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 792721503602212896) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506491) (lf 7969759128750899150860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 828753600967917590) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1026937269984591896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1026932872340865100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1130534361910591562) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140957193) (lf 11543863340) (lf 972865486348124192) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 117658213859356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330671253) (lf 8855473108646722584676) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 96760244764680) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 1008918476045942860) (lf 7010555472807673069606) (lf 48929945329673)) (node (lf 35738356244511) (lf 900819985864540214) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909905947) (lf 1130491477332590612) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 15436144742) (lf 972885277557784644) (lf 14966841503)) (node (lf 125907840311429) (lf 8412634137495366893632) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 138001460477988) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 5682272796012252938260) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 116557292929048) (lf 8191210135125922136086) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 15033171992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 117661971955796) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 76971182751752) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812111379) (lf 1080963975456096310) (lf 972865486348402720) (lf 1812111379)) (node (lf 34638307680279) (lf 8855256905078282829868) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 136355548954736) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 999890383049900040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421711769747) (lf 1080980467862077524) (lf 999890383050162214) (lf 87421711769747)) (node (lf 1581121) (lf 8855464076158700388406) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 137998775910422) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 6493947545257412608012) (lf 3490073) (lf 3490073))) (node (node (lf 106113677893777) (lf 85765799510040) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964805) (lf 9150666030031676768320) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719)) (node (lf 3473749) (lf 693635711844433940) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3539297) (lf 855785094202769428) (lf 548883)) (node (lf 6778363941) (lf 131948912001048) (lf 6778363941) (lf 6778363941)) (node (lf 1646788) (lf 123158724870216) (lf 1646788) (lf 1646788)) (node (lf 8121016393) (lf 972874284387729456) (lf 8121016393) (lf 8121016393))) (node (node (lf 6346382602072256233604) (lf 954848892238331932) (lf 792718200034066458) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1116978477548388380) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487368) (lf 117654858448982) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140753663541484) (lf 101165136265224) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670533) (lf 900825487650652224) (lf 96761721258020) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7822338316140471222316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 16845832200) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 118759604551688) (lf 1941725) (lf 1941725))) (node (node (lf 88521223348365) (lf 123154631229530) (lf 855780691592855600) (lf 88521223348365)) (node (lf 4765294659) (lf 13690830906) (lf 4765294659) (lf 4765294659)) (node (lf 123160269275294) (lf 138001058578458) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 828753600296828940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3408249) (lf 8191048005539336503318) (lf 1597587)) (node (lf 3288653833) (lf 1008916274136809496) (lf 3288653833) (lf 3288653833)) (node (lf 113263389532298) (lf 8855392030659290234956) (lf 113263389532298) (lf 113263389532298)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 864785695783780396) (lf 792718202181648410) (lf 1695889)) (node (lf 62126769446957) (lf 109961632350236) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 15435874394) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 747685501624123400) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 963880280480464968) (lf 122052099489828) (lf 963857191810515078)) (node (lf 94905178124558541550665770) (lf 123156845821996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043081) (lf 1130496974353940492) (lf 136903762043081) (lf 136903762043081)) (node (lf 3350935) (lf 122052099489800) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 15033171979) (lf 122058139484240) (lf 4228112407)) (node (lf 117111478853827) (lf 131948912394298) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961569) (lf 1130511269347491872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375425) (lf 7969786150348663422988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 1105931) (lf 828755799991205910) (lf 319495)) (node (lf 96218878664867) (lf 1117009263874179096) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 1035940071595622476) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 666609712007053320) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731785) (lf 918834388870463542) (lf 8191102054232423186464) (lf 2214731785)) (node (lf 1499315) (lf 1008892085552283676) (lf 1499315) (lf 1499315)) (node (lf 990909030104334484) (lf 1117018059967381604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 111055640756232) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454856) (lf 1080976070084001868) (lf 101166210400294) (lf 10330573015638421454856)) (node (lf 96111964126363120197550110) (lf 105565330604086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961242) (lf 792714906532446228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 136348770959466) (lf 999917870841004112) (lf 35736342732825)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1035953273856082082) (lf 16844980260) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293515) (lf 6493929535256949604372) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155085) (lf 123154362794008) (lf 999881586957139990) (lf 1155085)) (node (lf 130304007577771) (lf 15301640216) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 8486511196778003169364) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235950) (lf 693635708220506120) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013707411) (lf 12214255627) (lf 8191327234213792120864) (lf 12013707411)) (node (lf 65424633159703) (lf 918828887084318764) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 137999850315814) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153058410315055288) (lf 855777391849848840) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86871821664394) (lf 14227767307) (lf 999890383050244134) (lf 86871821664394)) (node (lf 1441187619047702560) (lf 1080963973644107830) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832804045) (lf 1130500273559961622) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 693631313126834188) (lf 3244315) (lf 3244315))) (node (node (lf 864779649745649808) (lf 1035913683047514136) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436416071) (lf 8265060189303468556360) (lf 5436416071) (lf 5436416071)) (node (lf 61029808136231) (lf 1130511270018580522) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 828750302298767380) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 81369229738004) (lf 1138821)) (node (lf 6912663591) (lf 954868679756480536) (lf 6912663591) (lf 6912663591)) (node (lf 58829174317131) (lf 9150611991234194735176) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584129097) (lf 104465953628222) (lf 7584129097) (lf 7584129097))) (node (node (lf 7527046286980775231620) (lf 1008892087766876188) (lf 7010510430214329516058) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 123159664394326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140753663541424) (lf 82468740972552) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1237015) (lf 954868683447631936) (lf 999895880608120868) (lf 1237015)) (node (lf 12953526455) (lf 9150503889449974857772) (lf 12953526455) (lf 12953526455)) (node (lf 48933972287513) (lf 138002265882632) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018049) (lf 909831583300042760) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084564) (lf 131950724382810) (lf 972874282441424944) (lf 990879889489084564)) (node (lf 13624713411) (lf 14362001466) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051153) (lf 1130514567479771162) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309873) (lf 7969741114352389636108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7453205264187376533526) (lf 1409359877)) (node (lf 401445) (lf 1117002666804314136) (lf 401445) (lf 401445)) (node (lf 44535388921925) (lf 117661435084876) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1130525565414785092) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 94567328858156) (lf 7453367395972985421850) (lf 1302663)) (node (lf 132503030849709) (lf 112160655638556) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400518164) (lf 16643981402) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 855771894291628040) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768341) (lf 1026930672914726923) (lf 6494019617145101828134) (lf 18143619768341)) (node (lf 4094124077) (lf 125355869110316) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930377) (lf 1130511268005314572) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 118753162035208) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 1080989264223535204) (lf 8191237178713918963774) (lf 10805829783)) (node (lf 125908377182403) (lf 7527172407557188288576) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191840) (lf 137999447359520) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506497) (lf 909804095509413900) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677860873) (lf 100059182202891) (lf 7010555464011580047382) (lf 1677860873)) (node (lf 95668988559498) (lf 1117010363385823256) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062970472097464516) (lf 1117004865827848268) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 76968229961736) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 100064618561590) (lf 7010555469509138186272) (lf 5436088337)) (node (lf 12282388627) (lf 125354795368476) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 136354743648356) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 130849265975304) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437539397651) (lf 13691347020) (lf 855775193363628070) (lf 32437539397651)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869909) (lf 1130511268542185492) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 6124994649384040972300) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 1117024658312331376) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 1130500274633703462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 675621313334919188) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42333143932933) (lf 126453166161944) (lf 8191327228716233981974) (lf 42333143932933)) (node (lf 129754184655018) (lf 868376) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 792714901499052040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013756563) (lf 116557561364538) (lf 855775192826560548) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 11543199788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951382) (lf 138002266234954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007723) (lf 999892582073188360) (lf 1007723) (lf 1007723))) (node (node (lf 33537319477275) (lf 1008923973335646294) (lf 7453277332776530870314) (lf 33537319477275)) (node (lf 106115691389089) (lf 136351656640566) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 137998776188950) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 6272613637970259607564) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 94561892663320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4899528713) (lf 9150503904843137646664) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846502) (lf 1130525563669954602) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342681) (lf 720657309608706068) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 8191264177221939052564) (lf 1138823)) (node (lf 819750800901554310) (lf 105560230330392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 126457259802696) (lf 58829979607107) (lf 58829979607107)) (node (lf 827465) (lf 16845832272) (lf 827465) (lf 827465))) (node (node (lf 385035) (lf 1080949681536499740) (lf 6494019610548032061466) (lf 385035)) (node (lf 12819226795) (lf 8855301932278463594524) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 14362165334) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 747682203089190920) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 1035933476740448320) (lf 12348686372) (lf 47832447000599)) (node (lf 136352328261814) (lf 954857686116761644) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 138004682096648) (lf 66526963769369) (lf 66526963769369)) (node (lf 1157561459784024256) (lf 1071961172301299720) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1302559) (lf 737291) (lf 104465953325118) (lf 1302559)) (node (lf 15235375299) (lf 7114276922) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 137999446999072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 7231889365801174908940) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 765694402843934742) (lf 4630683653)) (node (lf 58827026571307) (lf 1117004865827602456) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928551710733) (lf 8486511192379956658252) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 138003608223814) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 1080958477897957420) (lf 1071941381092147226) (lf 1695903)) (node (lf 132504104607889) (lf 8855392004271011168284) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 15033253984) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126035161941164210) (lf 972865486348091400) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 48930482233367) (lf 1117002667811340360) (lf 7453250308979743342630) (lf 48930482233367)) (node (lf 4094009373) (lf 11543593004) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570696) (lf 1130525561656688652) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1080990363466727526) (lf 999903577189777470) (lf 12819095707)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 137999849668644) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 8191264172823892541452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 109960223064088) (lf 101165136740374) (lf 106507)) (node (lf 33538124898341) (lf 1035951066443415576) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 855760899175186440) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 1026920779927552054) (lf 972878685319921696) (lf 11879587985)) (node (lf 1458324) (lf 10469851164) (lf 1458324) (lf 1458324)) (node (lf 103367511432038939215151174) (lf 131956831289446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 855775192826560520) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738707987) (lf 1008922874092453972) (lf 882796791798988838) (lf 50031738707987)) (node (lf 105565935550622) (lf 12214550582) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321741) (lf 1130525562193559572) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 5903651734897633214476) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 16644104312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768226848774) (lf 125357211287616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757741859012) (lf 137999849930790) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 6272586620770541846548) (lf 3342673) (lf 3342673)))) (node (node (node (lf 81000833945388945089052676) (lf 196619) (lf 828750302701420570) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 774704901707366428) (lf 1433647) (lf 1433647)) (node (lf 130856783569098) (lf 125358553464916) (lf 130856783569098) (lf 130856783569098)) (node (lf 7584210993) (lf 81369229328392) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190542357) (lf 125353654517818) (lf 999890383049900068) (lf 46731190542357)) (node (lf 105015777091751) (lf 8855301941074556616748) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 137998775795720) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 96761721257992) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280084) (lf 1035945568885194763) (lf 855777392386883626) (lf 85837127663781805736280084)) (node (lf 141300197695665) (lf 105560230330426) (lf 141300197695665) (lf 141300197695665)) (node (lf 52232909938767) (lf 1130525562327777302) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 7453205258689818394636) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 1026915279751708696) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8412670170690432434248) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 138001058758704) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 81368558370836) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p35965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa438191e510454b0632e8cb2a57f20e43c552bd83d60e2a95dc749106e1cfa95cc04501254ade23884751c751cbe3e280a50e5e1d4a394c729256b1d3405252b3814a0f743a692b190561f02957c04f00a2377a956c39109ba0f82955c02d04ad4aa614f8256a51349b46d44a8388ea3822395c62f0722152421347278e564a2493387230e4e2a0c6f552998ebe0482699c46b1be92c9e07180e924e6362a541ca830e461cac3939289164e34ca159c2b301492c9e12e87070e0a1a5470f868116852a0e391872b1bfe1c9e94492670546015438482ff24ea0d9410f80b1017e067c0e381bf006207e40cc843325321c9c6d48d8d1a62370c6f48e131c1605d42a4826115051c9e02692a9164e1c9c12d825d1a512c9e0268b271b994aa638481991a5e37046c58da31be637dc13281750a922a0a94cc1c30162499c94c8d6aa54f1e5c052472d8e5a0292952c82b0ebd4a8e26e8d708f2f1d7c415874c8e5b1d3c907812085671d44159872d0f2d4a8694f8d9b0362358a94fc1a9035a35fa94ec62f1af14a6e03080631b1549fe033818f24bd49ae41b875a8e571cac15180550d6e49ac10f5261a4c21cda711c4dd02511cae38382a300ce4a5c13b8723003600b40189273253a02ac05f819f038e06e4049808f086610d40b8872b0386388a395c02d24e607e438382a3252e09dc031828d253601343958b271b1a384c70580e908ee1524317842524fe058a3b8c81b0ee12c9e11a825b1a2e1c9e146806308e218bc59382490f161c9c3a580a501aa360c2a48dba8e57370c6c28d9f1ba2373407480d50e554a76151836505fe37146ff82351a1d4a6e38382a3252e09dc94c836505fe0c246b85299805a49cc01880bf038e070c2198d6f1ace358c6bc8d7f04b618bc2a48b269c47388c6b5526b85fe0b6a928c7050156036c9284dc99b92341c1f58dca9c47368c6f48d8b1bee37cc06a828700c203a4395c4770a921caa391c70724d61c8c033928f0546388c13b9297840a095a711d28f2522388a94ac5e307c14a4e1b381d8a5230dd417f835ca51f374c6f3822b1a3d4a361b382e306b94a2e1518310a4db062493c47238e4602c49364723a4d61c1c391827aa4db49ac944829924da0d82932c8390ed91c8e6a0926b25124a046de80c924ca0a6402f825904ae374c0168031007a49cc6ce817500fa1cfc391876b25160d8405f81c7038610cc7268d811c8e03a42a48162a51749ac93692898e0e09f2943c22f1bcd47de21a844f1c8238e4725805108ce0e3c1f292831c9a11e42c785930b2a134c8fb5285906e1ef2941c46700a206b405287490e9a1c8c39487d90f8212442bc83da8f9b20e43a5472b82c61db43b887270e561d2c3e680a500121082940c1b905320dec1b0526ba4d6388a93fc77110361f3293ec36101860d9c23181d924f70294930877aa4f301a40b5525b8d6e1aac02980550622496a93bc0ab058149d60dc837706c149ce0df835ea4e303ac096526ba4ea49cc18b926b24ce37e41b080ab058249c293ad26b24ce37e414c9270a4e749ac9338df906ba0dd4938ce1504b6374a937c1d902021df441c8754a4d749ac9388e23062e49bc1b25271a4d60d84937c2a30532379c70a82291ba549ae35a86ab038e070c7268d8124d63902936c3751c4549ae27b84dd1649499e0359266a41701b49055269860204b23c3c787014a1cb43a85267853e094a932c19f0342068c6ce8d8124c701a4079816ea4c320dc3a4525f8086023a92ec4731c81496e05b80b906c9496611a8dd2a4af02ac92ac0ad06c9494e18c86eca4a30e2c1b0524f8e121ad41de84c886bf01a40b7435d86be02f41ae524d87721e7e2b784c88e671ccc3cf524b8a521bba924c20704121afa913c573244d1b8e25887e90dc61cc63988834a48f15840e885a082ff056c0bf5231a4621e82367c6cf07ae137a922c2cf05b9490e36c83190ddd490640587310f6e0dba3d7c7130dd51cd639a87aea47f1284294923aa47b12842b8923b8222132a91cc7af0f3321243cc52378fc620fc40352358d821b8a17ac11f05e91dd63ba87e590661f923fcc7f910921dca3b3c7310ecd48ce42487f8a4632124416522f83d616f2916c7e10fdb21243f65229a4521afa915c2bf0572030a914c02d005e173a044c573011207a40cc522783ce02240cc52258da6141c911c11f09c1488614e8250a43f15bc32983c308ad487629987150dd5486e2cf9219906220cc40452178bb21c3c2645215803200bc1e643f387e63cdc1f78f2c87e7100c1f98f2aa42702bc05f81f0a4231f0c907c81b0ec1483605a80bb0065482e23c8432a4131b5c2c452078d1e1a6414d920588fa030a901c0f1095548062b5845ca3ff1c5c37951fd81d604520fbc56b08c107ce0fb80ab03e547ee29b86f2a3f3037c1be82c8a3ef0f6c24891f58f7a19d641b87d889eb0a6c33a44ef89ea1abc27751f38e0a1c242de458d9a2e152468e45898b1a02fc2c451f18e060db441e883f0f6147be366851f0dc547b62b98710a3d7156437c841d0c7a47a62a691e78e061fe48f2c8491075478e13391e18e061e4c4108842a3bf195c8eec56b0e21476e36086cb0a1a1b8a8ecc6b90d5e17ec2fa82a5043d475e36086cd0dc5475625184a50065474e37d82cd06860cd419751d18aaa1be42bc849d0a99) (ReplayFast.packedGroup 6 0x37342198dcb071a0e5c26e8dc907b54a5605f80bd016e02c471484331c4e00c41c684dd252a089a9cfc4dd172d4e7611c8dc0a7370b8c9c680bd016e012c11285e3255a4e6611c8dcaa72f02fc05e80b70162012c2198d7700620e341cb82271aea178c9cac3eb07b94e4e2f18220a723166c24b538f86a619e41b382c8a71b498c11c8d66a717033c06a8da8a71308bc6e1c22b1b854e1623b925ca6ff06d411581c126fe498c0df86b70d56084418a9384a70f1e043b0819f0162012c09e8121024e038c2bc816d02e2076a9c2cd9f0e121c146e88dcf0b72166c5b15383819e034c6db537b833e02c4025813d02420764071937aa6ff06fc9bf82e90456371a9c0c36704b20b029bfd26326fb08ac6b3537b82e205b29bcc46908e638f2949ce0505d235ba3adc19f015602f4383827b1b3e4a4c1604661834649e4034816f01da1c240e5819d01ba038c0b8828903fe018c090875b0ec220dc40d877b0e9e1e140ed80a504321654034816f0042118c33080c30b1e0a6c92e8e4ca6230a6498847cd802602943e68724a6ef03ac16e478f90061e3a9bac30126554dce14d8676a6db4db46ce5371886637329b7c0fd05bd4db61958df8a6d703ac93453698f5a1f129b3c06704da094a95dd2bb01494d9697b8dd6a6c71d2c0525361814a125c33a8748a6bf0a6c347535d819e031c6d0930d1a554d6e07380e51b0e498c6b45359a6aa37029abcde9065638129aac06b265d4d4e9988372a6a31adc16d532582724c929a7c2ff07111cee02580c70e75354e09c8d529a9300dc6a4473b80fa016c39d8742a69b03a4090534b8656091a9a4c555093a15e42a7534381be4d0a9a3c1bf268b0a641b05343836a0d7c010802d24c601a435b86ab25020c5414b822101864cfc164534180c6091a99fc6690e0a1c1c347416b80d21c2414b82c1015603740b5835f01da067299ec33b05560dca94bd33700d21adc94b81b502d6061c16f5309852a095a94bc57f252e0c5c98447a3907e1e8a99dc04b019e068c0ec8121254a1dfa99cc06902d61c241af80ed033a01bc9319338a6134cdc931857f0d6e1aac984830ea6731d546a193258286359294bd3370afe29dc93180690d6e1aac38393392676050c09e8d43264a4a5c6b7533ba4c601a435b86ab0e0e36a46b281391a8e4bd494bd27f01da0c540b7829701564a5c13d82c0a67308d46cf813d1acd4cde99a8d008e8f1eb43a34d859b0e08ac6c2533584723612999d2811b194cc641887b2a65f081414e8256a4f70fac6c95261852e087a6dcc703105e20fc41e457f8afe4c7a6bec3f10f430294930805a8aff1e845d8932f00d2498c93f80ed02da0d7c0b88187033e070453b857f16e21aac35a811f09ee327a2bfcdb91afa348c6b28d7f19fe017c064804b00b215fc64f8c210a5632fc2cd8d7a8aff4c5c5b8834b196615e42bf927b03b936e66dc8d65029233fa6dcc141027e34126becd7d1b7204f468d532f8f424c5c98d932f1ac629dc680813d1b1e360c1be932d1b194cbe02980eb025a04c40db81c51b06366c9978cbf0b363662997c7090e0a16dc2958d0114ee016461046e38d82126c28c85570dc51cc639887e8a43348642d0532d846a3612995c37506b91e863d08bb0a63f1adc16f52db8d6e4c226a2d2db1bad1fee41f87fa8f431e845f289d113aa1adc98f8a7705be03f49958d9106ee35146c1813d1a014cae07692f502da4c9c0c38dad027a344298fc6b7263e3862994c2b106d91e8637a833516e20b3419887a1109220143f0836706ba386499381171b2233d435586b5063e4ca42bb8a77023e32cc64f84f10a5214bc27c852d190a308465f849b0aae12bc0eb83fb0b4d4ca60348e2d038205bc0768d5514ee04e46884831906620c2993cd9124c635ca6a2d3250386498c180812d01d63512992cd6325ea350a991cd712643498c6c747e3907e1f8a98fc2dd25ea363a98ec4331c514c5e1b3931717612ebe3408baea6374c5c5bf531986ea363a98bcb7106862f9239ac36d0e6a1e8298ac1eb07114c4e38287070d294c3e034930ea62306fc1b2530f84aa094c01680bd06bd4c360da926ca4c706f4931527f80d249fa985c069006a00dc69a8d5524ff03b40c5816c9a43036c93f4755827a04e46a3926d1a411ce63aa88390e714c2697a82dca60f362c3178d968b1b163468053058916107472153038e0a1c1c23e93018d3219ca97fc0e925a94bf614082831ba9388e23e858e964f01346fb8df1164e06c471152fb88e6377a97cc1c306020d9297bc2351b7d4bd60769272a5e708dc11d8d06a5e302ac058925ea5df4bbc9788d2102e63492978c17b02ea3512977cd471b0605e4693526980a6070c93442b38cde19dc33c846305654b2e9658d6303423592976c19f1b4606840d18d8b24c635aa975c2a925d51e2641b8788a5d74b7c96d52e983fe17bc10c52e790561e0a972cd6b1a9a342c971c13902414b8606880cb19f54b7e114822f1a0d1cee415873aa5b71c9c96d52dd8c5e378296dcdbf046a342296cc13d03b14b5e2358de2a5ab0134052879702514b4e26984dd0b263792968c0d901494b3e42487a0a59b02fc1b240d581aa034468252cb834606a46c152c982e2058a963c6b70d5606e493a831106c94b166f085ef1c754b0e41c8740a3cb361c2f78d949047)) (q (ReplayFast.packedGroup 6 0x9dc9784d33a6aa37a4145832b17460d542a482e31c16197e2198031043d11de35586b5036e06ec6b784f7273e384a176c0bf017a1c1438393010cbe049c3a293552536012c39393bb26f2197c92c847705d90da61958b8285db049c3a2935525361c9c9dd819f009602943a7881b0f560bb41a88369046a4d621b4c12706564cb2176c74526aa1c9c9dd865f024e4a6c0cf80bf0162012c9d282ed1b3a36f49b681b70376360472680e924ba02943a5874d107220ac3b687c102ca152472384331c820e341cb84dd07b60fac71c42ed8096049c3a2865f0e4e4d549dd93a506d24a6c0cf80bf01624f2469986290c5e18b423b80a50e9a20ac3e082ed1b064d6c6cb81b70866358c6ca838d072e137493d83daa5f702fc058804b1c8a10cc71f838d072e4e5223bd39b08ee4ef2176c32b1746197c093874526aa4a6c0cf804b0d561bd435a80a50e961d343a788391056206c3b687c10f560d5417193cf272e06dc0dd82ed01d205842ad82e7093a4bea9cbd3550e0e367c13b825b15ed0bb63a293971af10b9e17682e710454f3e05f80b10d661c1c3618cf7175210bc21993cb876a177a699d29b033e1aac35a8da31b1634cc0db81bb014a35ac6fb874d01d220ac3af8df109ba13dc0948343172d4f2694d819f266e4c5c17193c91b4634cc0db81bb1ad637dc07492d509ba37c29e4c32b17614ef623a81bb1c7d4e969aa929b26f34e346d68d911c5e37b471681b71ae603a49d29295833e4de4052874d10561f0494a82e31c4e4dc626e92d4a6371d149aa8ded024e4a6c05f80b1009600e40fe801304920e34317931c8cbf4f2c15893c10e8a02fc05e86730e4e1c140e5838927960ab49aa93bb024e1c1c9e4865f1b3a37e413b93bca53320ac94c465f8e8a02fc05e80b7016208d432f821f26b24c6c018862f26e1197e093874526aa4a6c0cf804b0cbe02943a7881b0f560b8c1a9465f8cbe2f929e6c2ab17d14cee09e933aa7971d1405f80bd278219cc393870503960e245f4836b279308d46e353c7827a4d329e2d2b71c8211b472353c39c5a07146b953c18e0a1c1c34c53bf8e9202929dec36b06562baa9ddd3ab050a37b29dcc407092d4ede1f88496a76b0cac5cc53b3a7660a441498ddaa767379c1478e2ea763379c1158dd2a70f4e1c6f25395a72a38da9d7cd87045e36329d6c22b1a514ea62f7939485d717bc6f142e585d60b9441153a79b5a36cc195862f0a922e7a9d2c5490c5e32ca9bed37d1ad14e8e05e80b103f207fc12b8d6aa73711d46d8538d8376071c6d6538b8222133a412c83f104a1aa29c3c22b1ba14dfe0ff832b26bb0964123535b9b3606ec6c1532596be0d0c5d152fb89ee2e5a6e2c25925e11df61158dc48edf03a4030876f02c11c860938d9101d2018409e80cf017e02c4025805b0e6e20dc3908013071a10cc71483911c4d1dbe3b7876d105620e43af877d02464a9e0ed8dbf89a616542c449798686284a3a2c233047236fa1a4c5e30ced049e0cf80bf017a02c435b86ab24c606fc0e081b526fe4e341a48127062a4d746ed8de51b424e8c9d28dd5261e095c12c802d006205b421981711bc201944bc836b16be375c9c39367103634ac3a2807c92f304f49d1935d03b24cec3c0935b1036352c3a2927f00fa34aa093d38d036a0704931935525f61d6c9bc81268eb71c2435587050d6a018c6d18df109ba13dc2dc8df50b3625e2093d2fb271a06d40e09263024e4d546d187090d561c1435a85b91bea13dc6f8859b09ba325a093d38d036a06fc931819f0162012c9cd8127264a04f46d693a71a8e0a2c01a80ed014a05b43a48171106e1cfc03e82611b3d049e9cd8349271a06fc0cf804b024e000c985812105164a9a093d39b25f60d249c681bf033e02fc05e80b70162012c093816d005a00bc071843302421d8440d874f0f86029414582211c52178c9568e26824f06d43ad938b037e1d6c9d5817125f60d240a99297033e012c052874f2752206c09387ab04ba09041aa8e04a7570a2c1408e048eb74bec9c68153252e06d40e081bf24c6067c02587090d561c1435a875b27364ea4052828b048636b42dc8e2b09ee389c5cac59b09ba2e529d4c349271a06d40cf804b0e9a1d3c415881b0ebe048407293a7270e296a9d3cd2724fe351a9cdc1b527051d6e0b8935502a64a5c0da819f009601bc0638127047e09840528749106e1dec3ad4127818e4bec1a4938d037e067c025807d0e861d0441588390ebe1d2c09380a509ba4dee1458e26a5f74d541a4938d036a07040df819f015602f4058804b1c5a36ec6fb80cf027a018c14592fb014a1d243a6883710561cfc3bd875f26f604841b3836b01c6000c0728e1302da357c160817124fe096403e8d3ea5f7070471f84671c910d261a481c1047237421a4d38d26fe06d40df819f017e02f4058804b27364d746ed8da1027a4bec9d193a51baa4c3c12b8259005a00c40b684331b7e05c46f08065069220e43a0807d1a564d9c11a8dd686931d2c3be80a5069207629d2d37f27464bec9c681b51b4204f40df8ddb26ba067c0258063051602943a488370e6e016c2038de2a74700d401b8d2b24fe352a9cdd37904724e6a9d0c2931bf14e6e9cd87c110561d340da81bf033e012c9ac8dc71b3e018c14580cf01494e6e9c6939b0472372605f80b10096) (q (ReplayFast.packedGroup 6 0xcac9c08165001a039c1238d5704b20114047465f9b4605cc6a644d982ee05c4093874526aa4a6c9ad819f00961c849bc80a50e9620e43c5876d015602c426c832b02ca36bc007800d274e091c12c808f27aa0fc469e44d982e2049c3a2935525364d6c0cf804b0e424de40528749106e1f6439b80ab016237d46d183f102ea34bc02180911b8210d401c849103a2016a0bbc171024e1d149aa929b26b6067c025872126f202943a588390f16056c6d78177000a00e46a48dc11a5237141234177824e1d149aa929b26b6067c025872126f202943a488370e6e1c24382865f0b2a16e40e284d902ee36dc6b28d4719f30fc409c805a82ef156c0ac81270e8a4d5494d935b033e012c3909379014a1d34415875f02e64d746a1849d02ed136638287090cbe16e40e285950e8a4d54093929b0e424de49ad819f009602943a588390f16056c3a6882b1b5e156c0ac81710ebe1d2441b87d9015602c49d393df1b3e13640bb8db71a4e0fc404882e7886a12420bbc1270e8a4d5494d935b033e012c3909379014a1d34415875f0e9220dc3bd87370dea05dc09e934d00b6077c17183f1262e392c6fa8cf90c5218b4173465f8e8a4d54093929b0e424de49ad819f009602943a588390f16056c3a6882b1b5e05640b8875f0cbe07142c484d31b3e4d746b28d4727c304e4091535d82e647f46a14d9f824e1d149aa929b033e4f7c8fe8d271b464d746cf53df9ad6348c6b3935da5e207f49ae51fd809604f40914daf82ea368c6cf81fd04c2091a32fc72126b6049c3a293552536067c0259379014a056c0ac81710e9620e43c58725068202fc05b80b10e121c1c35a81c91b5e05cc0ba93df01d64e9c32f93db23fa13241d98433006611740fc92f1002609641c882471be54f7e6ae8d5f27bb166c5d2465f8e8a02fc05e80b701621c2435b870701d64e9c08a82db098a4f6c181865f08ad4f6e05f80ab016210bc0488d3b0a9234fa9d3c74526aa1c849bc935b05da049c94d819f015602f405b8047008634bc9c08d369b5f1d149aa872126f20d049ad82ed024e4a6c0cf80bf015602f405b80b11b7a368c6dd9381274e36bc9ecc39708654f5e26d8822a7ab049c3a2935525364d6c0cf804b0e424de4052874f10361eac3a6882b0f820bb405580bd016e0f749e9c5e3069f089416082e306ce0d3a9c0c04b014a1d3c40d87ab0e9a20ac3e0874b10721e2c1f5838f07ba178c110822503f20b8c1239381069d4f4600d8220a79f35fc6af8d3f01d205e40b053c98d6a15dc35584f717462e5c2a493bd89ba35e29d2c74526aa049c9d0d297260e36729cdc62f084d1dbe093874526aa362c0cf804b038a35ac09e934d0ede0d0c0ec5397833e06dc0dd8d6b1bee13749cac5490b054de614593a0a6db1d3441587c1071a00c402583eb27260f729b0c2e3043d4d6e39092fb88ea119c7254b87827a1dba390c74526aa049c05f80b10d661c1c390847308da119c7248df51b32390c0e383f7086638ac1cb832b081e17647198b870baa373a390c721017e02f433986790cee178c093874526aa4a6c0cf80b100960fdc9ac935b25f64d841ef83dd09ba0e341c884331af206dc6d95361a536067c05f80b10f821f0c415881b0e9a1d84052828b1b46362c6fa81b7092635ac21a80e909ba10bc0948df3069615245d152fb809602c405f819f0e8a4d54093929b017a19dc2f1872107ee4d64339867926c206ec6fb92fb1c914d869ad804b016202fc0cf874526aa049c94d80bd0cee178c39083f726b219cc33c8da31b6e4bee1458497014a16543a9936925f54d6e02580b1017e067c3a29355024e4a6c05e86770bc61c841fb93590ce619e49b0935b092e165497d87c10f8620ac40d874d0ec202941458d8b1bee07142c48d6b09a604f40748122a5f7012c1ef83dd09a60e442c492faa6c3012c05880bf033e1d149aa8127253602f433b85e30e420fdc9ac86730cf24e449adc2391b9d4d663ee87df10561eb43e0875307ba02941c6839105164cb62198df2a5934a6c6c58d990516166c9b0472185da1d1409387211b224a446c7472185da02fc05e86730cf219dc2f181270e8a4d5494d819f0162012c1fb872124f64cb46d68e2b036e35cc07484dd07be1ef43df883710721f643b68493092e10d42ca842f1c3238a41be8549259207ca996c2ed0e8a4a440dc8daaa4f74e3471681b91b751c861fb80bf017a19cc33c86770bc6067c025927b0aee071c9e18e2b027a03a439083dd0f7a1f0c41b881b0fb21d8424b8dbf02451c8600380110e4149ee176874524f638b498ed2911c4149ee1fb80bf017a19cc33c86770bc6067c025931d038649ec0748476a63b02fc0588e2b0b36125c3ee882b0f820f741c68391263949ee0e582ed0e8a049c0e48da9a52235c223bc04b027a49ea176c745024e067c05f80bd00960bb46c684771c0a06e40e181c70e4e36a46b78e130cee04f407485e31c120fdc239927b89ba048c90883de88ef0bb405f80bd0e0a1c1c23b8a832602385223bc2ed08ee382292ec62f176138e619f88229a670a2c195800f0022059420f824c88ef049c3a2935525360bb46f4828b033e012c052874f10361eac09382ed1b1a1d149aa8de90656067c05f80bd016e02c4025870708ee36a46998e13038a35bc09e876f02e205cc0ba8d511a62) (ReplayFast.packedGroup 6 0x49d47104d9f9b3e0184996806d08f610bc2198435071a4c6c13f82a71c564a0c713531b8e0e4cb4036847b085e1c24219839708c2009498d44779b4637c46fa8d6b08e60fc423b532d9b3e1524928815f02b6049c3908e29054e0d941b082e306ce4cec6d992751c39367e2a4832b1b3e008c00f8025017202ec12b932ca4a349449b68e2d054e4dee97c8e20a6db0cac6fb935d80d64d6e9979386a4a3014c6cf935b1c4e0a9c093836125f21524384870725de01b423d842f0866030c3398397057e4944230535b8a92014c6cf92ef00da11ec2178433086a0e349ad827f054e4a54715535b8e0e1524977806d08f610bc3848433072e1184029931b824e1c1433980c3262f037434c52ef9c520a9c97c8e1c9b3f152419592ef1be201ac9978d9f25e301ac1508257006211ec21952ef86564a32953c2a11be94a362a481270e121c1c93d806d08f610bc219843500620e341cb8461251a4a546fa82a104ad4a56030928381a60fc4941528d84fe0a14061825701ba37a293dcdf31ba301ac9978d9f9bc2055e1158dcc824f049c0ab80d31b3e36626e4d3551be9367e6cf815701a638f26e2ce4d09ba36026b3c6b50d5613dc6b34d9f8d6a367c0dd86ab036e13dc0dc815701a61d149aa8df51af638ac195939f1c9136a626e8b929b3f4e0c0ab4d75865605926a1d2911bd534de9aa8dea970f0cac5d1476f8ea60292395c32b24b91c866bf85491af10bb69bd93551be10726720846b1c79067e2328e4a82ef4de49464157a732049c3a293552536067c025872126b6055c6ce8d8b0ede0a34052415785da055c5d182ed02ae1cac0bb819f009634dc0e481c7271a2e1c6b941c985da1cac9ad8721024e1d149aa929b033e012c0e487231a8602941468dd101d235aa6a1cd3705da35d269bc2ed0e564d6c39081591a6e071c6e88d4285db1cac0bb87210e8a4d5435586b5039606e40dd927b1bda38bc6e28d7309ee1374714862f0a92323a0abc1570e5605dc9ad8721024e1d149aa929b033e012c6e482ed014a4a5435586b509ee07246cf872285db1cac0bb82ed024e1d149aa929b033e1d2c41c876d02c603a46d48d729b93055c395817726b61c84093874526aa4a6c0cf804b02be37240528dd1252b071c946cded051a38ba6e8c74526aa049c0cf80bf0162012c0e48723051a368c6b58df709ba15248fe8df30ec210cc40d838d072e1f0c1ed83eb1bdd37260bb819f0e921d3441b882b0ef61d7c6ba8577038e4e349e1813d254e47f26bac74d10561d7c3a488370ef61cac1768745024e067c02581c9252236ac6ba813d03b24a349a64d758e564d6c3a280bf017a02dc0588d7f0a9235e4219936d072e35d2395c17726b61c84093874526aa4a6c0cf804b022e070c9e18ded1c5e0a34052874b10721f246e2872b1c513716093874526aa4a6c9ad819f009605dc3908e2f1bda0a3405280bf017a02dc0588dc188664db41cb8e2482af05dc39081270e8a4d5494d804b0d561ad40ad81571b82072c0db81b9037649ec6b984f71bda38bc26e828d191e18bc94a4dc19a6e071c3908d370e46070c3a293550d561ad427b8d431b3f0a346b3cd6b1bee351e26e8c909a8734dc0e182ed0e8a4a449ad812726aa4a6c0cf804b014a1d34415875f1b5635c48fe84dd1c4134de0b8817726b61c84093874526aa4a6c0cf804b1bda38bc6d6828d02e605d40528d551a6a1d2c97888391b8e0964392878b263505de9ad8721024e1d149aa929b033e012c9bc80a50e961d343a788391056206c3b6878b0f8220043b78177036e06ec6ab8d371b3e05846a3800d01ce03a41238d4304b234846b382611a45367e0dd81b70e8a4d5405f80b100960cac9cb8df51ad637dc6f983f109ba10cc1c683da9aaf2e8c1958d6b1bee13742c14d3782e2049c3a2935525364d6c0cf804b0e424de4052876f02ee06ec0db874d10561f043a588390f161db40ad8d471a6e355c6e08dc504b2091c6cf81fd1acd371605f80ab01621c24383808f012a0074022843308ad370635a86ab09ee4f3c9cf8d229b5f0b8c1aa4d578d6a1aac27b806f02f24f3c9cf8d429a6f02dc05e80ab033e1d14093935525360bb49ad872126f2012c052876f02ee06dc0dd8d4727021d3441587c10e9620e43c580bf01621c243838d57274e4f7c9ed8d9f04b24bc469b93d908b9367e093874526aa4a6c123824b03fa374c6e8862f1b91355e05e874505da1c84093935525364d6c0cf804b26f202943b7817701561c1c037827b1aae07941604d57824e1d149aa929b26b6067c025872126f202943b781770e9e206c3d581f306ce0d426a3c6b50d5613dc6b5939f1bed1dbe9ad87210e8a049c05f80bd016e02c49d2843326da0e5c6c94177824e1d149aa929b26b6067c025872126f202943a7881b10021d34415875f0e9220dc3bd81771aae37d46d18d470ede37dc2cd85809aaf05dc093874526aa4a6c9ad819f00961c849bc80a50e9620e43c5876d06560584007800d048e09641fb93d49a9313142a04d4782ee049c3a2935525364d6c0cf804b0e424de4052874d10561d7c3a488370fb21dec05f80b11bea368c1f8876f1bee15242cd8df30922136621a842e82ef049c3a2935525364d6c0cf804b0e424de4052874b10721e2c3b682ed015602f405b80b102e205dc26c92ef0cbe)))) (q (q (ReplayFast.packedGroup 6 0x4f5495c844f26ce4e1a678cde30bde38f2413c7231c5d1ca61a98d9f270a06b4030804b1bf237546f68291104e47dc3948cf0904f367c6fc8dd5052237c4172806d018210bc2198435071a209a678c75f024e0d941718b271ad64be46f5435385ca01b41a980c104fe10bc2198435071a374c9aa8cf09ba70b940368353018210cc0188dd3052a4e9c12a53ad81a2034c70653a79b3e1aac17286b30bfe01b42198397085e4a549c3c7090e0a1c1c2308695011a4eb40ad8bb1175a19745d952959bce08bc70a4dd385ca01b41a980c108660e34217843504fe33c66f88827a52a37d21a9c2e51b3e47dc6e993551be24d549bc806d0a86151c2a48df5064602bc9c34323a6aa37d49c28061035a012c9bc80a50e9e206c3d58df90e0a1c1c19183290d2a4e9c6f44329a6aa4de41a883670e0a1c1c34782c886474d546fa83f1270a01840d6804b26f202943a88803103a1d3c40d87ab0e9a20ac3e08749106e1f646fc8cf10dea1c14383832906464f3c2f185eb0bda1aa4413882110320d4c34a8de90d02338c249863d0c690d4e02a806d044a0884171803106a610c41b38435059219e424953cf8cce199431c8394a3ef034406380d31bea38349b38d3c9ba7367c1a093b30d560b9435985ff00da4e140d6806100961c1438380a50e9220dc39f8dd323ee094c12b8259006210c421a93cf02b62ec45d6865d17661a549b392b927ab00d404053cf886a096402580a50e9220dc39f86ab0d6617fc382870701064ae49b3808d0d2a4eb65718adf0cba2b6a95cd3ad1a5547de6cf938500c206b41a093b3009602943a88803103a1d3441587c10d561acc2ff85430a8e1bd46f88cf11baa17bc66d8bad0cca0ca419186391bea0e5602583f126f60f7c1ca93d69ba701b403081271bf2094c12b8259006210c46e9843523ee00e40408d409ba34ae472342e59b3e15241728dd11be64f3c71482a305324a0a9e7c5491c86391c382870706564f5414b93cea7ab1524723832b25731acc35585ff24a34b145d64dd181664cbc14a928285cb152472180d31b3e391c2a18547270a06b40308127009649446e88df3051a02943a5874d0e9e20e4415881b0f161d7c3d582e500aa4ae471483650e4e0b8c18492810e424f1c6d952b99c86391c38287070656243406192b901be4f3e34a8e0b274f1a045d952b99c861c2438285b927ba36ca172c1271bc20b947148e3706c10b966f081ff051a33dc0d680610dea0cac123824d06a20d5431f833b0c5a0b92928cd9f08fd38de1178e1d06ea382a6cfd2511b3e01b423d842f086638fc21a838d072e38dc1f58e492572119c06986730cee19e42f1849323ea4dea6cfd2511b3e4ae614d82a52791367e9288e49024e367c95c8df7274e06ac94f81a11c5a36ec1b2928106124f26709822f1bc94e9e33b85e324a2391409393a51c5a0d949d38e3f26bb1194025839126b94e9633b85e308ca034c030804b051602943a5874d107220ac3b6878b0f8234cc71f937b80964d761f883dca57349449ae4d9fa4a2391472480b5015e38fc9d28e2d26b637dc6cf937b253d367e093836106ca0fc49288e45072211940698d9f00c2012c9d383dd0bc619bc33c92b90502384c9e1c3751c414ae623280a50e921d2c41b88390fb21e2c95c53a785c6391423280d300c2012c3e087c31056206c3a68761014a0a041448e131bca4a041848dbb278e1c829d2d2511c7e0fc41c880af016a11940698d9f00c2012c0d5935b1bee0a2c05287490e961d3441b883910561f643c587c107ba178c33786792573124c21a841d086e10e41258e371a7e096495c4e07809611cc3948e06a73303440638d309c0f012c3e083dd07d637741178e06a70f10bc2198435071a4a52928d251054a0a6c13f80c101661524941842f086610d41c69386a72f06b4030804b01a611a494a80a51c621d241fe883727071f64249536d9bc64bbe1178e0ca5074c5c7055251824e1c24382870725de19cc928806d085e4a0c2194e3387d638ca928d2ef0ce6367c9288549024e1c243828e291c860d849e0928124b616e46d9859b11f94c5e1178de0a4b748ac1ba925aa5df367c928854908f638ec97793c8a4a3049c38487050e0e4944036847b085e10cc3399283804a0e5c98b80c2a4a34944145936d0a9206b46cf806100961c8472180e901a611a405287490e961d3441b883910561f643b6878b0f8205849c18e4308d202d405d80af1c760fc49469283048d49462a4927b24a201b423d802508654db60298d9f024e1c24382870724a20a2c9b6806d08f610bc21980c30ce60e5c98bd31708c14e1e9c393939bbe4e361178e08a70f4a546e7cdcf0456378a9b6c549035a01840258e4301a611a405287490e9a20dc41587d90f824db49c1c6730cee19e42f18e3b270311a4069804b07e2125c2bc83dea6db01842a48e4301a606b40258469014a1d3441587c10e9620e43c5876d00a6049c05a80af1c760fc4946824725060584071800f265b0f6c98dc4d3025d4a3602581f9002207fc1ee93931bc14a0e0b887090e0e0964941808f012a011422b52838e121c1c22e8d3b00f62e3a92fc171015e02d40b981751ab6497c69d52518a9249ec978928d1be1367e0ad815f24a2367c94182a726da38b2941cd7f024e4db4716836506c20b8c1b3933b1b76) (ReplayFast.packedGroup 6 0x8bc6f452b99c4a38ec953c4651c79389623684671c85381e142828f1bad374e382870705424c026d8c12708fa164c269804b24f60e441f083db0bc60fc495386769b5f11f46cfc6b30d5634fe14d85fb0ced1996074835185d24b520eecd9f03ba0d4469f83951c5a0d4e1a98664872b36bc03081ab06560e526d7c0d31c910e5672683951c263924480c7050e0e1a0434a8bb2872b0e547268e3f08ea0a3402580a50e9a20ac3e08783120201543a7881b0f560a5c7248db126f6178c6d782249b630a5c036838d086602bc19449019c9a0a3471f8475024e012c35986ab1bca17fc0ff85ef043224041ef82e305d2134c0998d7e9a7f07741a88d3f1bed0e561ca8e3e9a7f01b49ad439587e239221a8cd9f03ba39347228351019e03440638dbb1c2634fc9408e2d08320e5267ac5ff19db17bc5d54419852a4d9a1a8cd9f03ba39141a88e2d083219966f2931d0e4d10660ee835386a6049c14c93c306c10d466cf81dd1c9a0d449aa83958e5637da1a8cd9f03ba393423880610356012c14980a50e9620e43c58de506a237dc317832b03fe09321a8c1dd1bca367c726847100c206ac0258293014a0d441a9c22f1c250d46035874b10721c943a488370e7e0774030804b052a4d9c12982571a7e09640fc803505cb4f5403e841902b3056400941dd9b3e0b941a9839506a2077406780d31c56199c39341dd86a6367c172839506a2209c1469385035a018402580a50e921d343a888371056200c3ec87c1103a07743938e051c4e38ac331c6810a8e198a0eecd9f270a01840d6835305ca0e541a88827051a012c052874d10561f043a488370fb2077464287090e0a2ec46d8854780da012c1f885430cba19922a1c3f100da012c71241dd80c206b414685430a8e056c196832503ba3216715867ba522387a0eec297009602943a488370ef6049c6e9804b014a1d2441b87d90e9a20ac3e0829700da0fc40ee85ed0bd60d54332c497092615e421a83db071a10c21aac6ab0dea1c1432e867b1842208c36086c519ea339464292910a6a1bba0eec3f1009602943a488370ef61d3441587c10ea2200c40e86f519e24f3c1ef836719ea15e40ee928119d90d460d6806106560d5414b93ad06aa0a5c14593850096029470387490e9a1d3c41b882b10361f643e087ab06a10d561aa805714250d56145823d270a012c05287490e9a1d3c41b882b10361f643e087ab06aa381c1a8c35125721c1438386950cca383295ccbb100da4e1402587050e0e1a545d9865d0d0238241f88e25a6f60f7c1c6857905cf0b9c2184e07a70a0a2c02580a50e9e206c3d587050e0e385434a83510ccb0ac45d94355a70a012c0528751100620743a7881b0f560154712835506a20b8c1b38e070e0e199433c82c901ba09ec1614e25a70a012c052874f10361eac02a8e411c960d541a882e306ce33c4703c5e3044933c602580a50e9a20ac3e08749106e1f64036937b27020e3433c84330e5302bc164439586a60b946cf83950e5233c406880d31c560a647064cf19b3e0b941a983950e52209c03680c108660e5c1c6827f270a06b4030804b014a1d3441587c119e20a649c98e070bde3512678cd9f104e012c7138ddb27523892394c06d018210cc1cb838d085e10d413f86ab0d6617fc9c281ad00c2012c1958729014a034c71e8e4b05d62eb2394c27f0d561acc2ff81ad0e9e206c3d5872906aa2eb45d8865d272e085c6f147298e9e206c3d586ab0d6617fc3948de6872b33c41ca8cf3819e03440698e2b1c1a199e9408db6872b0d4c6cf8cf1104e0a3435586b30bfe4e140d68061009602943a6882b0f064f5c9c992b9270a01840d68827051a012c0528751100620743a6882b0f821d2441b87d90a86151c37a93db0bde4e045d68667045e18e4196832519e60e529edcd451bb54f5e6cf938500c206b41a98cf1104e0a3402580a50e9a20ac3c18749106e1f6435586b30bfe1c2438293db27ae2eb45d8865d27ca36c671392811b6216e49ee53e587e217bc9c88ddb250236829ebc061035a0a3402580a50a86151c0ad832d064a4f5c9ec53e39c4e0d849efc3751c354f6e95c8e3ca7af1d2441b877b024e4f5c6e9ce271ba64a042cd8db0a7b3049c717cddb1c5e0d829ebc751100620743a6882b0f061f04146812700961bd40ff85ef279e086467a93a785c60d9295cc28d024e012c6f18e2b03fe17bc1b282e30431374e713836125020d9c0ee8db099e3367c35582e50d6617fc1a981ad00c20cac1458dd3175a4ae40698cf0a5732ec435586b30bfe2eb432e8bb30e0a1c1c34a9385009602943a4874f106e206c3ec87ab06aa0d441b3890900da049c3848707257210bc21980c3270f0e5c06e8460a5731aac35985ff175a4e1405793870bde4ae46f15387842e377a95ccbb10cba049c2f783f1092e4e442ca81f51b41374e6e980d31c95374e6f3828b0d561acc2ff9385009602943a7881b0f561ca65d6821706a90d4e6cf81270d561ad41a9872926aa37c46f682a306ca0d8439382e306120d9c9408d6b09ee368c07484dd2676056c5cb472986a61ca46e9829f052a47de6ed822f1c09374e3948d9f06a6209c172812723ee374c9d9828705220d846eb8e2f86ea37626e9c06d04ae00c4218843504a6096435586b30bfe4e140d68061009602943a488370e7e)) (q (ReplayFast.packedGroup 6 0x15141c8935d07b617ac2f684d30b1216541aa8496975703140ee815908f203040938d43175638a41b083751c392eae0ee847d0d561acc2ff80c5104e0304093862f175617bc7174d43818a077423e882702b20a3423c846301820184093804b02ba02943a6882b0f821e0c9ec81ff0bde4d7410c93a71c5105660ee847d018a05646a193550e4e37b26a1c1dd08fa0564693c0c5104e11e423186b30d5617fc3ed815d19eb2eb42f789011bad1f6e6e68743850e0a446eb41c9845e37520acc0c502b24d546a18dec82b303140ee847d104e11e4231806100961acc35585ff039249443a18159083237b46ea928105224e5c976872e82b3031469a81592502068469347438e121c1c037843908ba2e3a0e4c0c503ba118c0608061024e05740ad81c902c2056420c8ded06c20dd46f54159818a077423e882708f2118c69781591a55072606281dd08fa209c23c84631be637840acc29102b1058601a8391087201fc3a18741105620e43e087db1bb903160b080d31c7a07740b080cf018e034c69e806701a2383469f832b018a049c35986ab19ea163c7128d9f0392392c2ff842f1b6e378c22785ad0bde36c42068b889c4b015414b80c299eb077423c8cf48393367c7218e4b0c5e072269fcd3d083237d267ac16101a6031c06881dd1bde390c7068d3d08321cac6fa41c98d661aac67a8de282c30774093816108f2163c69f8e250392374471e8e338e0a1c1c23592fb1c8107260ee84791bbe07246cf938c9c4b34fc0ee812702c211e42c787050e0e11d42338e4b1c4a0a946e893009c4b11e46cf936c9b630fd41f58e349a7f0774093816108f2163c2ca859309a601b42198397071a10bc21a8db1051606ac030804b014a1d243a6883710561f643e08d3f1c6238f41fe84909ba301b42198397004a10bc3838297018603740fb4d3f8096377471983da82c305847128e3b02c238949534b7f86d62dfa0b0cdb102c234fc3958e3a9a7f05846d8828b00c206ac02580a50e9220dc3ec81dd0402390467b8d33824e163c2ca82a526060a5c71e86730cf24ee267bc2331bbd19960d580610cc9232617488c8840311f472041619b620a2c03081ab009602943a6882b0f821d2c41c832b03ba15dc09386f51a7e1cac67b82010b26134c677816107b533be1f88e4282c31e2c3b68061001e00441c98161049a091c2ad833f0c5247a2100cdb1051601840d5804b014a1d2c41c878b1a7e1cac10080550cb61d3441587c10656030472183f1251a091c12c8cef1202382a677c3f1015e030402a80610356012c052874f10361eac3a6882b0f821d2c41c876d0e9220dc3ec8cef27a64dea677c0af01820184007816102e2497c1628db30cf2484c101c595092d080669f865b1b620a2c03081ab009602943a588390f921e2c3b6832b1ba2196c35586b30bfe0cac14581ab00c21bd42a585451a6618bc211824d1756092c325800d03fe080c10085ed02c233bc71c4d3f83ba1c143838d3f25de4adc723847d25f70a9498052b79b620a2c03081ab009602943a6882b0f821d2c41c878b0eda07740938d33256e0304152859309a64d9c1ed52ef9a7e4a0c6d8828b00c206ac02580a50e9a20ac3e0874b10721e2c3b68749106e1f6419581dd1a664bbc9b64d3f9b620a2c03081ab009602943a488370fb207740938d3f052e4adc723847d0ce6163c33c8e430b2a4eda95bc0551b620a2c03081ab009602943a6882b0f821d2c41c878b0eda1d2441b87d9065607740938d33256e0fc49ae8ddd07b6178c21a841d0872134c9e889030496164c12c80af08fa024c6a04d3f83ba1acc35592fb1c8e11f469f52fb9b620a2c03081ab009602943a6882b0f821d2c41c878b0eda1d2441b87d90656077469992ef256e0a6c72552ef824e012c1f88ddd07b61074269824d0b2607fc23e8de6a56f049c0258def0b26134c1f085e30cee392a6f7c47d1c95377602583f107b636fc2484db1835607740308db11bba37bc97892fb039137be6f884671be9377609384790b26134c0368433072e0e340188341009637bc99792f104ae4ecc14a80a50e9a20ac3e092952726012c1ed83e107d617bc6ee4def824e11e42c7859500da10cc1cb838d085e10d46f88def27520fac3de88370fb212446fa4db19b624adc6d8829303560774030804b014a1d243a6874f106e20ac40d87d90f821eac97793551be637c49c7d35500960e449d4938f1bea37a434083f1092e36fc1ed53a9824e012c2c984d307b60fc46fa538f852e0e449aa80550526012c0578df507e24d741ed85e309a616242ca8225092e0b8c9c752ef9b620a4c0d593a902b24e4c14981ab1b9b4a0c030936505cb012c052874d10561f042f7935d25dd056603580610096029414a841904a6095c12c81f902b20b9471d4d2981be16f2172c74b10721c943a488370e7e01840258dcb1a7200e4172415980c2012c052874b10721c943a488370e7e34a401c822b1bc234ac1c881589a531d2c41c87250e9220dc39f8061009637346948391006a05660ac807ca7530a4c03081ab009602943a6882b0f8237cc6ea8df1272f17bc9ae8df49b6307746d88dd2a6cf0fc47254dd39bf201ac99793b09b63049c23e858f0b2a374c9aa82a50ce637c495c86791b621ef41fb88370fb2125c6fa4dd388fa36bc6e9931d9baa) (q (ReplayFast.packedGroup 6 0x38c469c8419008a37c49bf809287b308ac6e5415f818a1acc355815f1b3e17fc1ec8ddb061a209a1ecc15f1b3e4ecc1f88467018a0184093804b035602943a6874f1056206c3e0880105ce134c3a380df07b201b42198025005e030c14a812f1aad0f663a6882b0f821d2c41c87c90d561acc2ff8467018a01841ec937b0f8a4b142f7842112034e6c21c8dd5083234aa3e2c74d10561f0423380c50d561acc2ff83d926f617a46f343d987b232ba3a3c04b08ce0fc46cf874d10561f04173874b10721f243b68749106e1f6439b81ab0d561acc2ff80c50f8a1d1c036842f086610d41c6849325824dea3a3c7050e1216e41f88467018a01843a3937b258a17bc2138de51b4219749c847c58e0a1c242dc80c51c9a36f46e9859b27691d1e06280610096001c007839107b2016c0b18db303a2329a173c3db07be0e341c8854b258a391a0afc0c50d661aac0af8e2d1bb606b417388270cbf17fc186c5ef195d0b9e23380c500c2012c23d8e2907220b9c2f4935c85cf1efc3e0883910561f243a68421014a10e41448d35083237b20afc3f108ce0184093804b0356197c9d9847f014a1d243a5883710721f643b6874709a61f140af80bb016a04bc186802f0b2a0b9a0afc0bb018a049c0af47c580c206ac02580a50e9e206c40080b5018a355c9ad84dd26f91d1e3a6882b0f821d2c41c876d0e9220dc3ec8737035602bc05a83f108ce0314030812700960f6c1ef838d000e003c218805b02ca058c21a832b02e212446e9859503a217bc0f88da08cbf06ac06080bb016a119c030812700961d1c269865f014a0a2c1478de51baa137412b8d69005a04ba32fc74709a6197c23d80c107e2119c09387490e961d3441b883910561f643b687c102b24dec2f1866f0cf2125c0ee8595061b02bc05d86b70d5604cc0fa837d06191d1e23d81ab018202d41f8846700c2012c3ef80a505160a3c93d8dd50722106412983db1a5609643e284390e8e4f523efc04b0e961d3441c882b0eda1f040ac83da8cbf11ec0d58467018a018402587090e0a1c1c2dc865f014a0a2c147927b1bca37546d084190b36117469584391871197e23d80bb07e2119c062812700961d2c3a6883910561db43e0815907b64dec269815f03bb17a46f284dd1ad1057e09781ab018202d4030802d01c603ac12b816502c60cac32f415983560314030800f07220594195927a818b0314679815902be38f20acc15f02b203144808b8b03ba1c9c3ef41dd818a05640ee81270b26057c4808b8b104e11ac9aa84d300c20a5c3ef836525020b8c18485ed1be235dc14692fe9717049c3828707054a19cc713836127be1a62480c15f03ba049c0ac87df2726163c2c987090d6e1aac382829925020d841b285bd06ea13ac18847df82be03147134753814a1e5c091442b8e0a1c1c101c2a72601057e0ac80c502be080c21586670e4e38aa333c7050e0e4bea215c20302be4db2101c15f03ba049c0ac858f0b2a164c26980c500c2012c23383f104064d5417588270e4e37b4702828d0d02125c3ef87ad0ea602940ae890085d70a94175420387e2119c0af81dd024e05642c785950b26134c06280610096151441387430cce057405282030855199e35586b30bfe33d22a2c3f100960bac15391f682bf03140af8545190917b60a981a1259636b42f5c30906c915160af8297024e07740ac858f1ba24d542ca859309a60314030804b08ce0fc417588270a8a38a46f9928106ca0a346d982e30612068497f8d788a8b0314025815903ba049c2c984d30b1e16540af829707e20bac413846700c21c24382839107b61ef43e0883710561f643a68491087210742a280a502ba240c5c58e250a5634a22a2d355051a34bc4ea835581ba3892175c4670ce619dc33c85e30a89057e0ac80c503ba01840258d9f104e11d40af835505d61f04415874d014a06842f586671b5917ae9408e2a85d711d4093859309a6012c175838d0722152c9628cef07bd152e036843286ab0a446f142eb88ea049c2c984d300960bac1f0415f818a05646cf882708ea0774093858f0b2a164c269806100960fc41aa842b02be17bc2a58ddb051a4a0405281a11b41057e025815903ba049c2c984d30b1e16540628d9f104e0fc41aa842b08ea1aac35985ff00c2057c5d6454ba58a17bc03684331baa00c4984454587be47d424b442b88ea1d243a6883710561f643e0849107b60f7c21a838d08564b121aac3f1018a05646cf882708ea0774093858f0b2a164c269806100960e441ed87bd0f8220dc41587d90e9a124420e8bb102bf0574052827f05224f620acc0c503ba11f40ac8e2702be3824393832d845e377a0afc127018203149f18159818a077423e81591c56057c7068727064b08bc6f1415f824e030406281591c560d841ba8e1e82b303140ee847d104e11e4382870702b2057c34a83250e4e38a4702862f0d02338a192c1dd08fa057c69342038e9a20ac3e08749106e1f641f8804b07224d741ed85ef09a6375c2c486810405057e06281dd08f22eac0af8e29252238720afc15f018a077423e882724ba05620afcbab03ba11e406080c5024e056c0af83251c520d941b0928105c60c241b38db3267635e2192c46300c203140ee847d104e0564146804b02ba02943a6882b0f821d2441b87d9064a0cb45d583f10a96) (ReplayFast.packedGroup 6 0x2943a6882b0f820e5415985e3045e4d746f043959b86375a1a9c47b018205548fb834f82aa018402587050e0e381c191c0a502b2178c34c866e82af055432f91f682ab049c0ab815502be38f40af846308da11cc7248e431ba2163a0afc46308ce1194653858f1ba238ea0aac15502ae19ec0af42ed88fa39220afc1551c5603145c381551b92055a0aac157052e01540628061024e057c17681ab0bda4a0406f8b8b0186019c03688fb1c4e34d4714815502c10bb617687cb02ae049c14b836506120b8c1b0929125020d040af9355018a0d3c4138ba30ce6496c15d8995048222da176c15f02ae0184025832305da02943a488370fb20d4c1ca8e2726aa03140938e3f0b1e39046e88df106562e7c235c62f1c750e566998e3e86a70184025815706460bb4052846b1c4d0c8e0af815726aa0314030812700960fc4191835302ee02943a588390f920e546f688271c5a2eac2c78dd11c510e563a6882b0f821d2c41c87c90eda055c9aa80c500c2049c02583950b26163c2698dd107b633dc0078d74872b03140308e4d1bee0e545d58e4486a70fc40ab829726aa0bac1a98e2c85d70fc4093804b0b26163c269859505d50d4e0628df7274a0cac1a98e448647057c0ab829726aa0154062806100960c8c0bb80a50e9620e43e4846b1bda209c5d58e2900da3702235c15f02ae0a5c02a80c5024e11ac3a7881b1002055c9aa80c517461604195859b1b450c8e0af8157052e015406281270e121c1c19187df1b5a037c061806700da34d422e8e29170b10e44a247df8aee1f7a191c157052e057c33b85e30ce619e49aa8055018a049c191846b81be268406143238aee0fc4062806100961c2438285b9064611ac6d180a5065605641a9c8fb170a10bc21983ad081d0c8e2cd9391131e4d620afc15702be4a441918e1a869f01840258deb051a02943a6882b0ebe35c49a6813d1b550c8e0af8157024e0a5c1b2830905c60d841b38341250217b494880c500c2012c1f883230e460d3c1a984790f960a3405287490e961d3441b883910561dec3e487c10ebe2e7426985890b2a2eac6d98d79027a077a5d5c39127352e761ed800f072204a46bc47cb82ae4a4469b434f818a1aac35a857709ee4a8c648432382be055c948847d1c42057c0ab8127052e0d94184847d25020d042f69355018a01840258323069e02945d1824319650d3e23d815f02ae049c14b836506120d0494085ed00961d34415875f069e36cc6bc813d01d21374091434f8e9a20ac3e0874b10721f241f8815f02ae049c14b836506120d8405780b500aa0314030804b07224d741ed84210bc6137421a84390cde4f4469182bb01250c8e35a86ab09ee1c1438485b91b4635ac2cd84dd1919057e0af8e2702ae4d540af80c51739057e0af8157018a0184093804b07e20c8c0d581a91716209c6b984791c520e445d587cb10561f0467a432382ae4d540af8177018a018402580a506461d2c41c87c9069e38b441384791c520e445d5434f82ae4d540af817700c2012c052874f10361eac3a6882b0f821d2c41c878b0eda0c8c057829700aa0314693832b02ca003c006937b048e178c12c834e9a4f4d546fb847919ef1d3c40d87ab0e9a20ac3e08749106e1f649aa8dd3271e37ca191c3f102be055c0628061024e012c052874d10561f041918cf719eb33d470c4cf78aee1aac35a84f71a8e35ca191c061009602942bb847f015e03145c3874f1036200420a8157052e03142c1858109ae165c1914cf5852e01541819261044a00b42f1813509a60f7a0afc15726aa031423e8b8b02be33ce7138b9d970e37c25c5c1ab035a38b23efc7090e0a072c3bec59b1715057e0af815726aa37ac70c865f818a2e1a0afc47b08fa02bc0ab935500c2012c0af80a5273a0a2c11c8dc688d736b41458da282bf057c0ab83f1052e0154093874902b220dc2f187d90cde089433c8303092e1654235837d03e911ae6d68dbb1aca13743ef415f82ae4d54062806100961c2438281cb0b72057c0528ca90b3638b41458df682bf055c1f8829700aa012c3a4874d106e20ac3ec875f02b2178c33782250cf20b8c1819391278e35fa0acc74d10561f043a588390eda4d749bd81591c51055e0ab8299024e0d841ba8dd9024e055c14c836106ea1df20abcdcf08d6055c6ed815f018a2e746cf88271c4e1acc355865e973b0314030847d08f2389c4138e290bde0e449ae8bab12031efc3a3c8390f91055e0ab846b88c6119c2358d9f1c81055e0af81571b3e4ecc3a347c580d60a540614747824e164c2698d9f00c206ac02580a50e9a20ac3e082e719ed0f66036842e85cf012c1f882e682af06ac0af80c500c2012c23e8479276602943a4874b0e9a20dc41c882b0fb21f243e081571bbe37846f38391120237720abc0610356012c052874b10721f243c58749106e1cfc23c80c1016a03140ab83f1040238ec3a38425084218bc00387c482af1aac23e86b30bfe11e405d83d900c206ac02580a50e9a20ac3e0874b10721db4062812702ae0cac0b28b9d01c6003c07485ef07b64c6c6c0415780c206ac02580a50e9a20ac3e08dd30bde4d740ab4ca788d238fa642c2bd01852eae9cd84211bda10e420c8d3482bf057c67b4b8b8b7232a23e2cdf10832094c69c825901011d1e14780af016a018421a84370872))))) (q (q (q (ReplayFast.packedGroup 6 0x1941f8841f0096015c052874d10561f040ee83da865b003423e815508c6107c6c3828f0bd2015a0abc41f05360034093870902ae3644715806924f205bc01080ed02be00349938d9100d2049c0b780ed1aaa04e498592970096118c23d847d1c5238b426c8e2682af107c14d800d024e1c2419681570ec736642f5c06924f205bc01080ed02bf17ac0614157883e0cb400681270e12055c0af8d9500d249e40b78e2501da17aa0afc41f065a367a0abc29b083e0cb433986790cee178c0af828b00c60034025846707e2367c1758155014a055c3a4874d106e20ac3ec87c12702124c6cd8e45086a01a4217441f801a049c06780c701a636dc69e926d1b310cb6006847d02aa11ec23180bb016a057c14580630536049c02580a50e9a20ac3af832d0a8a107c6cc82ed24c605bc6bd80e301da197e26e93e11ab91516006812700963654931816f1aee00b407180ed1ab204e409082e324c1107e00681270096055c6cb8e4524c605bc6bc80e301da13749f08d5a865b057c031828b001a11f40aa8463009602943a588390e4a11ec05a829b083e0d246f1832d1c85107e031800d252e049c0258d951bbe38ec0b781ff083e038c0768013006e35621a4c00d08fa055423d8463016a049c0ab8d971c8a3784191d26302de35e407182e926e1057e14d800d024e1c241a4832326aa37d46c5815f00d249e40b780ed0a8a38942f5c0dd01be06722a2c00d1b16498c6b58069024e05bc0768d4d027200dc94b804b08f611f41238df7064a136620f839587e2137402d83db069f4a1439b4159801a049c6c88ded00d20562191cd9f06920a6c00680b508f611f41918325048e0554147832c8693031c0698d3e865b0194231829b001a012c052874d10561f040ab8d9905da17a493192ad1af50c9600681271b2a05646f84323801a049c6c381591ba9091e00681271b2e37cc0acd2ab02dd055e0069297083a03120aac1af036635fc9318d9a818b01941f8804b00ae02942f187490cde20dc33c938280af012c032872f26b90036062800d00ae296a006c15502ae091c00687230e4e0564186c22f25ad00360aa800d02ae118c70686670649080e1b58b7a83934c945ea4159950638520abc15502ae091c0ac8727039105661238157001a055409382a706ca080c140815905c601846f183090cce35ec71e82ed01d206a49b84247801a38ac32f8203801a3724101423da5ba379a101c00d1bc605661178157801a0554706400d82aa003423184671c663824233832c801b055400681590e4e055c0e4c22f1a89055e0aa800d02b21c9c1ca400d801a049c0ac82a706ca055c17f8e1a82b30034062815926aa33ca0acc00d02af0cb40aa8e08801b055406286b30d561c1438381590d2a0034393928f0bfe0d4c1868dd6801b0554382870702b21a5406281c926aa1f6c00681ab048d00360ac81c926aa05dc06281550e0a1c1c34a87db02ae0fc4030804b014a1d243a5883710721f643e4800d104e37b43408bab132e124c26c8e28801b05640e4935502ee018402580a50e9620e43c5876d018a055438287070d2a1f6c2f5832b001907260aa8159018a1c14383869503920d4c94341c98d561acc2ff8dd7061a38520acc15702aa1c14383820302aa055c333812702b206ac5c585930b1e134c2ca854482b30fc40aa8061009605649d580a50e9620e43b6878b039208f4195822f1bb508f60aa87050e0e1a6400641c980c2012c0aa93ab014a1d3441587c10e9620e43b6823d018a049c9ab88f902ca038c00780e907b64c6c6b7415982aa0c8c0ac8e070506376a0acc32302ae018402580a503924bc4150834902b10c8e0aa8e051bd24bc4150834e82af055406287050e0e055c9aa83230e4e1a543ed876303562e2c4138ded08f21a04714862f19611d8e062815502ae4d5419187270e0a1c1c34a87db02ee018402580a50e9620e43b6878b0ec60034195824786a6209a006c0c500c205945d0800d055a091a3edd35717451d8e38287070d2a37a42f5cdf906a71a0465a432382ae0304093847d06462e2c2f5929e864711ec23e815726aa03041f88155018a049c02586ab0d6a0c8c1b0836506ce0b8c17f830909ee0d4c3b182810bda323c1218b928ec70fc40aa8061009602943a6882b0f821d7c5ce85ed1c421f7c9de45ed9c2613746b743539bee37cc6b58391164e13743b1936907b50c8e23d80c102aa018402587050e0e0d4c9d5832286a711ec0ab935501820554030804b0e0a1c1c6f68de9050a0c8a0abc155018a1c1438383530d2a055c0d58827196a1a041ca415782aa0d4c3a180c100c2049c02580a50bda1d34415878302ae0d9494782e325d235120abc15506a61d0c0ab85ec8e871d0c94745ed82aa030405a8353263a095c0188061009602943a488370fb20e542f687db250d17b61f88431086a124c340929486a7055423e8353035a4f221a9c47d02aa4f240aa85ed047a0d4c33dd2fd0512375a1a9c5ed024e03041a9836106ce11ec1f8815500c2012c052874d10561f0433d87df1c6e37823efc061009602943a6882b0f821d2c41c87c9018a0e449ae84270bc61f2e1598241174519ee060804b1c160e441ed8dff09ba4be46b745ed86a6055403085ed0cf60a0c97b467b82aa0e522f6c0c1016a049c1b08367263a094c12c847b0096) (ReplayFast.packedGroup 6 0x49c0b780ed01c6498c00692970096055414982e71be237846bc8d5b03fe0ba409c8b4b024209043b08ae910360adc3c28b750cba0862173c069024e05bc07680e324c6003494b804b00ca11c43178dd51a9a35ac09c82e902421d8440d874f014a033c0638da324da34ba149c00d02aa01a4093816f01da038c931804b1bf2393423f8063270a1d8440d874f0642029211ec201001a049c11e806d086600bc1af8d84847b0804093823d0b26163c0ab800d252e1aac35a81dd24c6135c27982950a5616b420f9339052628e41f88cef0c5e37d2149c1272672498c0069297009636046fc8de71b7a0ba4330423d8d56055c35985ff2766080400681270096055411e806d086600bc1c6839706be364c6ce91e507d611d41ee89c90f8220ac3a6841f014908f635581570d6617fc9d98201001a4a5c09386b70d6a4f14173832524c6135c18a84f7052a08f403184d90c5e4b1472282931af11366034812702de038c931800d02aa36046e28de705d24b54190c0cf018e0c8a173c157278a00340aa93b304024a5c093804b0d6e1aac06984d900d2498c0b784d7062a038c0768295047a0c8403180a50e9a20ac3e0875f05ce11fc26e929c89b3034c9e2800d1b3a361c6cb85ef00ad135e38485ea85d700349d0420182ae003410082ed02aa0bac9aa93791c7a02ec9aa832524c602d4093816f005a038c176846324c20b8c20f8e491af637d426e806325a911ae6b5933b1b450c960068d9885d7080417682eb1c790bb606080b5001a4a5c0938def08f23664721816f0c5e00b412b8df485d71aac0ab86b30bfe080400686b51c9636646f18e490bde498c6bd84f70527137464e423d8d561acc2ff82ed05d5080623180bb016a055c00681270096034c11e820102aa0c949aa93790526498c0b7802d01c603b46f88d771ab2018c09c80a524c21d341719298864b003411e820102aa055c9d984d68403030405a800d252e080423c846b0649135e0698463018202d4093804b0526498c0b7802d01c603b412b8df11bbe35dc6ac806305d204e4396449188c6003494b804b08ee018c052874d10561d7c23f862f1bc235e41948d5a88ff012c6c08d610652379a23bc463018202d402582471baa35ac03282e9014a1e5c9724293801a365211ec0c1017602d40ab800d252e049c149926302de00b4076825726f2057c11085e3047a11e41a8839587e2034c23180c1016a012c02b82471af2356c031803702721e8211ec6b70d56055c149926302be02ec05a812702de00b4060822124c20c3c17185e304ae4de401783f101a6118c006804b02aa11fc2188435047a359c03180a50e921d3441b882b0e6e1f643e0849307ba19e400391f92672016a11ec47f001a055406080b5024e0a4c0b7802d04ae4de407680e324c6034c231804b047a018c05287490e9a20dc41587d90f821d7c2a18d7f25c6357a11ec0c1016a049c149816f005a095c9bc80d308c600340aa86b524c61aac27b847f01c637dc23b8d6b06fa13744c58cf082bf030405a812702de00b412b80ed01c6498c00692970d6e1aac18a815f08f208f41a8c1af1b0235e415ec62f1ad508f69bc80d308c6003494b804b057a0bb403180a50e9a20ac3af823d009617bc6c08d6106530ba497142bd8d561acc2ff80d308c6015c6f082bd1af1057e93186b70d560c5435985ff018202d4093816f005a095c9bc80e3005e49e40b883f101a6118c00692970096055423f8431086a0c840af8d6700c602943a488370e7e1f6424984910b362e8c1208083195e1974191cdbd24da3502190c6ab0d6617fc7268de51afe17bc15e415fa6f20fc4069800d252e012c0af82ed00c602943a4874d106e20ac3ec87c10922151c2bc8d8106a2379a176cdf90bde37520afc6ab0d6617fc9bc80d300960bac031815e85d737546b582bd85d22db2149c0d308c602bc060800d252e012c37a8ceb1b3a0a4c0ee93552536362c983862d0c5211e40aa8d9b014a1d243a6874f106e20ac40d87d90f821eac4008547065216042c18321064e165c26d84d7104507760068d8482bf02943a4874d106e20ac3ec87c10a85055e00681270e120a6c20f81571b2238ac034927902de0084076815f001a4c9c6c88069024e05bc0768d5502724c2c025846308f611f47148e2d1c4e0e441ca415785360034093870903ba1d8c0ee8157001a0c8c17582ed053619cc006812700aa38949158d9501be0af40b542ed83ba367a175c29b0ce6107c23383f11b3e0bac17643238e121c1c034806700da349422e8b851b2d0bb6006815526aa015433c841f024e012c712922b01be0af40b58d9b2592360a0eec157001a1aac35a847d09b207746cc82ed24c60c8c6bd44d9801a11f40aa8463017602d420f829b024e012c1928d9500c60a2c931816f014a35dc07180ed0e9a356441581390ebe04842a282e91bbd0776006847d08f6055c35586b503ba365c72292631af20c8e27b8d4683bb07749aa800d08fa055423180bb016a107c14d812700960c8c931816f005a038c07682210bc64d7402b87c30516206c6fb8d6b1a9a1d84196c4dd27c10c8e006933483bb003423e815508f6118c05a841f0536049c0ee8de1048e365c722828f00c60c8a0eec00d08fa055423180b50536049c196926302de00b412b81dd05160a3c6ea41dd8722)) (q (ReplayFast.packedGroup 6 0x4c646c6412580ae049c0ee806902de00b495481250146015c006929702b21c8c18682e482b304942318057014610aa092c00d252e028c02b81dd018a0a7c15382e50e464c743179316818b01a4093816f01c600b493c817124c6015c025836106ca4b1c12b836705c64ce42358063014a1d243a6883710561dec3af81d902423592051c057001a049c35b86ab05320d841b2837526420c4202bc00d024e012c09280571b223814993806924c605bc149802d005e038c07680a31c5210cc2188e270182118c23d8479086a056412b8177104e38b403181b106420292051c00d00ae4c9c6c88069024e05bc0768d550272038c010802d024a0a4c94b806505ce376c9aa8ded047a18bc41382a5014603140d88e2d02bf11f433340c58096026c05240a388da389a04dc04b0e9a20ac3af93610241015e092800d024e012c02b806d018a01549aa823d02ae057c04d80a302aa11e42c9854b085e0acc269838d072e10d493184eb1b1a36546ce8db107b636643de867505d9057e036800d024e012c35587050e0e1ad40af8e411c1236546f880d124c605bc031802f086610c42318479086a029471e86951c7e13dc3a4868106a620dc65187d90af212520afc06d024e012c35586b502c2057c93c816f052600bc07180ed086610c42318479086a13dc0cf820106420294031805f1ad637dc697926d0eb50c8602587490e9a20dc41587d90ebe0bb46bd865f1c910bb61f88681092508060258df91b0235847258063006e04e46be419f82e2003494b8e131ade17b46a88de91c1a4e7c01b813900c60fc4120873b164a0234698415f801a049c0258d8d1ac64a6c6ce80d108ea02943a4874d0ea220dc41588030fb21f0440e815f0a960e341cb8d9307d60f6c26984dd0b26366a0b0c00d024e012c9318d8d253636740688475014a1d243a68751106e20ac40187d90f8220740af854b005e0e341cb8d9307d64cb20afc00d1b3a11d46c680d10e0a1c1c23c8d990d2a366c331835282af11ec33340c5824a4e4c092805702ae01b409386b70d561ad4062926302de0c54017843302be11e46bd8de31c9213dc17484dd16b9055e006812708f6152c017835f275d015e0ab8e3b00ae05849aa8125001a4a5c1728157001a4a5c9aa92590c5e37c20b0c157024a03149318161035e35da0b0c12502ae058498b8e0882c3015c9d98125018a0584238819e82c30194034812702de03b4071829324c6012c052874d10561d7c0b0822f25ed05860258d6f1aa20ca46eb415780ae0494006929704024d54175926305260b941a882eb00d2049c0b780ed24c64de49e2804b0642055c6f98d791ab6018c01b8139014a1d2441b873719de016a0abc069024e05bc071926326f2003494b804b0d561ad403282bd014a1d34415875f02ae164c2c784d309e616b499c812282af4de40258065014a1d2441b877b0e6e003494b9263057a01a4093816f01da49e40b882ed02ae0584317875506460dac0ec432185d601a4093816f01da038c93193c5001a4a5c025832100ca02943a6882b0ebe0af4192862f1b8a4f846b04325809635341968df6857b0af46c04321809637cc6bc8d5b1c8a018c09c84dd0ea50b967058de90c5e3852100c057024a0034062926304020554159815f05d90806092805727660314034812702de03b4071802d0d56498c14993c50d6a0c8410085930b1e13cc2d6852b267228e41f88cef1c96378c03282e48403015c9d98125018a01a49318293024e05bc01680e301da0c849e2804b069202943a6882b0ebe080402b8125276603149318069024e05bc0718293278a08bc19243498d6a1aac27b86b30bfe01947238d791c8a4b1426e897e864b382c9498d6f0bda019496a43218182095c2484057824a015c333812526ca0b9e09293888567003409386ab0d6a06bc0d281551aca164c2c785ad09e50a4e09380cf01a24a249cc42019ad2352c96993e0818b00349d74057824a0034093804b016a02ec060846308fa107c0aa805724c605bc01680e301da095c11e80c51c1238ec6bb8d5900ca04e4052874d10561d7c117812126c2377a062c125018202d4093805702de00b412b823d01da498c006847d02aa02ec06282210bc6080211ed3ab277637a2100c395047638320abc41f009635346b58df5006e33e2062c12526da4a0c1c88463024a381c006847d02aa107c02580c1016a049c02b816f005a095c93180e301da11dc03180a50e9a20ac3e086b70d560c5494b83f1072a0d241ed85e3264a1f2c2f64057801a11f40aa841f08c602bc06080b5024e012c6c68d971b32366c6ca828500ca031402b83f1014a10d421b84390bc61d246c98d250cde20dc02280930cf21f6412c849727220acc2ca8d8306ce07d2092c00d252e049c0258157024a3644993882700d205bc985802f01da355409c820100c60a343178e290866389c2318479083e38ac71683f103621e82100c12502b20a546f6412582ae049c3848707040204949aa829709ae0bac036842f08664e1c712412584020034093823d024a01b42198d95005e05ba092c23d02ae4ecc100800d252e049c02586b70d560774034926302de135c18a80e301da0a54149859309a64ec4173862f1bc235e46ad81ff05d204e4092876110361e142f3821885cf498c6f98d6b035e0b9a149c29500d2) (q (ReplayFast.packedGroup 6 0x1d243a6883710561dec3af81df0242048c1718579039105be006926319fe0134032927902e207643bf87811056206c3af874f02460294269846308de164c68e416b801a342c686870724fe33ec13c825d160505861008125824a015404f926300d21adc3558161036a05bc0169261061e0df49a1416181c6027c93181530d6e1aac0b5830f02c105ae04f815302d605862bf812526aa027c0068d171a1605843178d1e833f00bc1e9416b824a027c0068d1702c2347c00693551a1618bc238828b24c633fc0268d05034a019404d80a50e9620e43c5831702d6096412481fd1a0d05860068d05034a019414b935500aa01a415985e30cee088405f802d02dd049604f812524c61adc3558315001a34440da9279030e49b40a9857f24c61adc16e837d0392003438487071a12345c67f82e9083a11745aa412581c6027c93186b70d560c54092415f809a013c6b4412582a615fc9318069001a342468b8d0519fe013c1478065034a0ba40518d1f08e218bc685930f083209646838cfb019200f4092841d16bd028e032804f001a0a6c68c809b08ca02943a6882b0f06028c10c81f903fe095c68540a3801a17a468a409fa66e038c0cf832b0406027c0519355001a1c1c68681e102c2057c5bd82ab04ee2bc20afc00d02be16320b0c0a30e0a0e14172801b02c107860068d0d1a2e1c143838d1f0d2a0a020b0d35502c2036c033800d1a1a015438382a51a0e09dc12d808f15e20784902858c85cb003468a82a500aa1aac35a821f06064c0c67f858d1a3a13dc6d44161801a343468b87090e0e09e467d825d15e62bc422e81608407080c0cf800d1a2e1cac68f4203801a345c051809f033e0b940068d150722003468a8d1907de0144195828b01be0a5c9aa929b0d661c1c10182c104b2341c2ed81fd26961e3441587c107ba178c33b847d0b1a181c5cd4203801a0df4687419f814605569aa8056813f038c382809f0712028c9aa81551c1636cc6f9836b06d10556051809f0e0a0e249aa800d1a1a067c0af8202813f038c06280a3013e4d540068d1f0e56342a04fc00d1a22028c14b815508fa19dc2f186730cf24d5494d81ab05ce37cc721809f1c760a2c028846707de02943a4874d106e20ac3ec87c1092e36fc1ef42e78356028c14b815508fa19dc2f1935525360aca172c46d254d0ace0068d0b0136346468a828b08ca01441c8829387de4aca0aac155052638a20aac0a326aa00340aa8d0a852736b471685490e0a1c243be8e2a850300346858d19065618bc5d7424781d60b7a11fc00d1a09080e0068d1f1a163414317832b16fd028e051820183ba003496f8d0883bb003468641a78e9e02920cfc00d1a163434682858d0656080a0bbc46525a1058620e8aee82af026c052415586561c1438485b9001a163468e8d191a0a166c5cc4127801a347a051d3370146038e0068d108147018407180a300d60a541298259083206ac0068d17001a347c2388d09009e049a071c00d1a020034688806101c6028c035829504a6096420c92af2572003468b8127801a342468c8d0719f60a3c01e8439019a049695d808081c7038c6c88daf02a9038e6d78b8a81a30cac48640a380ae028c99b800d0d661aac6848d111a2e347c195862f0bfe33b468a40a39b3e0034680847d001a03140518d1c818b003468b40a380ae15240068ba30656344204fce4301ae36ca04dc00d1a0a035c68c40579a1600360938057001a1d14151836106ca0d9c1718309013e028c94092cb013611e426b40a3813e1d140518056813f015c3a2812705460d9417f92db00ae1d1409382a306ca0c249aa800d25964a84175928102bd026e034812702de038c93c817124c6003404d933b036236ea04dcd65034e35fa006c057001a107c04f809b0147055c393409b80ae003420f809f024e0a8c1b2830905c60d841b3935500da4a04051927902de026c26b817101c611ec235828d0e45028e0938057083e049404fc00d00da049c05181dd02de00bc21980c108c611ec3a180c4801b107c02b80d1024e0a8c1b2830905fe0d849aa870502c205dc93c92f502e2067c1c5926d04024bcc04f800d252e35446f48d311c12383401b8139047e0fc439d42019ade0a046b5419f82ee01a4093816f01c649e40b8805725ea0d94171836106ce003494b87090e0a4a0426b933908d606741468243047e1c8c50589f708fa023415d85b91412283c9828a0c82ef015c0938361001a4a5c1758d8b0502090c11f8d8d250205dc339925b057622b20bbcd991b06358c38486ab0e0a1ad423e8d9b09ee16e45ca8d9482c3015c068812705460d9417f836100aa012c382816100d249e40b792f501c6026c1c581e70186118c0bb80a500c60194123417780ae049c151836505fe0b8c025874d10561d7c0bb8d53024105de02b812705460d9417f800d2645026e034812702de038c016927902e2015c151836506120b8c1b0836726aa0154025928109ae4ce423580af08c6018c93e80a5013635920b0c05701a2049c092c2a306ca0bfc0068d8e81a3015c35b86ab024a0344931829302b34d1c98883750621034606880cf00ae00349998d82824b015c09386b70d56049413f836106ca0d9c171815900d2498c93c816f258e0c440b8802d01c60dd412b867b08d5056602b812704fe0d840068d870506) (ReplayFast.packedGroup 6 0x2b4339483988ea17941ee4135837a03cc09a48378a4a14ac1e642cb84e6037404942c3859602b41614833831e0b7a415c29906c920a623e84f4904f126427d84b0904715a438848218ad21dea40ec5690991206e38986ec903303b40b448178d561c42409c4c910231ae42ec480d8e261c421eac64d0d310f2e1e5801d07a9202e022844f072e0f32401c6eb0d5a176a400c6bb0bbd1fde21e83528fe71c5438847f18aaa16823f4c6df09ed0c3e36f830e8fbf128426647db8e3216f23ecc32d085e160a3ebc4a109951f561e185de8fa31c6438847a58fca1e923e5c71d03d60e1a3e4c43106a51f1e403859e8f830ef490b47bd8b9200ca3ddc43d106a48d23dcc7e509611eb614f83608f571c6c38847a9900e20243f187a1906212c434f9234888b122c32184448f3b043c26747978b92171c01947818ac21e023cac41f06911e4e28884af074611823c8c2b719091de62ab87788f1b4cc41b741e383d2078c061478b9062475a3c3c11105bd1e1621687fe8f0714d43d7478180c2017c19e81d303011df641892348ef71c7438847798936153a24bc06508e2125a3bbc06701b6030a3b6c573244e030c03381988ed70114048476987b2152c1cb81f6836706cc0d48768836706cc81681b1216906ce0d781ab036640ba3b4c1ad0356419a3b1c04d09ba175c90881288ec315b40ce434f869e016a3afcfc10bde3eda2ddc65708bd16d62dd870d0b691d6e0de812c8eaf06e40fa4755838e16423a8c68b058d1d3e033819a8e9b15c4388474b87320f321c1c3830e211d261bf87108e8b0b3c16d4743858a1c6c1c34741838a04b239dd23906d91cb614d82c08e5702f40f747278c9e1c42392c56f0e211c8e328827a8ceb071c33a4721822a03bc16d47038a4e128492646f5871e0f6a354c39907a119ee2b183688ceb0a9c9024665888201fa331c6532401198605680ab06c1197e96783488c6b00c41e7463385c64b52318c49306d118b61538360864b1ccc192462986d2124c1b7439987360e6435f4313854e0d8a185c30b0d620c4a2f6c5770eb517ae14786648baf11bc9564597834647f22c6c00d0b19016e025805a8b071bdc31a45818dee18ca2a8c6f70c61153637c854c88471b0c2eb408180be0202124c0630491058e030816282cb01840b243dd80a20f721f0c06508450f6e02883da87bf01441f0421980a20f7a027c04f043104a6026812882470134091442180ca1082212c065084901fe02f807e8107017c04144b38d8a12ca25bc6c5096d12d636284b489631b14258424d80c60932213c065084d0cbe37d832e8a9f1be42a845478df2153a199c6fb06650cc637d8330895f1b14257424b80c6092a2a2c8330fe1150e419879c89b720cc4084351907e0d4226cc83f0f21135e4158756892f20dc9df4495906e1f1a249c7bb0f7112463dd87a888ff1eec3ca44778f761de2235c7bb0ed1118e406880a887f20343f9443d901a1fa2219c80d0fad10c64068776885f208440c442d90421f52215c8211025107e424881688331eb43fb439590362002009c83900250da6423870286a721143814351907a1c0a1a4c83b0e050cb6421870286532104381432590521aa2009c72500250c8e02a926086431be49a4430d8ae248fa184c6d724950bb60359220812f019c04b409380ce024a10fc055043d0bae036842c85cf01b4218422780aa089a111c0550445088602a8220844b0154112425780d6095a128c06b04a1094e035825284ab01ac12a412d80a604b2099c053026504d602981348123019c048408f80ce023a04ac067012904c60298130825f014c097416980d205a20b6c06902d900f620a803c85cb01ac98442bd8daa1eba159c00d1a390a160068d1a8503003468c423d801a3452101c00d1a2508060068d0883f3003468341e1801a33fa0efc00d19f507663bf81d88393194c3884177836e05be029927082d720843c941618e321a620afc71d23b9056602981b70259055e32b8276824b14bc36b86ea824304840ba81731e9504867bf81791fe9028e2d785b10e21027e0dd85ad03e100f601d86b70d5600f49318158807b00ec01e932b26a101f63d687d0807b4d44171803b25020a64032837526ea0d8496581c7013e00f4171807d00760a641ba8361038e02ac94093752596057c032800d1a123474685846f051207fc160825904921e2c41c874b02ad01f604f803b05320dd41b081c725024dd49658065014600f620c926704b200346808d050b1a341c67d80e9007a05d4064807d02c6029639f88370ed5028e01d829906ea0d849409375259602c40068d091a160a2431780a31a3d027e01d829906ea0d840e380bf25024dd4965815f1ad2358c6b293a31afe1c84237809f014a32ca04fc03b26ea0a641ba8361038e358c3908ce92502359415483410e121bd420c81991a4605d404f8a95151a2ac419a843f087a47c2052c0651ad60af414486771af6178c06b87870431027e384870708b900ee092809f001a029468b8d1100ca06d493c818702e249b4931800d1a1a33fc9708cfb19fa0a1402681af0076048403e874110721d2c0bb8d188243003412c825d261e342a052c00d1a22003468b812502c24d5411e87050712027c0329263001a343406a8cff1a0a01340d7836b02d633f4072813702de070468e846f014a)))) (q (q (ReplayFast.packedGroup 6 0x48d441783510c9226f267ecb270f4203fc42c48e780d614442b08171066e1b0437d806700d2239c8eb882f06a218fc41890a104c63da2473c6230c22239c4718cfb8c9a33e62e285da99ef110421b8fb099eb07c40e8907e80f30c744f18079172a231a678c49b116d33ae3278cf099d318f445e4b958c462e525d7c5670ab625125d5c06700d609ea5cec06700d62e625cac06700d62e545ccc65504f52e56425861d136d2dfe033806b04e9283e29884c891cb188c4f1484b80ce01ac15d8b928f4f188c482478b8e1e09e203cc07912191df603380690ae204440cd476d80ce01a43c5441b8ad214943eb432f80f6253203cc31d13c62ac43b68079083602cc014821f04b201ac878877d065e440a3bec06900d642340598029043e0dd447c8ce8883702cc014821f04b201ac20d877d04723b623bec0b300ce01ac11587a71d16396c1ba88f91dde3ac41748175110d106e035806917310cbe1178ec4830718744de407980f22ac418e89e30eda02cc014821f04b20904197837511f2154c19b86fb0d82239444e8831083603f45d7856f129a192c03d836908ee060a20dc06700d22e54507432f80f21c3405980b1065e33aa20bc77d06510cbe0338377065e2e7203cc07906fa105c5ce80b30052087c03580692126427c1178ea0882f0df40598029043e01ac20b841b0f4e3b6411a91368f4f08ac1148eea883702cc014821f00d62dfa20bc37706fa019c197c32b042733d4130825b1f5501e6558831d13c61db45cf87a700f2084c0ad8623132d084e31188a080f333e43d38cf7016600a410f806d00ce0174035871b0e22193c3268831065e083c8818bab220e3e1487890c3207e0a0c443884b111a105c20d807500f2068c07482130f9933e63d38cf7016600a410f8259014e01ac1bf8375058a1c44326832f041e33a66748bab110d0cbe0598029043e237c44c832f171533de12088308f4f33e412087a7173b33dc5ce47a784b202cc053806700d20dfc16287110c9e19344a6889d0f4e26d267cc0b30052087c12c80a700da019c03580691eca40a484990a9211a099484f837f06ea0b1438890a30c9e42ac1748439119d33de033806904c2096c7b34cf59f1209748864cf180da019c22e4cef84822752675c36507112e2e0358b8b19d605d40bc8fea99d72e2c033806b1e8605cc7bb4bab80ce01ac7c2817521852e7e05980b100da0d9401d47a780f6083c7b0432f84b2029c1668ceb01fa02cc036806b065e0dd4162864d129226445d589b4865f0b3467583890682019c034832f048222744a6883100f62e747b1822b1ca50cbe1668337065e1e9c2188b9f0c9a188c6774b9f91322e7c4c84cef9142265c5cfc33700d601a42ad815b03062e7c5ce4ceb84b21b0405980a70ca6193c1628389068233ac44c8991136a156c4fb4ceb80d6083c5ce883104822dfe8818ec5045e43c2418cb7f11391db603380690eda1e2e2b681eb03311db60598029043e0cdc37d80b50162007c036806700d21e2c67785730eda066c1be8377070203f4088803b0e2218dc3298ceb0f42237441889a299d702cc014821f11a62584418c20f19d51e862ae87a08f1702cc014821f066e1bec360806700d2192c678878b0ae233cc67a819506ee33dc2888329106248d436688f099ef01b403588dd131e2eac4d44cf58df603f43d0887111ba263c36686e28f1733c432583370df61b040338069033603f40888cf30f4221c446e85190f160ca23d0c6c10a220d4c194843d0f4133ce360886911a6257c6dc91ee99e3019c03485530ac6157c0cd811112bd33be19b86fb0d82019c0348865119e251c8f7883119da0ca42a9855d033604444a14ced8c7e2532675c06b173a33a419590f71d9608bc8864ce9a20a40fc17490f0996310742a64ca78a26323e24d84b0991b3f1c79e81751f910bd636982f4990b126428084b0975f009c00b81149757090420e918120a20ba489f4ba18b82090420e8582973f099484f4b9d80ce01ac0348f61211a09748474b9b8e1e06625cccea10456424a5cacb9505d23f1c812817b1ea12e56033806920f63f740bd8f628cbf1bec03580690666362432f4b938ca209e25c5c06700d601a47b2907d02f63f7a5c3c2790166029c1644b8584821e542c049f78df60cdc4fb4b7f82b626525bdc6bb05bd2a0e54189cd0c8a22f2541c6390c7e22fa507c06700d22a0c5078ff102f23de23cdc7a30f352a0e5419080964f18fc4724af392ca14444d44af191a6144446e4aef8dae1bba558c027016204b254ac17b02e63dca3dcc7b906512a363fb84ae95073f840bd8f6a941f05cc0ba8f44941b05e47c14a0b853a08141104a09808a024a4fbc63f04820d24967832e8417082c10686be92ff4744282857912031fec40385a0884f11b41c883df1202109a47cc0df06fa0b02424c0e90ea5211e06f81b901851a8606f81bb0185125e1be83772319108e30d861518350d3e304860f0c06305217cc05309dd0bc62b68525094248ea146c5c10845093621c84371e8d05761a783da80ff0bc435082f880230a64160400988e218bc14680cd087201fc39f8789092a0f8421280090022125c0ae824c908b118c1a947398546087a081c3ff095a016c39c8102908703dc1af4753809a1d4a420c1fd04c24d0241fc5cb107b1b7435f483b815e) (ReplayFast.packedGroup 6 0x353602a83ed080a3b82495c22904563c0a433c8671a863504495430b91ba0c2a433c86f1a86217c6a0850f10cd0c4e18985fc9a97014c8218ed3027a431a6a3ce8d027639da6a2c05500a63b94825813d2199350e6a18d4512ee14744974d458a0e142c4994d4390de217c281886a9a83014c25084f2925724ac28b8513126524ae4ae851d125513be05d80b70dae1642185c30b239e014c27790749a470154029823320992156691885489df13bc26a91cc91ab014c79d8e9b09aa3cba277c053061613bc6a089771a86351479d88d5123221ac698c0b70152075c0fa8ec091ab014c74d831b10d6235409f8d3106ee3b026a2c30b1a82350c02984ef017602e402a8d450636235410b897d057a1b5433985fc9a8b014c18584ef12ee24646a2886b016e02a402981d703ea40f26a2c053061613bc48c8977016e02a40fa886b03ae05048774d4380a613bc02a91711dce41340a0886a9a8323748d74d3f817602dc05480531a7e350c0a0814920c635048194d439a7e02ec05b80a900a646c4830813d21be35060fa871715de164269fc0bb016e02a469f81f50e2e2bbc2c88f109a7f3ad40298d3d9e1e04fc747430b91ba0c2a69cc1371d1d34de69b813d02863f4269bcfef027240ca44dd1ed1135346e74b81371cfd237605d80b70b1d0c2e8d7830b10fa237479c831d1a6e04f468d4d3780a641bc81e83f7121d34ae0298e9b1a6e3b0246ec0b7015234ca185c87d017602dc054852f0b220c2c6958d3311b934ae18e83191a5534de09b8e829a5702dc05d85911a6a02e41b188cb1a5634c60298e9b05d23c72695c2331a6923760298ec11a6e40f2185c87d016e02ec2978591061634ac69880b70176164402988e111ba25f269bc0b7015204f418e81f51a3534d605b80a900aa014c773904d027a45548678d33863a07d2698c055239a17a48b74d2b817602e402a86d50dda17f43898672861702e405b805500a60c2c36c885906c1232e46d81d7119534a639e9224921f24cc42f81d7121d349e09e81431fad34964bb81d71231348e10b88749a3f3abc1188eb29a3b08cc11d90ca9a37015486782331d812456433895d03ae245268cc4e1245a12ba68bd0fb04663b4268ac11105c1344e117822b2215344632a880105b5343e02a8053059e0c42686c0551a1717142fd4d099e1608ac88e473d8fda2012332c73d0f860fc41ed800700b5039e91c836e814b03340d681790a92199405280e69a0f02fc05781f49a0b02bc056867681cf039c0bc81629a03492410f41658a92059234bc1a901d204a21cfc39f0d7d1a4e349870b0d2d33fe17182e906ca3c620f1c1e319e51ffe21787fe99fb0154110802901851fe63fc818099ef128467ac6df0d7d33ce2b685b899db1c3c0cc81970086024a224c5c50bb110b6196842d089133ae169810b05bd2e861d883c10065067e00c819e964f011404b4af38dae2162578c60d13892396038884b13ba239430689ca91cb01c44258af10daa23944ee4af180e2212c03c885915e2275c30e8b9d136d2bc6311807910b201c430c8b9d137127de36a885880e301c448649b18fc21fb4270407180e2231c3b688ab00f226840ad8cef00d601a485048818aca03fc6424071910201c44f149839092176a4b8c63723da0d3249ec0fd0961234e31e8ba0910301e438b88810dda1b5c4c6488191a62202478c8f11eba10dc7ac48f1887210ec835488191e2134c03c8ab1016a02cc05883650b222202473c6d50dd9220603580692166468c1958881023e414a46ec11f20c5234e4d885791341233e014821e910f01b4033865308b9216638b86ec90431af416e465f908a16822d1c7f7194d12462968aee80e301c447842638ad633aa038cab1173e01e446380710b462164455865f04c620844c742638d8202cc033806b005201a42ad815b059a0cdc37d90a11ed240ac131836909220cc4174821f2129197e463807100f2168c45582cd066e019c03486371342156c0ad865f1ed209848484859918e01c403c85a3115627544b882410c7e0b3419b8067004e005c03585650cbe3e6c0bc8115200d212635d82da8b471df43b6806d00d6168c2b98947131e26a4120841d22f5168e3b6895f10e22374366806700d2066c07e86e3131d0cbe326871080e3231c03c8071065e168c19b86c10df61df444a88510aaa47bc4178351106318fc44e45a380f20cbc45585a30aba15544ad45a38b2a0cdc37d88310a22168a418ccf30c7e25922d1c3370d821bec036806723ae20bc1a886370c9633b4232c57308b90d363258cec865f165419b86c10df62c9c443877d15e2234c2ae8353087a118c42c855d00ce01a41a681cb065e06521a6c55d00da019c2d3834d0ae6233c46c849b19ee12ba1a6c55d00ce01a40cd832f81fa329c46c407180f201c446c815b02e2165405880a700d233d442c4071956201e446388e70ac201c436088c7066e1bec3248351105e47bc44040718d9a15842ca83370d821bec036806700ba01ac0348cfd06a60d44231882f23de48d428d8505065e0b342b0824113ee42848278f9b22f60d341a5807102ea2124232846f0b450cbe27c817100ce01a45798983127a1284418924d065e3da267ec06d00ce18dc325863f19da26f44b2856f0786117a473c561118e0cdc36086fb00f214444738cfd0d9a)) (q (ReplayFast.packedGroup 6 0x1ae426745a985de3c2c26980531d260f8c05b80a91a863cb429f811b1e5616a46998eba8b5304dc2cd886e85df0bbc2d48d4d92323c841fd8f2a9a6b0154692c6db0bf524661f789188b1b15dc05d80b700a6009401086b50d5607842a5835f09ee13742c689728b5301542d48d2507fa458c69283fd0b5234fa692c5a905de33fe20391c08b530fc41f58d4d05df0fcc69285a907ee0f8c0128015079a131417745a989de0fcc2d4857707c6009400a8d35098a35741e885db098a1acc6988cff0dd214f269acd251a6a0fdc73f4d3587de349669284ef07e6131400a802507c60f446ae85a90aee0f3411e8cff0dd214f42ed8d3180a61ae435684f69a1315e44c444ef80aa13bc7868d3522a513be68483f109dd34268d38d091e15348e35e86b109ed2bbe3659234930b02ec05c80250a9649d401d43f3930a348c1f9498587ee0fca487c4dd130a18844c34409880210248e145a987c602e4577890f0b5235840068d311ac60fc41f583f51abe35948e391ad0b7a47e446687109abf357c8e34d659ac2358c2d483f507e201548b6822f2331358e2d48d231ac134fe115912c9a631c7438c8d311ac634fc8ca8405232d358e38c871d07e20fd469f91989a63015469883f107ea08bc8b64d31845e34c26b0c5a907e5357e0128015098e15ac1e64d598ca21c426a0cd5903b933fe2628cfe9a7f02e405482c88b532bbc48785a91a8234fa67fccff1abb13146a54d5981760154012854b007b00f40624d579e6610ec7334d4187c6009400a83ef07d23c941408f39098a0f346a585ab19fd34fe2d4890f15de0f8c0128015047a3cac79785ab07f635047904c8f8aae323a4d8c2291dfd16a648780530b520ff41f591cd20da16b44d890e49a1301541f88d09229d16a6577890f1a7e16ac2d48d57098a101c1fb91c09aaf00341f180550e22352c6a683f122ba08ac8944d4d80aa457c115912a9a97009400a83d10ca60f326a0c4c507a20f343298cfe9a7f015469f9167045644ba69fc3f11a7d0726012801507a207241e64d3f80aa45bc11591329a6b08ac88f490f921e26b2698c05522ca35348b14d23880e10248e54aef9a622bbc73e890f1a4534c65778e7d202e101473e80531faa406c80c85ad13623fca692ce7d00aa400c1158ffe95df0bbc4878aef1a4701644374aef85de0fd41f88053204640842d68ff71a4e21f2177c2ef1cfd243e2ca88db121e39fc2ca890f11b63cac4878aee9a331ae435684f299ff008400a91ed02292bbe46d811b017202dc02a80531dc63a5c5778f370a36143c281896b130e350436f8cff11d12bbe46d83e30236352448cc3e91e49243e46d83e30236015448c890f1a922bbc68c83eb0456457a68cc0550456458a577c8db15de0fac8964aef9232243c1f1811b1a92236c895490f921e0fd446d8055226208ac8b6490f8236243c46d91ca936304f443e45fd8f5626922fcc5fd0d5a17e248cc8db1231269605b8939815207d248cc055200a08ac8004915922a42140bc8f7c922b05ec0b98f6e921f146c28e887a91c3195c046846091b7237449c48cd804a0054327864d079d232e0eb8eb88d8f15c49c5459d861639c472781751cdd0c2e1858e5502f23a72185c17b02e6394a08dc59d0616046c29789410627101c18944ef87de3c2a189c05507de3b341168ee085df0fbc73e411b90fa1674466831309de047c177853502350bbe189887d09de047c1778139027a167427c8539081e0e8c46586c71ab62342363c49909661f8c40386c69197356c46d46c78aba1682277c2ef10fa0c4c09c813d119a167427c892f12ee14d42078959074615742d09237096d0c4e17788cd016e1b1c054887d03ea167427c84ef0626243c0a18535081e24541d18d250da612644d884b2862702ec05b8053062513be05b86c7015221f40fa80bb00a6232c189c59120790bbe1778053016e02ec2c88e9a85df233405b86c7015221f40fa859d09f201544d282e3023e24bc48c89771a4a14d42078d311d5e3aec1d184ef0bd20ba417788e106263ada4d2c0b70d8e02a40fa80bb134a164476049a58d8e21f4465cd5b1195233605b830b0176164449c487580a60fbc74946c7863a1b1c38b86ed0daa13bc43a91ab00aa17a48aa48678c9a176208dcd5b1199046608d81190f991b1e38b859d11aa219c2978535081e0e8c18e859d09f21bb436386d509de46ac69a85e911c323844b189a512fa157424c811f1a31235636c831b10b1219e46a886692730fbc2038f2e91ab1c5c185831d0dda13bc78883f12355219e38b805500a62334433831d0dda1b542778939209a17a4837486b8caa1c42433c11f125e1b5c18e885890bf08ac1178d4b06fa44522cec8dd10be167402a823322e1217e2ce88dd1e75215624c84ae8b3b01546ad859d0e2e0c743778aef1a7e237436a886b10aa235469184d522cd16766ab8867045e0c2c202859d1ab20504208885e9ab71b6418c8d0e9ab302dc05481f50172014c81e903109de1ebc164459d8b3a05244374867861602dc054805303ea219c7498e8507da10444874867861602dc05481f510ce21bc2ce88dd1d81219e05b80a903ea04fc4338ec09aaf0c2c05b80a903ea355c433c4ef0822219a6abc05500a63b9c82690cf028216744374d5585620dca6a9c0551dc2354687c82352291) (q (ReplayFast.packedGroup 6 0x11ac0a84db1823e1fac235814a8ec7196c34744478a6e1eba219c3ab0c7a1b141a983290ec610cc26d844704c224621cfc39d073d36be389868e9b5718ec6d54dad85521a62623cc470c92191c5894c479662192c6234dab8c7e18f4588426ba3c209aa6d4c63d0c76312a6d1c43d096d368623d86948fef1fdc25b4d9d8db617d26cdc47b0ced366615386949b2b074c0e78a5c941f283c54c49f183a627c23cec56f078a1e723c6c3430f1925060278940927f013c49f4d93817e04b26c8c02d005e095c060854a9b0b02f405f8d84851f0a3c1b947c78ff61f1a6c7c4a7006536369a992348f2715cc41787e30f25362636b84ec9b0f10f440a4779a3ce1de2106c20d0bb5361612b80310a95360e1dd84489b0313fc20b4d7f8b8a35f636a85f48fb3144c3ec4d7b89521afa6bcc4a902561fa26bbc63b17ad20162d29233100935d607f86e29ae71c642dc47bb8f7612da6b8c0bd03e935be29b85b29ad30f5c80c478d8f1a475a6afc3c70bbd226e15d889a9a83074c2344ca78c820da2507c1d11435222e027888a92fb1b0c3b147d98a1e13ec51547638dee18ec2e087d88ccb0a8433940d381a619920d8c1b10ec5246631d897c82ff0ce40bf48e187ee2462204c3f7081106b62ab8ca682cb06b40b244238c06108a423c299108d17b63278698822f045c2f645d780a2175a413c569141d0bee10382fa8eb715cc4704633836e04ba146c63b051916362ae8826850703cc3ad41bf8e2a47ea06ac06100ca365c6ca80631b164d546c392f11b3a1acc3558d5e818b05b40179279017e152c0df803a8047008c05c8257004202dc1af929b00a6078499b80e9047a009405d854b018a11b46a0805504020a0c2c682b30b26134c0d4803b258e035431983649acf1b048f74d65838203e2248c715092133a63258ce89ac71bec4864d6188a209c46b080930036007412880c105d5358605680af04a200c41754d5f8bde17fc4e44d5d8916167a6a8c6f9133d1cc639891da9a9714c42d94d4383d633ca49bc5370a6624dc1d5892c9a7f47841344d338a4e1322686c3a3081d33fe14b822485f70bec1114a0d8d7617ea4e1c6bd062126fe1be8752936311f40e3858e934b2b1c19c8b96930b1f8c258497d87560a324bdc97b12fa190c3208c4692fb25ec666864718a925ee31c863d0c763122163c2c7141a422a30bc5690995182e30b860b0c4233224bbcc1f0cba30824b1c6dd0b8a17d24aec6230c1a3072487c6250c46305a46dcc1f074e314a30ac6010c2e185460e434f982e0d3c608417f8ab605fa466c5cd0065226e38d869485db081417640f981f20d7a04fcd51045e027a43ac4790b1d2116160865105911d4e06f81ef03ea0b04164866f8ada1c646ac42fd81d60bf4096466d8cda03043374751852e08822fec045011d16c603080e903521f322d4c5010a0e143463941298252257428289588253144427f8976809f014c094804f10ea3a5a277c31f092f0b3c16f404f87ee013a094c04f07ee04a2241c56f099d04a6027812912310c4e35882de85df155c24d84ae82530c4c1f183f309de013c17780fd0b5221f409c88450ea21d4c0948ebd09820f8c02a8ee30bd2270c31089bf119a17f420d85ad12fa137479c412982720f8c3a8875301ca03f42f18497113623342418ebd1e6611b41c88129083616b44878f3882530154771853f134a134c1bb83df1e321f0c0d782e9241e04a224bc5b1092e3af244dc13907c61d4426088450e211d464228025002a0f441e68d4b11361d442e28d0d1a6a1b9c29e489b8dd215042d8c5b11d7921164c2823e8ea301543a8896301fe226a3a9c6e70a6614a408d84dd0ea6187c4bd475380aa34344be87518bd23b8a2d4cd3305dd125e1c089a4890702ec012844d05d511a642285a6858f05ec0b98f7485230dcc2d3828f88c61eda144c65323d907fe35e831483b70abc19d83728393100467f404f809e01540e48d3f22c50726203804e813f08ac887404f85de3c2c027809f1d760724795859500a63a4c0d180e5026e048c952877f016e008406b81db02e207fa0e4c0531d260bbc785804f013e3aec0d180e5026e048c952877f1e56035c14481db02e205ec0e48e628513166c46d41c985120724778428981ae014c74981a301ca04dc09192a50efe015477080b70042018c14487530906076c0ffc16902e63a920e4c0a9002a023c02a8ee104da04764d88ecc813f047479680531d2603940e48f2b134a014c74983771e2a06bc02a8ee106fa3bfc14182e9013e03640ff92d50bd6017c75281891cc507fe05d80b708d2163c79741c9823a3cb46a181c90c4e261a0e4c11d1e5a16c404f856d07c614946a6823d0391027e02a8ee100a63a4c05b80a90042027c0f78f2f06fa0ddc77f8f151e56036423485eb02d23a9208ec4031e55013e795804f08063cb2027cf2b0b520bbc0298e931e1608f41f18025002a21f408f8137023a3aec2d785b10b5a3cbc388804f0cae19541e78d4c809f11a402a8ee1017202a40ff804f05060a3c1488eff092e1d44798404f9aba015477080b90092008c95a92e7009e0b1a6aec0b90046018c163c2511de107fe05c80a9002a033406c8e631dfe024c327837d058d013e0ff82890c26013a6a1c5b10b5e08f41f1853303923532052c03f014934ce09b887c90df) (ReplayFast.packedGroup 6 0x193438d87110d664d442ef880b214700ec1ba90a1a5e6077284fc031005a0d7c93980bf2123152c01d436d86760db27c4c0ab1f114236153867698d331a45a25085976a0d0c5bb507b86be065a458c64d1162177c2e486bb210a019c4a08e3d20f533d61678cf4a1170fa47965085916219342e385de9b4336841ec50678c222c22802c33b0c963152458c64d19f222c2529ca5320213ae619b833b170536fe36e901b0d7d22c6458825900ce0114326907f015202e405d86771b7d37fe3088c1e9a2740147648d1321e937e66ff8df89d3b3a7475c4c6999ca09045da4b3998d22ce26bdc6df1af522c63269067008a019c458907e9673184c59c507f8bb61aec2e385c920f70b7c837c107006540ae16882d30065384e1db906e882f1b047098416a0370b5483d45158a2a406a802d02b200941ee16b8032a0eb19dc349506d854a0882833c04500ce193483383b720da1f44011906f822240ba836d06720da14fc08885710c9a132c35c85daa0db419c91e84c509dd3fd67fa8deea0d7121c2d35067808a02343269053879a40fe2e385daa05f33ac16f82d1006540ae11a82291db9387610682569a1326b4684899c8fa315b43e84e1ba036387470d44ef89de0b82811cc27074a322a80dcc271916143c662501997d62f8c3078bc294a7419409c8f1a8fb31f64529501794b6401e2bc8a58a00b45146898efa9fff011c7ff83cca0070b5c16f4465811a11927ffc2cf07310cce19a83328fe715b43f940ef81de03c435f4ff58376065a2ddc5730b753fbe1af8194979b257460d861118452eee0fa8194938f277c30889c694872dd41a18bb281eb03d42794a198d961b2464e4a17811a09ea4fcc3970bbd13f650b89f90a2e13f450c4a17979a2ee42858a1693f328542808bba8ed314345264429a4021da4214920a8a2b290c28a851913f1290e583852113f514262848fef0a2a14845214fef8a12300c28c8a2a8a1313fc2848c028a8f126c2ab85469fd73fbc7fa8fea9fe33fc47fa8a3909fa29627fac5170a0230227f8cc0318ce142c5284fef98ca293c2858c009fd728dc27e8a568e8313cc3a084ec9fc31b345ba48b1809e22c2302c60519b93f7608f90609faf12649114f8587563e127eac52b0fb51e163c282ee9c8315b42de493d841e24622a3ce410691054e2ab84990da6047c2a384e102a61fbc0cb87e312793f4618f82da9f8f0c741c34fb18daa3eae38a85370dd53e6e38a85370b793e2605785929f0b0ea45fb4f838ae2132a6c9ce471b253df638d922b07153de636d86bf119b172c4664f5d8c9e0ee422b4f479bb200ca7a2c51914cd3d0e1d984ce9e7b047c8194f338a4e1f5a40ac3ab102a246258fc6490c762c7a788c31f05b9151e36985469dff1b4c64b4547823e151a6c3c5351815311e6c389188a8f311c2a347859b0e0a32221c785088510ce37b84329d9b0c6416d4eb99952155c63a4e9d8aba15546364e8f8a521f5a741c5731c7d10ce20e84329cfb1c4c36c925292031554283890123a139be36b852f0f5d399e24584688de314bc3784b31966218e431f863b166538fe327880c9b57047c02c814f0b4e203e235880e988f377c27047ff8ffe1542602cdab188d2fee1528d0094a738fc5fd8507145128be5298c050a0228ba6e2c6f70c7e3712731c519096134a6694859e9cab1b146dc4e4d85622be2725c653077617826dcc33b03ae36e41b44e498c9a176a723c47907b1391625386be9c870c649224e41a466151a529c4fd0a2e294a71fc5030a3a290a71ec10d05bd1bce37686f30dae14e271dce1f008a066a71cc49d0af2489271bc3c10bb931062b18c409c6b1c2c1c54e338dee3392718c47905d538be37b83509c5b17146ce4e2b854a087a714c5c50bb936063658d809c4f19342f04c3983ae0dca614cc391851388690d92349c3f065c0cd80db012531a63078b3a9857006c01883cc985330ac2af8555185130ae615855918d120f62e2883c9b8f1bdc6e34e1d8a22145428c8a2e98d71be437b8c6a9c3731d428d8c029c2b31d428f8a5086db0aac1b64e138d9a1b245b64e0d890e1f1a2c0c5c30cba1602705c6c1082d382608885711c0f133c702c6bd05bd0a5614a80dd058937fe28f85050a3628aa6fccdf90a1a14846024df9945e1424529474f80d21d3a6fac1f5033137c606080af0589364e1ec8d9309ed37be0cb819b01b607d26f6cded0c7a18fc58c4ded967e192c62c47c78af21f1c8e84b13962618f431f8639162937ae0f383889bd319344064de7843617ea6c1c6531b0537960a9854e9b8f1be46594c558df2371a59ec3510f620dca589cb1318aa192c59e4de3872e0b9a589c6430c8a2c4a6c4c4a11b11377e2a287fc9663377c3228641166137863668b709bbf33343248b3c9bbb010c0474ddb8af22d726c4c5291b11376636e85cd0d7d375e35c86af043617fa6ead2192469374e1d1828c987b1b6c35f4ab3987a157c2b08ab2987b30f42b38aca9ba332ec2af8c4c9b9f19346d7489b8ca2226a6e6c64906a1372e2e485de9b93191c1d58a8c9b8f126c5464dc586760d4a61cc5570ac6157461c4dc39b7a366a6d1c56b0b6520566d188149b83158c1964dbf85821a4a3dec5e10bb60f1c3de4dbda6be1a626ddd3730d3136e6249933c9b6f037c39582c0951b1b145464db38fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x458e15182ff1a014586018821ea2bf0c8c8a4c2d105b5422e1618f938caa33e26bdc6550bb52f866bd803296fb11f48454afd95fa2f841208b7c800b458c8b49149000a3e4a8aec3d30a620f3a8aac2b11641454e2b68168a28b42441cb803aa267106c2b485252257011c2644cb1893a32c287cc47d2255420e32985e09ff315c42674d33894234ca7f9c2a104ad1b46368821721f11cd68e983430e693fa6362856506a13f8e7f191610bca45aa7f1c5e90bce47227bdcfe302f205cc7bd4fe39eda05ec8414f499fc63d227a7cf4f1fd205d47fc4fe39fe605d47f14cdd99ba184430e8623198d337666e8cd30c1a332266ec6070c323372897c61f19a5233e46780c2a25b08bc825512b854e19ca69ecd3d029204f4830502da05a052409e9058a05b44ac7464ffba05a05247fd512b827e3c0a816ced3027e3a1a182c22504420c14924425184160942797cf2f0a923ca20d2c1a520592b3600c8acc86630b34198503b838a04ca290d03b0a4239da894c06300c23d92566c02f079d2a6e56689ef03ae2a6a88fc7150b790a76102829d043d37be6f781bd836e065a079c0f3037927d64fa8bdd144a074455149f593ea2b540e78a6693eb075c0e989f49c630e5c718511d8e1609da873c65104ed3e6e07581309b5b0a941124c57838604ca58dc5190aca382a3f8c5790fe127f638a8f9a93f7158432f46f18dae1bc240dc5690e32352a3e7c31910351e3e08892448f131fac2498dad06e51dbe6d984b68e7f1af435884f0892b12544fe851113f5125628f8519163511c625484f2884b0c5c92242878ab60ce41a8424b862e1d12124c71b0711036690584ec81071bec0e88081867211a203ecccf0c8e315a004c39108da014403281a90ede4d8c03e92bf258610849a0815b0105001e327865705850016317828708e210e4004825d000e00141f082490f1e1f3a004c43904ba18bc14380d908e20024040873f0f121254125815b084940f69248222820711b41c883da806f00dc081503b828604f47e74f579ca208cc7ab4ffb827a410a7edc053207613748734d2b80a634ac81e8ffb027a3f6a81ec139028640f2885d1a909ba418224fc0e5093e13826aec55f1ab944260ad8320a20f0ef44334dd58aba14446ea43118d761ab418851058a5e0be287cc2cd06860bca87bc6dd1a1d43c632690ef877a1122866c20b04ad35be2b58d6e92ff15544bf4f9b8dae43322ddc08d0b753d762b58f9a9abf15bc7ae47d58e3a350a2cbc6571abd116e38985ec88b3194c3ea415d8caa39e208cc04d0231034e22d870f08b1000e09e80d307e2483c2cb800f000605726e6c6c31b99433e02392150229433629686eaa1970ac48f850c7808e0f32861c2d305b91dd62ad849b01fe12c43ba817ea1170a6c3504dbb9b761a3a15ac27d04f60ad412b5085817a02fc3394df580d2019c6fa445f80ce01b422f44098812422c793506782560c426bdd01b1af52eee0348067014e02c45dd5053854a1a4280cc5c7076e176262ac5570ac6251249ad0530bc1218e2ab8c548a43050c09b8e8c8a37148428d851f10c514864388521126917ce2f986be8ec307ac3b04ebf893612d2106c1c706c1064e36e85fa809f064c106804e9cf317242ed4d71815a35c2722c1b506bd34e68428bea841b193413d820d126534de2e48e4893f31b7c722493f9a0a1a52499c27b04fa0adc12b492f833a06640838ebe83bf0b3c41f404f83be13e44fc864d1a6e04443eb84cb0d6a1f44833893f009e24cc282892e9a6f145470d81de84cf090413349399a6e3ad469c8e7883bf077c28ac64d0fa21acc2ed41df8a2a077c4fc81930c9a04443a7819b033a06d449c9018a0cf19344fc81110e9e40667098811099d384e1e48e1296730edc25184ce8a2b193459c893f19f2077c66289e313f2064c28a864d08c219341e3907e8a2b322c2ae85149d7f01a40194b3983263afc59c4faf9a0a1a4a59cc64d19f215047d78b389beb029c0588df49fdf01b47f74faf9f5e176a59ccb3920cd3ebe2e482551f1b3e348bc8faf04c244527c6cf8d04b609947d34f8d9f1a09748844fc3a26a3f0c132919aa00b15742d34ebf93f2077c0c9864d04a63afc81f845d200a406400e907ea07f029c05982c0a047037c0fa50198bb6178435d8e3d07993afe3268ebf0a96171c9e55005815202e41604ebfa07e0baa129c0c104a527e638689f907a9145680c90230a2906f60de812e9d0302f493b49f98e1a077c3268cf90e5a3afa330c33515ed004633080108e5b34143964515968a317c6459005196d094e05782c083bf064c326871b03be15b40f5825283bf064c0ef871b0c9a15c438882530d661f544fc803b06f64282129c7110d6642d42ef41df8e36064c326880b1d021c442a0828503be07e428a826504c2077402b82b904a542d60118199033a01a484f80ed25ea011c01d8fef872e00ca740c64d1d02064485a4e8183263a0438d8ebe93f30b9c2e389f89d03193467c85730e36176c2f086990b8e485415c83cd1d0219da75fc64d0d1d3a0605f80471fdd22c675f8ff91d0204f47ec480b857609f20c9c8b10e36064c326857102224c7c3884193916219344058193216b0b7c35d85daa047408c62f4ebf9d7e3a640a1903a9d7f04dc09c8ebea1671c6c15d827707120a7e14f82569017) (ReplayFast.packedGroup 6 0x1d3c07e8111121a0cd45ce8a830df6072c00286c106d2124c1ef896903b622d21efc6fb066a2a0c36083290fca0f7c37d83350d820da424981db13b90f7e4298cf11cc50f7662a895b0ab2250a1a3c24b11c90a2e1458004868b2e54002428b84f2188c4db42798c3a0012132c41d0c7a1ffc2a6425d8c9e1a3a12dc31d13ed09161ee8b8a83930c645cf80b3014e0b24422880c8367195c8f641b180da01ac03490d10656421a0d3c6b10d7617d20b1c06700d62e4a025c139201d00d61fb81c8800b001401a804b01a30b3c766404b8362058c00f80b1016a029c05988cf0466069c1b1806d00d601a40259093227e44ec2a488fb12360d0c46c404b82c6007c05880b5014e02cc4678233034e2ac403483630366012c036806700ba034484d90991ec6409c84b846f07ee031c26e828b0e5e040a068cab102c602cc0588363047608cc00f80b5014e233c03680d122b241248ab91470a9213741fb82c9126239bc4ba41a7816602c41b1806b00d245048ad80d12139058e46a88e4823308cc11d823921e500d648380050466273c08c824b009602d405980b1003e029c036806700d601a44678ab100f245447c79095229e44e482380c7006a11b41c88245048616c208cc921139e001411d8233009602cc053806d00ce0174035802902c6241c08c82c11182090489b917722ea3e648b9822107ee11b41c880c7068e0d142f192b2823302cc05380670052046416488451265058e05980b106c10466033806b04f2195432888c88013158419c86fb03a62cf2002c0b5016601ac01481190012069c11080051cfa273c4e28907173a2304120867704c900160d3825b001204640b186d9000a1c5492940058db2235405a80b30ce20014443870d24a5001601480b3044200144e0891f134e252c158848b1e010016002825d1dd10f76677890c86b723ec12089948527090447d841d11e90016035826500da3f8c03380690bce1794002909884cb09942f385e5227909968c385e9228509762f48f3084b7069c004825b1cfa278a12dc0b3014e0b2446a8162834f002408c80b3014e258c12d81a719f6046212dc25b173a01ac73e89cf120e23041208eeb0556248418b8eec84b702d40598672834f2e7416240098232002414980b5016602c400f80a7034e01c442588cf0ce617e20d3cb9d207d058e57889d6819724547a44009801202cc058836480ef099403b8e5704b6397203bc25d04c23b1a004c11900da019c02e806b00d20d6c1ef884d11d6273c4908ab1120e0f741a18ea31dde397c78b8efd1d22090c1208245019611b41c881a901d200240d387cd083a1dc403b8162884315846a043df82320f7c149c9cb016602d433b8029044e0a4c43b43df816a02cc6bf8cf90c9a19ca1eec06b00d23bc43178ea4852717a4149435b80ce01ac038865504f108663588a0c8233086408c835b1366271473e861913810e5676f822d1d950d6e30389bc843304641ad8219052702cc0148227016201ac0348ed91d3e0d940688ede843317a44e54119823202cc058836504960d820b2c4c507a104662f1835b00da019c02e806b00d2278c4248ab1023206c40d981651ca23a2c74d8e95051611cc1c88e97019b01440668292836302d4058858f13fa164a0b2c849156204642f1806700d601a40b28e691d563bdc195828b03621efc95f88411da906c60368f35072211b41ee83ef1e7105962f1806d0056005c035806908e613740b28ea71de60cac14581b107be08641c783e31e460f446c4898c836301b40358ef300ce39943df92bf10823b3a0b2c5e300ce01a42eb87bf24ca0e540d88e53065603a40b243958bae1f0c1ca84dd08e606bc0358069272a3a820d8c5e30bae4ac423981af00a20174034828b00e64ad40668ea88233178c036806700ba01ac0348e5f1e2e3a8c77781191d2201cc78e411980da3c5c0338e5f0daa00ac00b81191f6248741e888e11e26034c21d8928823302d4058858e80e706a4074839108da13742a481b10bae109c3df87c324ca1d1c907816502c610840918243048a01cc03b811890931b5405a80b306321bb43898673109235f2464c8c91371237e45f89cd04822412464c61913ad099672d8ec504ca3baa3e7ce6b1e0a099476b435b8f9e0d6c4f1462f86563c521adc0691d4a01ac778806d1e5202d405980b10daa18bc18c8079016600a410f8ee100d23a940358ef10162009c096835b1d263c5419588c88f9f1f3c4c0860711c602cc01482211dc2085c18c88de9303181c4dc493ba2ba103a471c0691d4a01ac778806d1e5202d405980b111c618be37687150e2619cc2c78f311e5e18bc4ca48e3816a02cc01486d90cee089c43bcf310bce3b823e7c9c50f9e26cc30f841112751f3e4d980b1004e187c30c893b138239bc097898110ee3c2c749811f0dce1f3c47147bd8ca61ef28e6c6b105b5472632985d8a3631944406486f8ade0f0c4378458a35f2b042ae8ad2a3572b242b08ca8a35309ec8d3c0dd0121468e19f856106a116de0f585b6a33731bc28f8a48a32f144428c8a5ea32b144428c8a6296fb2df43475017a02e299a8c6c6dd062945ee1d18111148a0eac3ad8a3aa2f30ac48b8c34322df1bec19a91f081eb03d43a0516b808e13ba8b4c2a3040f087c10382daa2cf0a8c6804267866e099a31ac01b0c69)) (q (ReplayFast.packedGroup 6 0x123e3278cec88df11bc79383f1238d11be1f283eb1e6d11b65378ad718fe2ea43ba8cac88bf2f8c5d6834316d9112e5b48bdf06862ea221dcb0315d20d0c57b4435940a25e45124433a1be3ad40a09032884f05040a381491f91108606792d887c3184459d43dd88961d221ddd01b061d0e4636f84f0849b093480a438f871e407421d8f4c871f110421b8f4a86df0e3c41c435b867a36d4210434d869a08cc1168ec8869b43d411c8edc868f347468f4345845a08cc76b429384be098e86082331d59097e11c822d1d5d0466131811904be098c08c8ec6851f0a3c55c851715510a3e2858501154d0a2e5ac8b9106862f4213ccb9716ba0d0c5e94263846e08e41168eda84bf08c4761424597860cf419a8a8a83631bec5c6418383ae0a3c2d04083803600c41e8406d894230f2034c16b04d100ae2af8e66803f126427f84b0800b007c0c1806d051600140338027002e01a401589970c421824498899319f238a45cd83bd022900ae0c18b9d00da0a2c0158004803f007c03687a70009007e145801f030601b40028b9d0057188c041401f8df2060c036828b000a007c033802b002e00a407e81b1048a22845ce892f02222a0c45f856d12d20cdc3d089aa848b188c00241b1830601b40028027002e05c408a8b9d035a188c45f88df0486253a0d6c65308bd05ee24d80ff0961020e0338069032a228446f8b8a80db01b44ca80050106005c14580670052007c015892f0ada01b44d485731ac601a40ca811101fa1524360817b173a240c4b28879069a22f419b85a282f701b4002861d136901b604180170516019c014801f005624bc2b9856d0e121c346b18069032a044407e8549000a05ec12f81b112e20cdc1a3806d1236244c48b8433123901b619b86c11b8a0cb421e842f035a0914120806d00d6107446990d110e6075c4d141ad928a21944a181ad128d06c60bd8083002e0a2c0338029003e00ac49785730a920014131842700ce01a40ca80fd0222005c014801f005624bc2b6857304be0cd46b1863d048a18f40338069032a03f408880170052007c015892f0ae6097c20e8335002e019c014801f005624bc2b68d6300d2065408886c106a20d4c3d8843d04f221a44af81d703620dba13cc11101fa126c25884b508de146424a851122f5098e13c826284bf005c01583d31ac601b403588f710b623ec47a88ff0a32126c1d58647102a10748c28a8d04be0f7c456417b921a2e744638083002e0a2c0338029003e00ac4978573173a0d342b68d6300d2065408880fd0a9200143608337048a05ec43289430b46251a122c95b0f42263a0bdc241066e020c00b828b00ce00a400f802b125e15cc5ce834d1ac6152400286c10f2a0a2c20e80670106005c014801f005624bc2b98b9d069a01a45cd85830b7e176a066d1d72462474a041c28b0a92020c066824504f2098c0bd889511122264446889d04820cdc20e897c84f3001442583dc82f7098c2138279132223fc0bd89b484c7001430e88ba848b020c0668005084e179c14580050c3a01b4034899111fe21cc4da815b039e1074843417b8482090a066c0cd0c9a020c1458b9d02f622ac145806d00d2091458c88bd10a622b420e815b1b2e421c0e8812111710916145806d00ce0914131807b0526216c481841d1efe34ec0e8812111f90a4e145806700d2056c12093371ebe21e40e881211351098e47a8241129909160358069048623d4432815b1b1641f40e88121128d090e036806700d601a403d8fa31eca10740ad890282f7019c035886d112a251445b807b06b63ddc69781d1131e048638c8822819b0a2c0138017022a2e740668895116e0d6c5c540cd8516020c00b8027022a01b403580cd10a22224446889d11061074120900921a2040e0a18ef2819b0a2c0338069171604840bd80cd12ca253448188bd01fe01ec0ad8f3e819b0a4c20e8b188107193c002806d00ce009c00b845d0ade045404185b1000a193c131828b00ce00a449982450929020e036806701a6098c327845d0ade146c1dd8005010618744c8408380da019c06983bb07c6005c013864f08ba15bc08a83a31ac6098c21a828b0a9219e400286e100d222ac1638b8b024214ec06584d308da0e4408187bf25621d1c3ee83e10c560d14041887112be123c07f85d681070a2c00286c100ce0174034835110c6201c43488f712c2491c0e8808302b6090c301857b019a3d7a1a2c33d067e0ce447983451159146e00b8027022a0e8c14580050dc2019c01580690a3615041e882c7173a22544448883111e0cdc4188862858f0b1c7a74549803e019c01580170052154c2a4892f112a15642aa888d04c6225a2a4c5610ab62ebc131898e82f721b4432841d10f10486036806700d204842a4908702f63dc2317c5310fb5179e30e88988baf019c0348ff71fce05d47a645b190a21464447454980da019c03481211fc911ce1de8811104d11be439851912c1117e2b783c308bd109e002861d12910f7e033806b0e450d361a68ce916310a2e05a80b30162029c015834703ea07bc14581830c9a0d8484887d087bb187448e418383060012145c28b0162029c1a381ef03ea15b43a78111084e0f745ce8a8301fa243437d80050d820f7c42e891b122e22bc28c849b066e1ee2213c06d00ce198a1efc3470162029c0fa81ef0ada) (q (ReplayFast.packedGroup 6 0xbd616682f490131b143dc48058e3a3902400c29b09291ff62b6922e8fef047c2808fd88b6f15b42db47e5867a432a3ecc6510ef51cc62b280ff0e62007a3ebc7190ad616e23a3c74723951f266708ce70cba33923e3c6c30d8a2ffa3e1c5cd04ad1e565be86988ec71f645178bfd148a142c6304165808e0592397c5c518791cae27980eb0e811c8e08f82f68ddf047c83242278546089a367c35d231513b618e82db0d621bba17ec4a10fae132402383cf005e0e6c1cb84ed09e60714934812d05fa00ec67b436f8df60b34412405180a20dba364c50515dd1a360e2859089f713ec315468b984e303c2828c08849348ac12440c989d603ca063c0c9018e3ac230dc47d2119000e23380028c1f1a3434587108c1713ac81d42d58d760b5c16a8ba110cd176638b8fc68b5316a4540833514fd16a619d83371511169619f833915e9160623c87a68aa31b143fb41298b5204a443d44399e4a10e4791454591e241a226fc01b005a045225cc0ad0e5511d6016803118561ef41e84449821a041c4664443808e1aa206dc0db01290e9e1a18bc2820b12b4082435b84821602078c0f11b1d077e16781df1e8d0c863cb866282ff0ce43e4817e8617036c143c043012105f62b7817d050e0c84221830b083a32dc2948c90861715bc0be8321088611d426084c30ad20d6c65289e313be33142938c27090e0c2c90983d9238a0e9c3028cd68617331453e81d1184e112418583d88893331453e81d121d10c2e05f80af05ce00bc00e8ff721c643940b4809107d60c2a1adc2870ade05f419084430c7a11d426185690a6a14a464b8c09090e13e41ad831d05c10d6e64b8a5903a2371c0f9835b17a5110e62f8529186d0c860be8475098615bc2b484f9064230ec62f8c43093a15e452081d11c862d54912854510121fc2190c569050e05f423a83210886107425c8cc5089229f225cc535181e28e4224c57903a22402221cd87196d0c86143863d09a611d46e384c30ad2154c27c83e30642110c29f84491952121c0e88e4316be047c65484b9063a2f540f9835a89730b7482f82d30261112622485790c2632f2224c49d19621ff43fd8545100e1b3c65e848703a21692221c4f909a6296c80b8a73093a32c46ef86ce8643134c1438475098215a4387832114ce121c2248a5b202e29bc1d38442864313e422483210c3e32ea190c48703a20c84234c61f19590c8620e8579100a4742143c17d08ea15bc2b484f9197e31646598ce50a6a14a46108a77193e121c0e885790b4a201c3fd832102b62ec20bec4751b8e130c2b785690aa61b040be8cbf13a2316465989d514ee0744234880717620a1c323860519a111a627c906b0fe230842938c9e82fb11d4260856f0e1e05f423484df0d9630dc29384b917f1137e27c92350ade371c23484c318761b04417860f189a18ec1438b8e8973186c2ec8c4c88d3130c20e860b0f8505f62b4856f08ea189c391863d1b8e154c27c817d181e149c64b86cb1c1615a419c8ba482fb11d43138dc708d228e46e384750c4e11a42b4856f0e461b0426185530e1a1c3c27c85270b12405c52d8a59093a25fc3e391eb02fa27d4245833f203e29ec50182bb1b4111a62b4856f0e4618f42a9870d0e1e13e40e8872f0f2a12e429389a50d820cb42348e0b085e137c34e85510ec6328a25cc4f90dc212e42b4853f0c7a1c243f286cd0d922d4c60f8cf50b8a1ffe30e8c188fcb154c3f28b8c8f2b302c2938c908e5f074431e85530d9625fc3f28ba28e4730ec6218bf90a4e30dc52081d112fd183e2b7895712a618122ecc60f0bb21714629460b933a2684302447595be182c572847515ae1704391861b155d1c8e2b4856f156e2b2420e8ad50aa61c3438784f90a4e2b1c24e85790f8e0994245865b0d1e2b8a23ac5690c162b942b78ab71592107456a85530e1e1c8c557852721de2b1c56d849d0af2170c23a82648e47182c3138ae48c1715bc55b8ac9083a15a456a855309f214d42948aaf1c1a2b1a302c70f0e46179640082de8ba340ac84886be89bf122c3ca8c36869f0d3c30584df0c36183c66344df8c16334c2e8860b0c0911d628286cb093a47442bc87fd0a8a179426f436f86de11d4397448f8ca2123a3f2c6fb0672382a3eec7970bb90d16327871923b9098e1a28ee90472440212fc25f04c61f742cd8d168fbb43fc1198ed484bf097c11c822d1dce166c77147db8e36194415d86988f9b40ac16f448396f617721e2c3c509051a7e2e28e368d371a7c34d85650f711f0e30e8cac8f7f14ac20847a7872e152a3bacb41165a122c58b45a98b521dd428c851f18c11e868cb919a8f2b15e448047758b5232542d4851318c91dc665d864119851d3e0e0835e8e8f11bc1fe8f2c8e6b1c1c2ef44438ab218f420e8443196110ce69e84328e470edc1e484c7205d1bd6169810705bd09ae19f864b00f6159c13545818c721602338c3bd099a1ae443346638caa177a315c4990756158c25746218676373230ac61d1975182600c81071c3d17ce08982de8bcf46bc2b2856118e5151e385845688cb1be436285468847195c232434f869e108c30a8c228baf0a7413d45b1849633fa2d1d249044115ee2f885f28a930b546eb8dd88a370f9437a44f1866a1cd2258c4b11c9d12d60e38364896308e47a0449588fa19ca150c2a11b35) (ReplayFast.packedGroup 6 0x14c2bb80b907da1b7c3f4837703fd02e60fa80530a76262418b910a813f007c4d689df0a3e475c41787e3133a34341774023922a007c219811d0a76008c6988d35138d008e00f89ad0866047427c853b10fa15dc4ef84d307c6008c476404986f21c42011c6cd12da1574710834b1baa07340ea884f23ae20d4231882d0f3220bc3f181f5004602e405b804906ca242410a92b525620e4c2408749013d120637d81f5004618dc3858e0b07120cdc46182bb036627646ae8952869707d40118481090a254c4ec82f38c9e1eaa10ac2cd042a0d2c17943938a36243c1c984ae868f22c443e411d80a6047443e801f135a0d1c28f851312d50d1e1a382e911d910ce00f81f500a6109418b8d0f0dbe243408ec43310f9007e00f81f50e3a1fdc387811d017633ec6dd411d8fee15ac08e47f7803e07d438e8023068a0cbc08e47538fee0b7a08ec025002a24ec208401f83ea007c18b8914803f007c476409f80aa027c08e8d52803f007c43e45b7822a0b7a00fc01f0aee104427c852b0a62277c36691d7105a1fb44c48fd712d90d1e02a8053068e40b44808ffa85d307d4029837d06ea351442f8e9905d23c6a00fc91503ea1c7400f82f90ea616dc4c3488b80a6222c74c475385f207d402a80531312143408f8e9910be412a00fc4f90a5614c43a991d7105e1f8c00f895903ea1f54448817b12e5007e27c91d7105e1f8c29881f50e3a188c4b3801f1a86227a3a9c52b122a261c08f853112d607d402a80530042005448b87530faa228c08a80ff1f99245e298896b03ea014c01080150faa228c08a80ff1cd91d4e11787530a6207d41be896b03ea1c7405b80a900a6008400a87d50b72228c08a91530ad603fc0488c8c922b01541a648fb8a0221523fbc6bd0c2d16de0fa85b71146014c010801511f625ac43d811501fe1fda445c05500a644b482c475380aa014c820822b208907d605c80a900aa07d4160811883eb02e40fa8023016e1d4c44580550525222e491887d03ae26b40e789150ca2008c010801502421f4408a888b082214dc27741f5922a19440b081f4922b02e4054805512270b2408c41f590fa248c05b80a900aa26b40fa81d7068d243e23383da921b044429d474d8caa1d32482ce85027639c2481c11109a1240602a823504523b9247fc08d0cae09f247ec6550fe50fb602a805307da1fa2410c11110423fe247dc5691a9523de2b485b291eb08d4772462f8ad218ba479c33706722a12478c8f11992187c60e48f18c26181c60b48eb8d761ac435b86bd0bf62fec0d34813877a14d4375870b0e1a204a3e0c6eb0d5a1772268c57109a105e635686af0a6a1f0200fc56501fe007a0bad35504e905ce0b9817902ea3fda0b9c4b102e63e02471c20f08fe099a470c8e10c3a243c3138c1491c323848978c2291c3186448743cd87a20f343298cf891bf017c0328f7091b34f345a148d585560ac45a048d38d861b1463e48718d9621c2467c06300be01947d147698ca2058232ec9f917c1119619c846481f71ae407d454591e215147ad844120e1170e32b81f6835f11f42c941ab8b7a06ec2d941a98e2a14b42d941a58ab2170c32e82648347114c3b541a1834206a40d181af210106860d281a1035640d20d2c1a52049012e0258f0689ff13fc3b448c997e630b41d48c448d0f1a1c54848c78af2302245fc5670ac62a9a45ecc8b0a2633123a1c0bd0156070c0db87431d0122ee031805f1f4122e638c856b0d32117406e8456916f19542f0815d174122560e0847906be00bc2a545fd8d621aec2fb445788ba17f422b47b98f72312c3258b348f7319243238b168f370d0c39d86d08b3322543cd86d088cb126c0ad86fb08ca1ee42cc817e916b144464748af8c3a2b5a3d3c47b0f4d22b673d81411fa522ae1b082991b3122861108a0b052e09d21ddc0b320360eea343c68715450eee36f928b07752076250881c913b0d0c31440fb81f6233244ccce705622faa44bc2c904e922561a183308d0f0d0c543467d8cfa436433f90ec8cfb1a1c33e90da911f297431d8a60911b291c31d8a4a911335dc5ec483190622f6456781cf14c1220e5318a2103a627ca43ccf07223608d4115918b19fe453243bca9303ae2aaa439c6b10d6e1af486640f781ee05b2438c6cd16b921b62b7872690d31b4c5bb417b8aae05ea0bec57102f9072618e81c884cf18fc13348658ab232c2210c1a3084116de38e85b68a37119c28d429584da0a5242ec56f1e850d56033835490b70aec873466588f61992405c6511015214e3278dae90a31c546b7430b831e0c2a426c05f2251212e250913290931aac35985fb0cd9054e28081528e8f194485945478d8a3602284c651126511be2848fea888b157c222444f8e3636f2202c56b0a8e16f21fcc045072e113c1e743ed8d5e270a1f3c3f908de0fd41f683e71e490fe63a3840507fe0fe47954405a382101479047478e8e470a087c10f02122332420c7191b4513b638b84ec90730a8c1124831906207440eb8a9c906327c450f43098a520bf418448278dae14a437548238ca21d3240ac34305e9167e08f9072893f0d24967833083b339e411040d789321b2c288855d246a3754417882d106a1f8c3f68463003e2154270849f0b3e00fc0d181370202035c26b81d8810f021c07048118b8a342c2fa82a50929)))) (q (q (ReplayFast.packedGroup 6 0xcdc5d641a7834e197630e865c8d0b128427b465d8c22332a2f8c6150a3e091a2d6c6110f41152630e86270f79069e12581a6891f1c6c00288a30bda19a417c42478c3a29ba0d3c50d116a069c123840f0dba0b3c002811302161a841d783b9097e22446f186bf04361c1c382803d0d3111b635f870909950c1e1dc8e06848f1b8427741ff83fe16ea10cc61d18fd069e45a86dd0a1a091c18382190cd24cfc23c86930a9217d40d385cb082213e4129850d091e4834207819f084611b210cc2470dc2235c16788b50432086c18382470dba143400285f10bea26c42c785ad1d02123c46e865c8b5b1b742fa85ad09ca10422f8c50d116a086420884f90be21a4c18388e90d66091c002858f03823a0424780150d0a11b210cc307048e08643aa82cf0dba1a3418a42198a1a22d42fc82190cd623a4106918c91d313ac2084307860e091c37088d7916a14ee29d8410891f006c2474609808e0b7a247c2df00861422183c8b5091e1b7418382470c121ad420884f911ae11b64fa861d08d9235e34282de8e633ae4333c61d166d182618384f706060b6a183c6bd060e13da2d6c6670af5123e45a8d790dc200140c986a122d6103a123c8b50a1a1efc30486690cd60b3c46b8247082216b410688dd0af6359439887d11f12123a123c8d7059e1434304866b116a1efc36e820d062a0714123812e91bb451420748d78a1a22d43df86090e320014334866b03c61cc2304c8b50a1a008438780050dba1efc38c825d0d26194474082530c12164c6b948d1859e0c049bb812e8e631cc445f48cd8c3a2f7a398c61d0e611826167839301be38940f7831501e6182409748c38d9622fe30e8c9a913f1ae42e584cb1123044c44841d5913e075460948b7867a16a245ac6270ffd229e30e8c4c91471c6412e489f83aa18f45f84893a256132a390c719000a193c42087210ff120764258525079e2072398ca6f18fe1cc456b4885862e1e3a286c61d110914162828c930a1a298a282c51f0a0a2952448c10b00651a161678005021a112407886838436064a015c64300550a4634186850521222e37b8cd086b30d6406148858c46335243ec33d1fd103c60788c3c90f7129c33a41cd839a22fc5f6485f81160f3a427c7ff184d211e0dc925503e120162b48804906b149440e48058a4a16ca3fcc7190fef15ac2de461782221e4430b47e98e3a4c523eec1eb100904a62b98128874f1f345a687cd074e2de23e6cb8d06862d4a3e2d0651e3604f487047bd8c2230423d5c7f90a9d1ea625086748e771cec40a44bd897a042c35086be8f4b1e942b3856117dd1e96555855f154912960db81328883067402282ca886f15c426584a50151007e00f8d57086e110473240a98152066a08ec5710239039e1a181d701ce0bd2278c24109e11e5e06e82c8817702ec5bc833b15d91e561418dee8f2304443c84169816202f40b447918d7a3c423bbc4df05bd03ee06e8094802b005407d465d802a19723b3c015116d0eee00a83ba821f00540874721802a1e52364c0150fb90b5600a82d48d4700543e64321802a0c8223ac01508e903c600a80f083c700540f146a1802a233233ac0151ef1112600a84488c0b005430245d1802a17420efc01503bd092600a82488b7700546df45a7802a1e5a2c5c01520fd153600a8fee8a37005481544af802a384a242c015205d120600a8f7c88c700543de4439802a2e82219c0150f890fb600a86a0872700544234379802a1e421a5c0150eed0d1e00a867485f3005491542e9802a481a061c015018500ce00a803283ff00548ea41f5802a47620afc33d039e0dca05ccc2317ee02e40af8c0c83ab191c31d8bf4839b15942b18aa482d3005405f81e282bf122c8e34129811a16ec0cd84151bc9046e0ad817b0f4a0cc206bc657142d02ee19b833515f1025e04b8b270086133a05ccc011f0a305a05bd2410b4d02a6722819c814b0054086906e80431c64347401f8872398200ac015016e07d400f80a5063a356c17084ed0a661c84010882b0f95029600f811b0aee25048828d0881231a8c4c2405589322022029c65513050096329815e804307d40108015022a008e38e92bc803f250443e80550172007c4d681290d9220d423187670a0a134c01180d7004a14ec46b8053023e4184174888a804b154c4d680bb016e02a40298025004200542b7857101220bac0f881691126235c0e89247023e3f6c0a58f53206e40942d384c1014a3dea06bc6c9106a118c41687ed0a0a07d41b38579093a491c91280d7110a15c446840558172134c0948023003e26b40fa80bb016e0154029887b11d2141c08f89990b1615e474d907720c64134117853b0986416c1be8d2a8173277c0948023003e26b443e898911da1b346b3882f106a1f8c3fd8463039a15dc17c80b90a4e25b44ce936f1169073628f85531c42491c45385730ae2254c4b6899d09360bbc21b854c825307d418b90f7138d008e0118914823b04443c386bd0995008e011801f00aa1044293811903ea0df44d680bb016e015404fc59104bd008e00f80b70152008c0f8801f013e14ec00f809f0252008c0298021002a04541a3409f8046008400a809f022a0b7c05cc0531a45027e00f88dc804721f44b6801f13be008c04f89ad0aba147c0e581f511da02e42d087a901fa109205cc1f500aa) (ReplayFast.packedGroup 6 0x389a1bcc6bd0d6234042fe4109801204243ed865d02fa1b841b0c31f00a50426004817d0dc223ac3ed8fd0811f10747f1400980120de4205864d091e22d41bc840b0212023c6f68c291b8e00240be85ad082e184434641098c9a001488383bd06c21ae408485a6891f1c6401081611b7611f43ea872c88e71aec16882d30872219a1f0c1111e650e4630d869286f322d41bc840b0c9a11cc00487bd0b52133c20884f907210de61f088b50816123c27c8378891f00143269107203223a433843e1891e0de600488b50cba133c1bc85611c96133c1c8c391067e0f821c8cded02fa105c3088390891f00242d6440b80121972123c02f003a16da047c009116a392c32e4009916a023c2f8817d116a002404785710dc2001412384f90816044424784cb03ce1e42227c571089d123e2688a09086d09261df83af0a35091e0be808f001215c445a81111e6621c48788247180a371c1248e0b0c3a3742227c6db0a4e12843958f32848f023c1dc88b4811f33ec047421996aa158c5ac41e397960d0c5c7408f848e023c00488b503c608642b188a683c7123c0f14247811e18542ae8218819b1d0c1c381c709ed023e67d808f09f2104445a408f916a002406688d7048e078c602817d0dc20c7c1ae808f234214ac461844e83c71c64002864f11461c842f68dbd0cd214ac740859303c5091e0668009116a1f542bb856d03d63f5446188d70d82199c10c8247117e15bc24c8935023e0b3427087ef0fea13643f188250e66215417b85d319a208b41188266891f1f5438c864f114647b42478669038e237207ac6bd01e9198616d82e1021a146a12ec0a505bd03360668cfb04b9188675c8661160503360668cfb1b8e301449a86cd089f382c124c667066e15ba0f3c0ad015602bc0f38365049109764918614819b097445a8d830e62097445a8d83126a233430a82190a22033212ec64f001205f438d844f04ba17b433491ed26a24cac8488031043e367a2d4c5a91586158c55b45a98aca159c6194009801222d431090f10b520ee61dc840e8c4333ec00488af0aca08622d4c5f10c3a2aca004ccfb001103363668dc71c16475c41780cd0c4218ec59f408f82fa18742254009915e22d42d485f1011e1b0446686150cce15bc34d82ab00111a6e324863f19a116a634d808f0b5222d446b86e302c218dc10c85470f7e22fa34dc17d011e16a415486c1119a199c10c82470a3203fc0e78d8d1bc218fc34d46e382fa233430a821903a614442b7878d124115be30e8ba8811f22bc371856f116a023c2f8c5310821023e45a856f011e301446b89350d9a17c4705456f8ade1b8e19f86668adf24d4366856f125e091c30e80ff0dc632b23bbc2d10eed15be46b8935116a1b3470584f90821118636d8d190bf5023e38d864f0bda09742b783b91abe0afc334854b08c20074047493582fa2482499c3ab179524c637b8b70925f2c7c58e863f18f124a636d8d0a88170ee420549238a220862490c61d16d1235e30e888a916b22d446b491f800a194c841891d878e162a48dc65b17091c9632b8724806b00d46a649178e56106a45ac8b50c4e188c6124915a10a0d92487c5650ac62ad245accfb1169240638c85ec819b2f7c6688b3717520904066483d8d4217da3b3c3b523911d46505876681df03bc08a453b8c22320228fc6110a3e336431e8c508a3f18e43218c4e87231bdc66d421b843631c42af8c2e8437157462041ff8dee338a0d3d19518e2147c526417d82fa069c1c8821b03fe14ec1de82c18a62104a0ffc1a703fe086e0be8751059e05f40d386e10dba2404383883d0582086c71482df0732480a480ccf9034d23b667c870f0e1620442dc48b9800a177424187a18b8e23a21c8c39102fa1d423b3c221052e09da3a8c6230c22337a304c0df058914ee31386e112ba184460d4391834e17141c8853b077a177229dc6e1034e05f41c8853b0437171436e80051a16086c2ee8439102235e21c8c1a703fe1b8416081a683ff171436e80050bb638a438383c9076e379c0ff42c18b8a1b742ed8e2904961c1c3298fff09dd05f60d380050c9a05f4476847305821d9c45c839114321bd430443918e32193429584a902560e44316c5851b750b060d3864d117205f401081610e3236f41258d05058118262678611195e320c6ba8a72899f184456d44cd912212121b0c01912010b562f085db126a1aec304410982123fe20bec1a70c9a23b416a91070b920ef435c800520322244267817d09990b5600281a70c9a23b42f083c10b16392c69b88b905aa245c28442d59b8e069c47688b904960b5450c80050c9a17841e0858b1c9616b431685a91bda382a16ac1a711da22e412580050c9a17841e0858b1c96246c69b812b122e19342ed86ad000a0b541b080bd017e387413d890e8c5b18b430887a08c5b24542b18611187d0de63088cbc86c30de4060822106c20c521bcc0050c5a1a4c1bc87508c5b41b431683149237193400285e11a6e10e23a8c0110ea20c5248bc76b01ba3eba48ac61118dd243e05e8e8120e9243654d81cf03a6297a484c6df094211b2480c0050bc2176c1e485a691db22e446b48e98b92224246bc6271bfd22e667d81a6916f158c70547bd8e32228c3278dc311711e862ae855f18591d562bc833d13f516a62d488b706720cfc575468d9676)) (q (ReplayFast.packedGroup 6 0xf423c8c04707a11e3677083ef1dc5198e772916507e245b22d4c02f003a04520a8c09102a1068e331865503461dea15ac71d0b79068e15a804508a6068c8d3874b015a16a23b3c0ad017a07c2153c2a71229119636284648e63302c4638c0e8e43011c17046cd908e0e1203cc31700f11b2e3e482628be70a0410183e50479147653c8b4100b201da285c5f3080e0fec7844109898a0ecc08445038a1614742818a568a1729942858c948bdb0c5c03c84848bcf25dc61245b5849620aa115c53309d905467f881510d8214f42f38c07155a300451b80ff11021fac23585ed062e16d45a8811f1fb2053426f9043045608d4825832320b117b629e8745146e301c2708fdd16a116d6099903b03ca16d22f3c6250d8214f453c8ae11942321c07f88810fd611ac2f683170bcd17b62f68a788bcf2dcc08f86ca82a31d8c3908317063a1cc438f85e70ece1b3453e815115c91c7e3b18c07155a30046068a3716a2074444080ff1b611b365328ad30e3e220407f86cc8bcf179c5608a4f18e607445278c7318ca2d5c2468daa8ecf295c64a815115891cc63b18c23198229e45708ca1190e01640e880ff1b662202390c721184e1cc439085390ec646b42468cc48e7b33140e88ae48e63339c390c53923fd1c7e532811f16c11c0606092cc8dc71cf471c411b8672046a1f5c3eb21711b8638b869c8be73c3420091a4897b17cc25e4151891a074402c80ff200a203c0a846cd8fd611ac365c05902991b0638b831d0d3b4734376469b907e1a842dd42ef80d6019c5c34129991e0bbc07e81288b2f195c16f85970d764f2a2cbcb9d05be1a8c35d85968d1b013c38f46719672381c1e484848ccf02b412b465d973a344416d83b10782146a28cc519173a0c8416f8b390792146a30ec3b50a3510e65ce86f505be1aec16884390cc5042608482dc8c2f0ef4190406d8b8a01b230ac1cf0add18462a087408c071ac42a080f48bfb20843be83b70cc117c613d82e504f917b602c8f0e8ba719344c145b7876e146a2d6c66f0d6e3f422d4c87304ed166635880f48b171b6c2508525122d06f65ce86550bb61aec2c54135826604d47cd81bc8b1738f42c5445988b206b43d0886e8adf2a7c0eb8ad0864333ac19086630d7617ca266cb9d0caa40640ae85e107921332282c5051b2a283c5eb41098d7a0422073c33501cd159e19a85988a93152447844758d9621a2067c02908e9000e067800288c714ec23144af895e38222a3c709216914ee2e387668a3f018446f44a38d82234a184c4a310b905fe37d817e83b31b5c184407380ca01ca082c29703b100fe01f810488eb006c23a42658ab2099201bc147006d14665ce860486432e74190450d906218ec2828d95141e2222282ca9913da075c56544e19f36430c09844d989b20cf419a89e689b327a419c8a06895f1df425744d18ca204820ffc6bd05b207fa267cff30bf10f4e02383d2891f1b6c25085270e81113e35f8399097e431a1f0c4a10836212c085867484931df470482490f0d0f168d585550ab62b52183c58109ed07fe42e810985a222441e2851a812322d4084809103fe0f8422786550bb6178435d83a3077a0b7c07e8623099e14ec2d486cd0a320c1a227c1ff1f260f86311810901222ecc19b8b4281db07ac2b6876101da0662183c7010f7504a61d1812883ff042428641a78ae20f82048c623021222d40be8091034e1364183856f089e13440ff43078d9a07fe26c8091034e15c408488b5022207fc183897a83ff22d40848091034e123c26c857102223ccc28285ad0b6e1bdc705855503fd136604881a7116a12ce1de8e08891f069c04888b502fa1b8410dc5310fba185a0d3c0910212069c2f684d90b5a17c436686f70a32086c2db855d1ace123c7058637166218740468793093632aa10dc109116a086c3df8602891f16b437b810909b21b344bd88b70c29086e08485f10a32136445a809123ae20b43f6882f0fc61b343708cdd02fa126408f84e10aee23ac3ea831f05ba03f468684b283ff187465541a7821222d42478d830a8e069c10d81090a3e3e4c0ff8e0b021207fc0be86c10d3a1b342688b6f15ce2d2448d8e2c8a8f05f424786e111d63f44048871d0a8e13e43fe4547812207ac084817d116a123c47581ff0a3e3f846c18e2905be23b41d180fd0db648d4705882f0fc632242598563093230d2247c1090a76123c37b8109099e16a43668519116a147c70585631c96151a0fac03103e9151e3088c50812317f404888b509ff0ef445c448f8212184466c40918bfa147c08488b502fa3f8404889f3157e2b742b385190dee360c2478e0a812305f40848fe10bfa147c2a384ff0a76159428c80ff1636024491a44ff8bfa147c08488b502fa360c2e9865d09fd174e084848f02fa3f842e945478bfa147c084817d14ea29342d486f70aca151c52a865d925238b41528777043d147e08488b50cba392c28f465d9b063e4c5894091812220ba30ac61d1891180e30e8c988bfb042430e8cd48be3187453545ed8c3a31ea2e9c1ff1c1516de30e8cb88b5b042430e8ccc8acf188c2b345a98c2229c227fc4ff18c6146452a456f82fa2d9c3018b6a891f243c24745678c222b62267c17d099d13660be861d16cd134636586cd16b5133e3088b6a891f30bc2b38abe882f149c3ef440b877a) (q (ReplayFast.packedGroup 6 0x2948508024814b03840198009063a029416f841b0eee1adc35d86b1034639242418b2704aa024461386250a3902960708033062e002405285250eee433c714885a814b0b64070803300f20c7418b8009014a05dc68c8e490bba176c867870707c2089a052c0090066038416c871d00f20e249b58d190bba176c867870709420f8405240e1863a2384019890101ca1ddc0198079062e1ef409081e501b61a4c07087f482431c7440740eb87fa0faa072c0330e3a00244028525106a160407283450ff20ddc01d40e58066002441a83170b160f3a019c079063a0024072812108b215043bb865321060ed41e3851b00660b7c0758d190bb5056635c86bb0d5a1cac16f4121863a0bf418e83170242150414c412181ca0c7447090a110d9039618e80e500f204842a0822505fa0562112c6050ce1056607282df062e0b4442e81188243039416f82d1063a0c5c0ac8e1b044a0e040904225862e0c7407282df02b2386c11282d1060a1aec1c4870b0bb50c1670d812105fb1c6c47042258d621adc35e91630f25056618b800901ca0b7c35882d30d7a132c38682250712056427942258d621af493484f281cb01e418e831700120b641e880e506ee1d9c90982fd0a82044c6758119043e089401890910f510bf61e88317063a0a641e880e524261d9c1bb82d900f200242508ceb02260bf42d39217228a19d4182811885fb044c675800905b201e418b82fd044a046217ec6db0f521c2417e43d185b201e418e831700121c2c382870d0e360f442a08d4919d6044c364871e87a30f4470d90cf0bc202e620480b887a312846758113099219d41e785a70bb50f3e31a885a81cb0c741e780e50a810f3e18e831701ca0a6670d8777024321743c940e5822633ac00484a107120b6403c90a10cea029608c82a306090226125836480130024072831d014a0f3c1e88539024202220b4c1c702d1022618e87cb00460a643b6824b0cc200c414f80d72622022416243d18efa042441043cf81ca0c74170824b0012043407283cf063a1f2c01181eb05b61adc3f982cb26222e6a1e7c00901ca0c740528d150a710396052800901ca14fc0f5856d00461f2c29e81110f1e4c440cb40e58012029429e81110ae201e433883ce814b13b400480e50ae602941708107079e221c23140a5801202940728079079e194c48e43cf82422382072c0090fba048407283f30765089e1f98bcc81cb0024052811d242a092c098846f02420392080c8eb05bd03961f98091044d00e61b384891e6e41cc89890210072039408084d70efe108411a90eb06fa4662052c0a50012240c2378409073705f461340a587360024481846f024202943ee8d1109c201c4330853b081202441138a36814b0e6c00480790bba120c2e485c70149089e6038b51044e167a1d9ca350c4628da05cc7ff01710e6e00489030fbd089e6118bf709163032090c0090e3612043578121063a089c32685fd10b21bcc35587f2844f120400486af02420c7439089f7073614e41e583d100461f2c7418031072e00f4125822687370c7468a4121801214f429f81110ec20114090839182221df41d985ed021104862b8804f02221d8402283cf073610940f5871b0c6a1eec3c386b70d621d1c0908a09059635cc6f585fb07211abe27686ae8e4f15c42b983ca8d5f0024357811d0012013c240871b08de0f2c14287268d5f120400485710ae6013c1e544818ffa1abc004882b063a208429c81eb0eda1f2c1258d73038e1c04240482b8012382429e47fd801213b4704804f0fbf213c23784088d5f00242b8856d0a72002427685710ada1d8c41740098d5e1ff403c831d062e00243ef85691056131416f867111d61522415c82b0e3600243ef85690d5e1ff403c83170ea61f6c2de81ab108e0df469080e11062216e11181188fbf1ff4415871b063a14fc281828510b60cbc3ef485d8f761d9c10f485b80121ff403c86af063a14fc26386050fbd1abe00487fd00f220ac35781ed863a1c7a070c6930cd219ac06181ed01c1212e18e87de905f10242c4853f0e6244d411c8f3a8d5f20bc3574847a1460e5c6f1920b108120c638d886d003600c431a85ed098e0cba417c64d1b951abe32685df0d76171c357482b90561ff418e882d8122309a415c82d105600243fe8031003617b426283f2905b1ff418e88e100121ff4415807907920edc44885ec90571ff418e800900f233ac47088258906044c364480f8f760462357c89105bd12263578a63091228ea366c71d0d9a0d32285c32f0a151b368af916707091a2e366838a8a07140c34547fd84960b6c16887fd04460d323fec2db049623aa357c487091a28f2285c50b109d140e6fc850287431abc1d047f59b5a04623efc3f3109d1c7e01a884e82a30c7438b838a8013054412587770d821c7c3de8009023205443bb871f0f7a0df42e987de80130954237853d0646088c10f8cfb0ece213c48080db1f1a187c0048b348f7b216c7f9889a8e3f05443bb86c108de14f43a382550e3e1ef23efc6c10fbe054238fc6c10a7a11bc142824b02a219342f08e490d76171c16f90c7004a0fcc004871e8fbf1ddc12a846f0a7a1ef6427861f00122e9c6678b3514da090402c8ef48f770c8c39c83888f271e4c4958ed3045e44523c9d14b11ea43f2077c04701dd091e16c8047048e) (ReplayFast.packedGroup 6 0x1d521bfc15b0acd02a608987a8807302a401c8e3a867f33ac2474339867e2a8419c8b8082ff156c0bf41ab8ad206ac47b437b9a4e346a185c30b0b790cfe19e8335151d0cbe16c844e860b14847f68eb3027240c217ec13d1f95091e021811483cf071c45541ab9f1206aa01cc045048d00ce019803882430484580812103cd0bc619a82b98ac6372215ad355099d052604683ad0b8504fe15a8149027e3a4215aceb7028240d2052ce050995007e052801f02721512159c4c5054d089e6528a7d023e2dda0f8c22703e10a9e2d48790835706ac0f785bc806700cc32089fe850b0f242db4261878e18720f2d01703c9091e12380a8849b45f489082611f65091e04980ab06bd089e19b833b170107fe5118335142107c657a83351601068e2e583a10be9043608681a319a507b65d28bdd06862d8a0f3c33d1509079678e91bb07e246fa0d1c6410c8e316a0b4d1a904ed05964608241120d054636186c5148d048619f833b154104363218641189504262ea850481eb46f478d83f1237103960728f1a81e3243450e40cd866e202205cc8bd14f9022604486450c861904588408981122ccc3258c488113191c3248b1480732804019c6450c9229aa004c24b0072002401987cb0e3a05a401185b50f95012e025905c801300cc01c82db0d620b840838d150012216435886bd0c2100e60199351049600cc16d86b10d7a1b3401993510112092c01c409b91e616945474039806600e4004860305b500e601c800900660b6c22c88e5109e1ac407a8109006900e61258039011300cc5798008807300e4019915f069900e6019803905c101c61118d128073002403880390a82386c867824d017101c601982e10066026c04480708137026c358800911d6042c2508741098a20942a4409b80660b6a044c06b014e02c413b81f11c6900e60198745007200cc00486d701120aec16d80710d7a026c38092130bb1026e15c82bb0e36033417c4089807205443b380330e360e140dc83648073092c01c871b0aea0cbc42783cb01e100e601c82b90e3600cc04d80bf242602241c3409b8066026c17040cd8e8603341f684f6813700e401982bb05720afc03880c30e86002438d809b070e0fb4086873f05b5026e01c82bb05720afc038809b018504361c084c30a15026e1bd803305760024250871b239a033201cc24b0e361a2c019c00909a60c5c18e8079006600e4383810d02ca07ac0d191f302420dd401d80e3047a1f54140809b0c16161c2c28429112a119c0f08355266e17ac10041218fd204840ee41a383d6013c0f387d7109e161c2c285f305f245141a3931282cb043401c8033063a00240b2854102221ad47fc879d0721059691e8e1b0509043601c831700121ad4355815900760dd40ee810d02430a9c975410d86ea4f02036c2d9088500e601c807900da420c1da83c70a360b7c03c806d007200cc083846281e315041f3406d863a00e4019857305e6238201cc03300f20024036837d06fe03c401c84af242a04342b685bd0faa13942748587024241ea086c03301e212bc18e854100120c7403c803301e2013c01c810d062e0792086c1070222043416c8d49218e21ec1134039801201e4019806d01e20df401c87dd0faa15b427284e90b0e068c090c107021a0b642d386be80730c5c18e8079006601b41be80f1009e04847048e1b0a8205c42f2870f032e0a0c4588039076503c6036837d006607b439383cb0e920444220406d8066059403681eb0ada1c743f4816901e2068e0d1819681e30024178856d03d6043416c874b056a13a43ea406d80120c74019806d095e150418b807902ca386c0f284af1856485408682d90b4e03c411187928347210c16f416580da120c019806d00f20486083810d0d9101b618b803300da0f2c08882df023223ac17d406d80660c7418b8009034601b42a081eb0ada1c743f485b909ca13a48b3811880db12843634033863a0c5c004803306fa0dfc1ba806d0d6a1aac384803b02b207fc09081650b020f0c2dc854082cb1acc39a4121807608fc062800d0e12213c2f98581072e0fe415985b902ca0a042ce812083ff1d0401780d882b3364c01782e680db00cc18e8317001201b418282fd03fe487c32980250a8205620ffc24700da0c1403c831d03fe0d1447041ff9a9215040ff82de848f00cc1bf806d060a01e418b8009048e0b7c1698009062e1af4358874085fb11341ee424785b2011c1238ceb10da1ea417e43778cda098a182c06d210607b212ac2df0d7635ea036c30500da0e0412a803306fe0df403c831d062e0ddc11282df0eee150435887bb11da0e3e33680910d950e0626290ce86ef392419786bb0b8e130486382de860b0954036803306fe0df403c831d062e120c2ee8e271c5217842e485c719fe1c3c4488541006a16e42f3882904c5095618e88e100660dfc03681ed0796131416f86b10c6a1aec18b837d0f76130418e860f0bee1522036c255109600cc1bf837d00f20c7418b800902b21c3c32686550b7a2c9c03682df044a0b4c70d816d058e0244556862515c101b616c90cf00da0bf667f866d05330fcc2f3826282b305642ed425590960c5c004824d82b217720f2c59905bd068e18e83e7109d04862cd8ad481cb46f41fe91b481c3085c4f740b9879602e2052c38f049a404a019c03301c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6004835c82372d1c10b8b88822b0c6400b41098daa39f438980170dd903de3858cf881730fe405c40f580120c7a078c0f1047608cc8a340f19dfa08c476f40e587e22aaa070c56f03a218545ed40cf8d8a3702065c35d0075012e1ae804a817b1b6c3954039817a00e2063c13f0f8900e605582c8802f002418f80390daa005c359835d007635f42fd847b054a45842a5409788c63bf411c910c802f00e44758016808b431411c8eb6802f005c16f4029a07616ca00bc009063e00e416c80170daa00a408880450d7e07d490140458d7211240598d00805300242fd8449008a046200bc03900120c7c04b8029002e009c0598115043e031c26181c90231031e01480b3043e029c15e8912812f3e6c16c8009063e00e436a80cb0dd2025c25e82b3006a031a04bc0971c51031e06782b30a721ddc00480f101c20e5458683e1053a1ce410f82a5015a02f413f84b9074e377440c8213049a21340d08f9d22fe460c063805081c31ddc0708119053a087c056828704ea1962070c1cd0a721ddc27c80fd00121c442d781d501ca038408c821f054a19f461240f1819e14e43bb800906460b0c084839501e21c3c2dc88010bf103c60048043058503960d88a15145628a41e389ea81c32abc0e78bc2819f14e41a2877709f2033c349866b043e0462067c2a903aa002412283a7039a1f1c0d8811a81970b64004831f00721b54375870b0e1a1c5467c80cb08421afc25f83e7019d032e01c8009063e1b54375870b19f21c5416c844307ce03d2058c0c10e5100e6004803906ba038c1eb823c8073002401c80b1008b02cc053903f07be0b2201cc009063e0a2438980e1008a3a0c7048111104615c46758038808b002418f80e50dce03dc07084af05121c4c02281e5006a130425d8d59207a032c3278dbd04a205cc07840cb801200d45938acd06ba07cc0b6813101961a1c0d241e5856600d2098c58906ba10d40f240f780120c7c070853301cb0fcc25740e1808a0a240708009063e3a0c24084ae81c30a9c2578009063e0a2402284cd0a721d8c00481f30eee0b7c11182d302620a3c0728e3f01ee0f9c22982c70cc603844f244cd895e0a2402283450901039629c876307960d7407242a7895e01141538034823747c45a68a1516f22ee4549811b1779131e52988ad028e04ec74844af808a30643038c1e87ab0674267819a8513011414441aba04602f40d542898512002433685e704c633fc41c84fc81eb1d8c29c80f487870a7467f8274872b1c548ef438185660fca14cc39f05d50a2631286130c3e331a084c4b903560462067c35d0b1207cc39883a7019e449408491b68357037c16440e5886a039207ac35d074e448c11c8f1a819f432411c8ec0808b002418f80450c9a1c4c06787d1101a15c429c8802819f002418f80450e261394067809701e9069602c839481eb0954389800907a9033e004831f008a1c4c3268802808b1394004831f008a033c37481bd051212bc1618c2b10b5033e022811d09ca00240de80ce808b1394004831f008a1ba404b825509ca0114004831f0dce0b0c07a8009019f0b0c067885a81eb12ec2744097898a0e042138538808b13940048097034a195428c85970eee17c402291a701e9069600484e5012e069416180f58a120d747f880f50d0e10d422f828b04f203fc6b441a5850a0b7a04bc66d012e133426f82230531025e00482c309ca0c7c04b870b0dca176c35c84e8812f3e6c004831f012e433c3298802812f0024161866d078612fc263809707e62c342f387cf0356179c33685890e623f0c0d2814120f10f566e7872d07a91426336835d0bce13f61d39193224e08d478f44e580120c7c27286e70bc2177471386550d720b0c274d03d02311396272870b0bc1139600487c1063d109e32991dc834b28cc5188a2b145a28d40d28a26851f22c427e8427051e073c48241399fee3af409c9038889f21dc1f8c1d1039e2efa078c1f30526184c078417383e601643c682930c2608b42278afd1d89032e2ce817307e2032a270c2d7245105960b289ce85e715cc17944d78cda049a0b9c173211205cc54a8fe686970d2c13e44cf836a408a247c6df091d09962bc8264870b1be41c240a9821602a2265c60719c1123e16b90668913293c63981d11581120e24d82b889030f2c01a43ab98be0eac645446f841605a2233c0bd017e19da0fbc08d0cae1c748ef81eb0a8e07da1fcc3f91c29118e11b823b1d95010e02185f0834b12740d24441859e16620e1c1c3088105e60bc881288b3156c3d5405187d20142227c367121911064688c568843173444f40db805e041c351409581b6108404a43cf90720462021c043079d10a601d837526a1108638e85690b7216f42928f888813085c64143d784f20e9c1eb845e87fb46748cf83f11e0d0fe62888f44879f0f3c0b443ed96460cdc5c843eb8d76171c2e4825c87c30b0c08c40118076004485043dd9c9600221e8c07b1ea902d6119914a816302c405380b3016a33f408c406780ce142403543cf8cce0a1a035c06b00ce029c059889682c319340b043b387320eca1e4c57b20d90e8646a8be711aa0e821e3c33d00a9086e10d8008876b0ed4617864b16410ed63228643161d01f66d4807c87670f4c16f43a1855a2c0200ac6bb00290e468a48222870f0d0c3f2438583a6) (ReplayFast.packedGroup 6 0x934261803d06220c540248e09008327d40f98292807b004c1678cf70b9600c43a8401381b2039441a819f01a20b8c26981f904060784020804d007a00c41c685f124fe035499b869701d21d7400981fb03fa0554100403da6a21c14250810f0256482c01d82ff0c3600f434a88e082571b7c342410fa6a21b7c27b86b30dbe482c01d82ff136217fa072c6df094213142794011894233dc34d810f002103665d5819f01a20b3c36f84a102560394262804701b21a6c2a440d9834a0e5c06c40e5833e034407286b326a20c0c0c9854881cb382441a86df0942060c3cf84eb00121d140f98303006a28e4149825f01c9060e0c18042834b4d44934803a833f0b3c16f82cf034a33dc32a8bab0f4106162e78183803611ba0abc3af082d009e801801182561b7c23880110a4e1b7c254812b09ee14ac013852f049601cc0cf8e9d09f215dc07e82d7005e00b41d18307062a087411082b51b8e061405f9091061e0f241dd86ff0c6e055c15481831d01055e34981571661061600885270a5612a4016812b0dbe0b5c27b8027060e0c54039819f043a08846e382b50a5e092c27c857701fa0e8c711858f061e0eec0c28637166202c413b41858dfe3a7401686930c9e0aa412981838be201bc0c184b70fd61f8c2498477100e0dcc0c285a1152d060e37f8e9d18ea22340c1817d179d0eee2518e9d0776154432f8c74861f143418783bb82fa0ce2187ce9d01221544244421d805e030410e909109c10c1e12581c705fe4d1408c4027849604ac16b802f00320eec106830e802300bc008810b0f21004600c84a902560b5c01786df00220eec24793510e5e168a008c12b0dbe11c4013802f005a224490a824b063212a409586df1a920c1c1e081a500210f0621385ab1af10ec69a7838a875b11d46524395872a181c3068a6a872b29a430c8a7084c7098c67f8244871f39d41168e72870f0eb4206437d9a720ff201fc4ad007e148c20c875883cb0c647d581e486ef30941568e4c82c30cdc37d816085d3096c84542e58a5214d408a42d585620aac59542d38df60cd444e42c9867a18c40af42c789421caa15dc3351aa90ace18c87830a52005a153c319088e14b400b42a58a0e34a2147c53302390a26298875281f71c5407d40db804e036a10dc885043509fe2e6868284cb155c75f42518df60e1a126c4a709e5091e67d88ec847b155c23241f58a6e00220f7c3191f6207964fe8016835f0c3400b8d1482db3a3c3868826811f1f8c3fd808e82c319141a941278cae23fc123827c820b096c1ae85d081f71c5c0f640df8dc61fc2051c0ff039e1dba03ccebb026e3a4a010c02102da037c051864d05aa15a46b94021800a008423982da804305b438c80a30c9a049c29b8cf302c200843ed8f93012204145f5829315ca073c53e40218c9a0584010807919f61cb203cc07908e64dbc04880a301be05b40b0871919e6193409385370a56008418b81e501f607bc7cd81af1eae29f4149813d1cae08b472c41ef81f612c40d7cae5168a01ec62f416d82da07bc0d78cfb08cd07be38c864d19f618b20b6c64d0041037e05187d702da27f47ae80df03e905b60b68e4b009d05b605187d70ad6193438c8cfb0e22205c35a86b30d6e06940b685810479028e0518e490e32193440189fd0a6e1ab437680df9cfa005a051c1610ba60df406f864d09de14540f78db7037609340d280a2849b19344208d37008508f6327845d08ae088e06e893e84272fac66281d315c904a61298e810865023e24d812880ef0e441a6407380e6392c7138cfb0c9a0f041d880770122048c72485c90d66278c662808f04460d341098119069a030405780bf063e26fc38d82e904bd023e0398e270782392472580910246278c2d38c5f19ca33ec67085c90d5a1ae4095823d0182088427b8e3108fa023a11ec0731c4e33ec72483c11c96024409189e318be339431e840b191619341d880771d3a38cc35d83a31b761c6c5f582df07d603f457280b9067a154203bc837082101ce1268e291c96378c0918091000a1b6c34f85c5125238b415283b119f21c1c12884a9047a0bb42f188110ce6421441d84110f7e37c404984e719ce0d7c03982ad168901ce03982391e0201dc3ba4073a22e41048478f872206443c039911084a316ec680424d849a048c02d424d849a19b4122424d847a0b0c6f884f50b62098a122c245047608dc76b42459e0a08e488c423d824619540ae8d7b0b8a1d441c742318f920dda047c08f196d084e6dd871b063d08462048b58824714bc208405b81221f22007c3f509aa016c39b928524d60f6c007812283eb19346e7871308fa239c6dd41e59cf238aa0eac3eb1c91074636186410691073638988e683931b5437540e181c2220a0d2c6b31af506866c2835e82e738048b7416d8bbe1c1c35f413f812234e2093c7190b660fcc2088127057a490c0048bc30ada2abc5a98c0b183e0dfc5c6412788220fcc416411b893a099202bc057023604c401d411b803a00bc018854d0be5015e0188057184a1acc355811b1092049c2fb897682370c8c10f81dd054a19fc0934057a6a200c40b6820100ae04fc08d4057806205b410086b30d5605cc99582e501c6015c11e83a7065617ec2f482bb0afe09045844173846207720b6c7050e0e0c8c829821e827f1acc35582110bf5)) (q (ReplayFast.packedGroup 6 0x17600088752412019402f8d3b0a3e0d7c4218d65005a1afc2c7805f00ca018c7d180c108fa1f0c4e4875f04423e52000c05d1aa2000406a871310463a74046890b124a25544b78037066a1b141a48647037a26ea02ec001135e276c046805d0916255202ec06100ca018c85d90ab04da1994857867f217d00de4cf800fa59e48cc030806500c6153c48589250d4e0cca005d2630dae348c27b8299017e03e2000c0010e2602344d7895513b6274c032805f088a1f4c20f92cf0c8601840318583121624943528332800306240c5818d011602340b8805d00d21c4413982710016000406886a305be0b841ce86b102b20452000c06500c645dc868806500c640240818000801709c4139805d00ca018c005852f01e61a8c00791772012434482881370001003e1cb840e801709c4139805d00161a8c1cb840c801701940319177201243448c481450003019403190090132002c000809d01a249bc1ae836b2301001e030806500c6001c03487f300de09c403890a90316003c29b803680e301a43f982710e2a06cc2b688fd00c2018c7238de307b20b9c03880bf035216cc0178189025e14dc85390a52052018403190ab07ca3a844308927028224dc85640718e2a33ca037c71500d206cc2b688fd00de233c45d871500be018c7238de31f3e3e942d983e50a6e24dc493406f80be019403780690fe63e2c1378fad00be019411493551f2901be03487f304de018402f80671ece3d849aa82291ec501a6032805f00c603540348d2f00ce34ea034c0d5213e02349868069053e095c01d80c107b101a606a926300ca018c6b58df3022e22546fb40078e2a019402f8063000e03549878d2f1be64c3444a8cf2800f001c037403f85a20b7a01bc52d022a0b82007c56d0312447a003c027001e15b438a8fb10a6e001c01b8e3b007e01a40c485bc80d315b4032805f00c606740f48fa31cca282c0948f95045e3eb201fc5370e2a38c42d94037804e3ec414789c90a6e0f8c0078e430fe615b42ca817100be018c01b819b09620a0c01f80691f4e0bb41508f971f8a17bc7dc406980be018c0348f9f1eb20bb409d8f91042e215a034c4ad12dd00fe032805f1f6a3ef47ad813b007d00de29b81710132002c030806300e206240348d611fbe42b485280371d4101c629b856d223d01a604c800b00c2019405040078a6e3ec400787f30e2a05c404c800b00c201943fb8851000e01a4038818908a2028685e8ea71fca00dc85b407181a60e1c90540698c9e19b4032805f089a11547de8fbb1f8212c47328fad0d02051c53d400f8fe61c54034806f0a6e003c05387f7089a061c28f406f8e2a27f408a869c80d304443f9863700e201bc01a805f00c606c448888b3125a249c19d82ab00d2033a037c071020e1fcc38a806100ca001c327806f0a5a045405080a908a242c2054c06100be3db47298f6701d60dda050c1870e9e33ca037c64f000e15b4053806f0141029e2b6818f0b790286030805f1eea3db47298f6707fe0dda038c5370819003e38a8537248615b4185800f00df061c2de400f81320004050809d00c2017c0cc8f751ca605dc7a88141001e3dba035c1f509d9019e6c881a0809b031406a40278d82278200ec35706b1004e00884a10ae20074088841b00261b6c01387951fea13da013c0270011004e013830d002203d4026801d0ae204440cb8011002619549a8815d070601c2009c027009a0c349a88013069d0136088801d0ae2106c1868011063e1e547fa8d2305b90076088802700120072024c37b0271007600880270092004404885711d1e0c7c20d835d1a723864026801d0cae02341ea827c809b15c4747841b004e1a343a6401d802215c4747831f0942106c013801d07aa05d468940498ae23a3c0488e33063e106c2508ff907460a0c18483b700fa01240ce8d71036a0d8c1be884e809301bc0c48939147228fc5368a650abe1b0c24381ff085900f6392802710d60762013c049077e0ebc008803d004e121201ec0a701662dfc5d588e51089009e0d385270e060044250804d007a0a1c055816f004e0c7c36b84f2804f004419f8d0500920ef429384ed004d00f60268011067e069c01e85270e06128404880670dae1bac385818280cf0f0c18f880b04610136293844105b501262938412807b149c00887030e1234cc6f1803b06ba13b438086ab09421adc359846d249e02f4846802791363372009c71b1045004600981a70026009c12585270e060b3c250803d0992224c1d78745009a33dc02480110b9a019a026c6df0e0e010c0b48de3049e00ec106830109ed01260688703033e0b3c36f84a119ee06143288cdc807b004c01387030dbe128438787090305009e2938703033e0b3c36f84a11e66055c20b89091f061c3c38483bf004e2eac3d48184803b217c7fc4013859e0b7c0cf82cf0dbe1284009870719ee00f492480490b9e00741cc86510cae228483680350596179c12240498012004c32882cf0e0e01ac054403d8026194432b8707033e034416784a1007a20fc40e85f9210a0d3408c829b092a26fc048825f198900f60cf801301a219441a7401397561b7c2508013007a012492488908093036436f82cf062a004c67b8311007a2eac25084f30d0a130c0e38711009222441059345223900f6167801319ee036407288350dbe) (q (ReplayFast.packedGroup 6 0x3042fc83b106c9007606a80230fd2007418b8700803b07ac06a80870fd21db400e80d50fd215b4004808f21421f643ea90f90122031206ac1f701aa1f54723842881ab15b43bd827303d60664076874f0fa903163e48262811f14dc276407785c601da046c0ff110214046d8401397d606f466b8013017e02346624013837a335c009808d806e18646734037806e0d12009c05f00262fac04783351769004e04683b90222004c21b408f998a15545f58c8b0172023c3d88373055223fa05fc1d714f902ee7d88c9c816b1b4c39140b39df2434c09e9054815706dc0ca4013802614fa028cfb100a1029e01a8016813b0ea4013403d807a00d201bc705006d012e53e8027006a016469c835d1e0d009e0258aaf00122f0c059882d01560734612809d1832009c38a80a726a21c442a98a39036201c2059c82d022a20b44fe8026809700d40048027014e20b43f983a706ba038a013c03500122f0c6078b53016630643618027184228e431d81d705a62e32013c02706ce154c74e87cd009502ce055809d814e33e2013cc0f06ce02ac41681b1155e074c04e8c1900c23e4c1748c25161a0ddc01381f31b4902760e9809d0ac206c400180b31849000e6aa8493000502ce0e9882d0daa029c38982bd039a13e41598a390f12300c0bd805e80af032c02b933f0a95012e416830d022228e408a8135009502ae60f882d0c1a309403080aa813b0cf404e40ab8c0e3062053c0a7105a1c1c38791b1184a002405582b1178502ae0538655001200d41d38c190d86195c31b809d17f22e348b780a98ab2017a053cb0d0152029c60c800906ee0b0c1078035074e0d7488640a781523064053882d0c0e307c4fe8108814f02ac3878707105a38fc054800918321b0c05d8637036239f41d3835d016a0cb4059842b017e029c06282ab160a2c2c11b8918818b2be45db893d178102fe4168e7d0e1e1c1c71f80090e1607640d78a39022a113c0f990dc816b20b473e87a5035e3a72059c0a918321b0c00480bb0c6e06c48f8836915f22f044718b78815702a460c8619184902a600480bb0e1e1c1c4168de90ca60b0c1bb80a9006a00246128637105a06c41d3835d231638048c78115015647c45db848b177d02ae41687a5061a3a72054c70f105a1c1c6f48c2500120b0c1bb8035074e0d74028866d12ee464a053cb0705562f42030c6c119f6029c030872d1b9d029e32687130d31018632a85db0e2619542e2806101522e740ea85e1014e2e62054c71300c21acc32a85e11ab2114c5cc40a784461daa028c71513fa0454473400180020142050c8d9055a0ac4581409d80122f0a038c6410d860ac4164403581a20e6c03880348133083c66b408b8122084a038c0710e8a0c64004800501163e4c27783810632002427780471f2609fc36e82cf0f0e036c22486a9079615340c9803b2522049a045c00500e21b743a28319059e002404587871c7a13bc1e68449072e0e640c9803b25224282045c17d00e21b743a283190012125c04588e105860e8467c85c503ba194c197408b80e233ec1c040718e8a0c640be861319c101be0488a7c80d3322c6628ae5047a2ed2033cbdf12662f42032c0f711cd018e62384fa80c305743268e1d1fe60adc348405f812232dc068806316be017c5ea8091196e01840328cac80c72d7c6578a5b00be2f540488cb700c6302c5d18343066a1b442a187b3265232d47378c9101ce181c65480211959018e0318627196d018e1f1800900ce11a4030cf931652018403140678c2632ba032c06700ca187c605406580ca01a415e8607195d01a60328e7d16be39bc64885371952296c0738ba280cf024465b40658c3232d2013c64503a6468c013406397aa09641618cb500c632a4322833b0556296c0eb8c390f62019403383c503e636946d38db880cf0c645af80631952075c322806718da3a7436282d31745019e172811c80cb37f46fd90d506a207cc68a8e9c80c7018c0df86251815018e19d82ab06322d7c0f78caf0f362e8a030cbd5039a0af40f782e514b6371c6598ca91d3a31b431f8e5480bf0b8c0488cb7063a096c03b405d847602d2026cf9b0a5e0c7a01ec617096600f40d688c1114a266c4a88165048500f611283bd0216209201bc6510eb6108c3d3868e804f1ec40ed400f8d8a19ea003c6391c5d00060488027124a000400388c48003000419e806100be018c155800f006e09a437e818108621edc99e400f801e000201bc16b0f6a4cf2000c0011151001e000802700c2019402f899f1152249419e800712de126c01b400793c2001c4d78715000222a40138925067a267c026806100ca017c2b4803d1316127401bc459001f073c43f400b83de0732003c0011152158401389250f0200dc3b940038d86329a000c9e1004e001c00080d112162314492862100c223bc1a183310f461ec41b640018002002c28f92630006019402f8fbf001e1b5c27b84a91c8a3dfc7dd859b135d003e000805f00ca002c28f92631eb6000c7df898b09ba3eda005c06700be000403180031f5221346968d2f00ba26bc492890b133e002c19a8555001e06f474189bb03a2276a033cd850f5a019c000806100be3dac492890b068623bc18c8f6880bb262c4d78579133d000e000806100be01740e081bb038a3d7c7a88f6f0b12134c72980031ee5) (ReplayFast.packedGroup 6 0x22c37d833702c2003c1a8843d087e1ccc40f86890cb600bc6ce815f01aa04ec075812900ea01bc05c821509320a9447d84e30afa0002009c007004a19e474e8043002601a200ec025003a3e4c034401d804a19e400e8006804b0094003824b05b623ac03b80d4805f092c003402581ca03d401280e9005e036402580210122001c00c87db00be04bc04882650fce10ac024828c8097001c004871b0c9e0d14480814506ea2372017c021015d009603780f50a26009407e80ff005e036c06c80070fb64c7c179804f01220124097878500bd00be003806f01ea144c2ae83170276035407580ed005e1fbc01bce3900bd00be24c86c50fc60dbc42a85bf0746219c04885c101b10096003806f0a2615743ed808b018a017c08480ed09360332009c009004a360c02d84d6800f00bc07a80e5000e036c07c808b021221f43d882b10281001e0458013009601ac07280f301da03e401b80c50ac61b1403c80d9000e1ec40ed81cb0212033c217800f08fe0abc133835b02721b740628049048e01bc6dc80e880d7012c009806b0c1a04e2035c0351b0601a630c8090809700bc07a401381da004c07c40378c3206f4048401381aa004c01b80438152024c081403786ba04fc017808b063e385c08b916e80270d7409f802f011600dc009811d058605ca01bc02f1d3a00dc32b81bd05de0c7c330814911c100de017811d018a13c406c402f81da0264328808f006a0b3c025808500861c643378037102e01a467985b3010e14ac01d83d905ce03040a28031005e0884319831480d3391c0f3803a8087012c02f80990086024408480f901ca004c05c80f3066a120a025c05f0132010c251809102560424045815906a610f407280db0936056c025806b02fe01a41328809082a072c1d1812f09f21012047c05f0132010c251808b027e023c0ac812b01aa02ac06d408f8132010c25185ad01f23a74045813f02120cd4047404386c2010c725803480871944021409981f2049c05680210946031404c82ab01ca04240458093021e478a056c0c5021203e474e808b01ca03a436280ac8127155c02f404382ba06f402182548117022c079863d01b1022e04580910c760362045c0d90c7e0f74725803506c20312008c1f30116437a002c09300220014004813f06ba01bc18f80591e0d024e27f80b3012602cc002810081670044057c1350121024e2938005094202f2008c6d70a520014163816c800b001400881790069004601e800581a2092c0488011006a069c068812100220344024805f0d8600d40d384a10022125c08980d102b20ee408a810b0df20ca426d8093000a077c09a40938e1203646e98d3280d71b14035408f81d202fc314408580be15c4072849b0d8a03e42b680e90ae603cc04286f90aa6023c04880b90126218c404802301fa10e406280ad9b7201ba049c64b037a0312047c0e501720ae2042c0ed066a03e2027c073009d01e619d80f880d7155c3bc405381ea122c074401d99ba016c336801d00a5012604c80c4803b0c5c131401982ce002404780e50012023c00c806f01fe036a00cc71d0ada07ac2dc80fd03d61d8438e8019015a03746f5838b003a0c6c25a401d81fa07ac2b6819700321f74064806f009202bc0e085930a5601e200cc01d0126499c07e809300321094380401981fa07ac2b6819700321f74049806b019200743b683470382030c15182df0d621aec042409383d6176400c801d03d61c741c482c501fa15b40cb829b052e1d843ee80c9062603f41c4829516f6021603785f700b6043c059401981fa1d840b480190fd21db40498085068e1a4a049c0fd02d200643f48761003a42841a28093084a495a00cc1eb0ada065c0e0876d05f211e421481eb0ada065c0e082bf003a1d841a2809300320d7a0b4c1eb0ada35ca03cc19f004e01e20b3c0fd05120022055c15b02d100563508167015600520d2ccdd1f561b640d28b6b0c322d920d2c60d0c0e2d9a0d0c0e90af203aa013c3ef004d067e2038026833b0fdc013419b8806009a02cc059004d06663098026832b187c013419387f6009a0c6c3e9004d062e20080268313145c0134187891a009a0c2c50f004d060e312802682fb0cd43cd417b8dce0a9a0bac06105d105c6115821a82d71adc1bc41698df6127a0b2c2490011058e01a813e82bf34fc12080d8809703fc0374017806a005c025415980be156c06d4137852605640a181371d0e08b47444159871e08e417e415787e6009a0aac487004d0516334868e810f4a040a287db1ae2058c0a287db0ca2341c04341458fb61c640dc8651115505060af806e8123024466b40138122004a05fc091017d04f6048873c807b024401e404b8122012a04cc091013101a60488068827702441d641398122338209ac091099504be04883aa80fb024403e412b81220ce2090c09102410436048810c825302441134127812207c204dc0910135047604883a0822f024444c411581221ee2087c09118d104260488e328207024461840f981222faa07ac09119cd03ce0488c5e81db02445da40eb81223292074c091198903960488c8a81b7024457240d98122339206ac09116ed03160488b44810f06e41c9834a80470e94013401d81aa1fa43ea81c70ada07ac85087d921f21db4043801d0046030c151811880471fa40e381eb0e3a)))) (q (q (ReplayFast.packedGroup 6 0x5e00b807c80b7019400c803b00f60354037803b00320a0403d801700fa1314036806100b501f6792819d238101ee06680a680f3012c04e811480ef02ec04e80230165019601d801900fe055a01dc03b00f2019201dc06f00f201ec768828100fa0a5c01d80c9000e0a741918d01015a00c410480771e323c942ea81148077001c67f400f8076003a020c03b0081014601d81e280030144000400b8016000202bc03b00ad0186030800080cf00ec033404d807601320a2c03b1ae105060ba8000827f0724000413d85ca000209dc1e50001032e01d80ca827305ec0004105820a000207dc0fb000104d601d81aa816300ec0584039807600e2097c03b204504ae01d8bba825300ec0f64127807637d2092c03b0c41048e01d84d8824300ec282411d80761e52070c03b01c1045e01d8686822b00ec22541138076117a087c03b0869043601d843a821700ec4fa410993fa0002081c03b1d0103e601d8d0681eb3ec400040f39cde0002077ce83000103b6429800081d735fc00040e988b60002072c1250001037615e800081b71ebc00040d98a6e000206bc52f00010356375800081a31c5400040cf8dce0002066c6d70001032636a8000818b14d400040c38e260002060c03b179502fe01d8aa2817b00ec5e940bb80762f4205cc03b178902d601d8bc8816700ec5e340af80762a7a056c03b06b902ae01d8bd6815300ec0f940a18076286a04dc03b1449026601d82c2812b00ec57d409380762bfa048c03b169d023e01d8be8811700ec5ef408780762f92042c03b17c5020601d8bdc80ff1ba4000407d9da208dc780407b80ca00ec00080611da208dc780829705861e5c0ae8f93114101960328ed080f301e4032823321f501e611d80790472444a03cc001001a01bc0038cff053a0c8c36a802d00621734924817500ee104c2978535095501de000803b097e03bc1e980d70ae638fc161407580760282038c60d000227f405d406f9cfe08e4800406b80122aea034c03b0ead019611682391dc5016e0c1819919bd001600280a7003100a6014802b186e014e0738b8e805300a4651404f83123c6a004c03b000e2d645e8804f18ea002452880e71721013e01d8001000e2d6400484d317a20cf400c80a714a23ec40e7811f0422012c03f85430f664ca41b88c8905520aac3b48b22809700ec14540498002195438a8019014e14dc40140098012156c02f4009801231fc0008c670246060c00080611911002601d8bd10012294402f86f900e100260248c7518ce000400483190a5a017c01d800117a22d6464482bd19060dfc5c84049809200ec5e881d3067a31ac001404980762f440e98595000200ec00c831918ce322473781f314a204c402c828b1d6d010e5a5811f172d00f602383cc80771b0400040358306065453540178316005a013c19f0326009c790401d94ba186453140198e8a0064103834c803300648b4834c803300741a68297003100be8038a668043376c5b1401d80021b840038001086a0084030801d00b219741618d1300ca0e4200ec021003a344432e82db173a0984017401d8002008403082c30876007477d402f80020084030800903da3c340aa818718b90086225819500420b82014c0e71765008600086f104f200240f680fd004200bc08884351f360a2c280858d0fc21fac3cc846b0052047c827814b029a075c1198b83064e02d2017c0010de200a4000827908960024007861908be073421a8f9b03e6038479e40298002112c007861908be07345ba4021853a0d32004c0010e2a47ec004401d855a4f32004c00100a2000401a8009092200741eb843500b23c2a00ec009006a0d7443c40199e0e446c11a918a802f06347954013800214bc23040118822055a007c6070895001e06880018002001400b8007173a13fc1908285014e0b6a003c01700260084007800109fe00f40038005063e140c00840138002005c27f803d000e0474161831f00261b3a00bc001000e03b400780db002e03a400280eb02b20244361812b005203cc3238109069248cc884805e802f003c06d800702560564048802901e6191c00b80190d86000400e862f0396042407683530c5210c401780c5009201ec135832b030100be00b8001003a18bc0e5800f0032001c09580910d8600a4079864702b20b04084881b075e18a41a0802f09a1007600780290039005e00b8000805f00ec23c9090805300041dc8017800e001400b400f80023454002800f014d009600280a6803b006406d80070256043404886c302b204241b4849300de001c0e7811706e5006600380f88027001c0b14011800e0004002853f0021001e1258006801f09240004007800200241dc800701b2003c27f816502b20244361810900fa026c1a49233000a03ac02f8001000a068443280f2801f000400483b909fe01f400380910d8601bc3ed824902120564000800501d603cc06d813d01d203b402985070101001e00080050e3a00242988569005213fc0488129000e1f6c30c80f4800f00040b880db00120ee407984ff012a031402483d08003001c01280090026039430c809100020064037824b01aa01cc09d80eb0252321428087e10fd61e64235814d04660bdc16680ec800303b4012860d0272001c00486190122360c079867900a603a42e280e50d8a007406282ad0026) (q (ReplayFast.packedGroup 6 0x12940a190e08037025c00f8003003603fc09a803f005e02ba00fc00301fa00f4017801f004a0462015c0070159009600a802505bd007e01e802f00361b14003800301fa01140568097000a0ac400383050506065c2b6805f0ae604a401886f900a2075c015833b003e0432022c03d005e000c00d80ff000e02b408b8096805f000c00d80ff01fa026412a802f007e186456b402f800603f4017403d800603f401e8045007e00be0178134807f001c00180fd007e0c8c01c8007026e1bd40964045800e01340568096807b000c00d80ff15c5006e002800301fa006c12a80bb000e00f474e8c7503ae32245ac8c7f0d8619041698b90807b000c07e802e8037000c07e801b005f0c4c016401b800603f41898005017631d40eb806f0132001c00180fd003613e40a38d4701aa00f4759401b800a01bc04c81dd017631d40eb80051d3a01bc04c80bb000e012c0568c6b07da464470091f121ae006c31b83b523da02a200cc0050176140405e40038006060c00c4003803200bc00181090002012402280050c321834038850118ed0116001802f0212012406c8001000e02b400c804520223e6c0d286ef00e1011608986010229000e0178003003201143068084808b3e4c02d401f800e186430681151f26044a001c0070032000c5d28129066a007c5b18c9705621cea00fc073000a31d43628e9d000e2d8c3b891788007001474e801903ae007c635804500e62e4463f8335000501160038043800a319c5c880e716b1007e0eb80070032144c022801f0b1a1fac249846b0576010c0a5404580e6001428986c503ae3a7400c80450c322ea2022c2b10df60cd41488b3c803f00143628e9d000e00645ae8b97056245c431c8c9e8033001c056804d012e00e400c808f003e04bc06c8410803f001c02680ad008a007c08480d90266031a00fc1d7198500660028007009a02b400c8059005a39ec0718097003e04d475b808301c2110c023891f0e9500be02780550306001c04c802f0212036407a8075034a01c408f80650a0240347cd905880cb001404c800700ca3f3c0e1804b2015019604c80071f36410411c8e8c805f0154017805b8c32022a017c0990306015403a8005005e186463f402f800a3a74003861919762cdc5b4851303ae191419d802f00ca035c64d4055809e060c0028099000e013c0398055017602f403a806d0122016c092802e80b7001405d8e9d0ac6392c000860d01690156092804f00e60264003807500aa2ba4592810d0e762bda02ac0730c8a016c0398e4b1b8e01540348f9b1cee08e47fe4055800a2d6410c850100a901a600280ad023e415c028804b0ac600ba02dcb5d172e13c464f402f823e126428088091c2235b40178d4e809f001c056804d0132025a026ca43011d001600280c5002100ee64e8a7316da2eb40738084806701640274031821e012c2898128803301ec00c402f809a0062016c13b003100a609c8018804b0bec00c4021819e006200fc2d90031006e03f8018802f001c0984015803201f4019807f09f2072c00080a9028a005447c801b0e1e154c2b8857300be1a640038125003e035c3938016803f1be40448025003e0d44010849b0f6204a401d80b9057202aa012c6c30d8a31fa010c6f90112007c32f849b151a0084017802900cd006e003801a802f103c00b401f817601bc59e401b803200cc00080f9028a02a403e80c9027a049c00f821f003600b401885cd05a2041416f80fd004a12ac06b8068803f00640008145002a23e408c4015803200cc09e80190066000405480f9028a01f403f80c9000e016c0498095014a029c1d98833002a19cc0d180010152032407c80a71c7a051400a81350ce6007c0c88107024e097413a82051079007e00c8033000203e40a28015026a02a4064800700b601fc0498095014e01f41d980a5007e087c12b878b023a007c0784015803200cc00080a9019203e4003805b00fe024c04a80a71c7a35643288699032204bc2eb812b002a17ea053c00711d5029606482eb11d60e7a04ac3d90195024e3ad91450365020e041819303163c62041d1b3033e3c4a00fc0d3021e007c028407d80c200040a280f90ce603aa019c03301920354068870b01ba02a409a807d031e09f203ec00701920354068814501ba03e4339816b05bd00ce01980c901aa0344054811101920354019870d014901967078e11167900f606880a90e1a0192019c0330176032406a80d101ee01f406e81450c12001c01e808f01920354068805b055a18640508513022a464201ec0950c32024a019c0c901aa03dc06e803318fe186464440338192035401e80d100fa03740a28609000e016c74e81cb024a032406a80f701ba029c01986c500ea020c59e40338066144c1488b42814f1b1406e82ab06e61ec404183511b9a19145898d8319a9020e7088e030a26043a03ec0dd0192035406880071d3a072c63a86c500fa2d8c5978cc30c8a0b4c5d2407d81920354068808080df02ec1559154807b001c06480dd01aa0264068805b00ea01bc01e819b231d01be781819f2331009e06c80c518e9005e013801680db18e404340698106009a032c1770239016e92b806880a301445aa403d81f60614025403b85aa0dc2004c0091579009600c803b004a016c00c803b00f601bc140806505b20e6401e40658076) (ReplayFast.packedGroup 5 0x53a00ccb5500a6310a00bc0050022000407482a90c9e0364025800f000e1b0c00b8607003200540118b631262075c164823f008a2a1a011c0050022000407482a9001e03640259171004600a60eb8ba48047003c000864f047e02340228a908033001c0258b6d22e22eb200bc0050022000406c800f01ae18ec00b8607000e00ec65e4017800e00545b88cbf03ae023411f80ef15bd003e003800500260044000809b01ae296401a849914de003c32d80ed1482371c1788a12801f004c00280110002281406c8a6701ae2964537804b14ee18ec2e0800b1482046c02f400b8026026c02480e9055245c45094005800a002633c8000800b0014000809b002e002400580e300c2003c077803f00a20164789400f807a0024014800b80c2001c0078112801301840038009032a0452004c00700ae018401e8009013a0144050864f008a00a2004c00700ae018400b800b01de00fc78980590011002e030803d005200260ca80a0800b005c0048015000a0004030800b007e020c003810f00aa04a402c88ca800b00240008015000e0184005864f00ae012c00c8045000a008c0878055022e0164051402380c2001436280290246008c0ca81208047371c00c804b002e18a475b819f016e223a002c1950009002600b80070046066408980e300620024077802e8063005c00380230332044c07180010c9e0114539802980c2005c02c8033005202a40ca81211d6d008e0cc80070226005c011802f0072018402c8031007e236c7894023800e044c00b800100c200fc0118f1300b229ca011c023008d0016002806a80ab001403c4051800a01da027c00500cd006e00d813e809b001463a404b800a3a72024c00502a1011e00288c8808b006c8f640418036039201fc005079500f600280ba801300140044039800a292201ac00514a100c60028c76805f0014640402d800a320a015c00516b100960028c7e80430014633401f800a006c07980bd1d3a02ec09f84f910aa1f84919808123a2030420e8086803b03cc64d401b8186000200cc005000213e43b180cd01b5004e030800080070f3c04b40018002001c0018013023200e400d839502de0062009c0130003000400380ad0006043c04b4001800a001c001810f14260a7415480b10072026467f83550002050413d8e9d02a218dc8b7809a8033000400a801b007202c400182df0d760074692809e8027006400d80390162000c1ca8035002a0004009859104be007200dc0991af606f4356802d008100660018007021e02b407840038056006400180fd000e013430681010225006600f8003000e03f400d8109005a006401084c71e36))) (q (ReplayFast.packedGroup 4 0x29bc10b802715ae008c079801d002203bc014802519fe04540014029800a004c00e808b0cde017c65d81d701bd00960028013004a31342b1800716d229bc08f86c501162cdc602802901b232ec4458db88053017482581030265008e009800716d2008c0454027800a004c0038b6914de009404581cf011a0074011ccd5056205f45d4401f8c0e00260098005001e00340038b6d14e600b46658085003e002466f80f3002203bc64e8c530c561f843cc88151759007e0098005005a1b140428ccb14e6001c5b68adb0aca073c0468c9d01e6337c32082511759003e007801189f2004200ac129174a0b3419282f4801f0014009800f0022000406c80150116007465d8007002f2da40738ba8802b004c002800f0022000406c80d7002a00f405e8081000e024400b81cb0216017c2bc81530ae6181c027801f0109005e0038091023e053c3b287ed006d005600a8007000a003c008802701ae010a00ac0050d86003c00880d90096035c00b8c9703ae001c5ae8015186e191c00cc2d3172d00560028011000203a4154864f001e036406b8c9703ae1b0c0258607193a0054681823f193e011431d82c9158d005e002801101b2003c0038017003218ac3f087eb0fc61e64235880700462d8c0eb87f100bd008e002800f0022036408f88150052) (q (ReplayFast.packedGroup 3 0x44060864f008a042c04680be8013001400380090d86000c02080f50026002c5338b63192e32fc77f84990dee170400a400b800a004c001800700121b0c000801b09f20104007800d00162dc45ae863b00222d54077805f070a2a1a008c009002e003a005c0050026000c004800101ea012c020800f0022296453b863b0016290400bc23900c50046002800300121b0c07a804b0082075c0088c9f0c760062008c1d70006006c27c801080270014001800701ea006c27c8041006a0084015804d03ae004606f805e8013000c0038005002603d40008cbb011629bc00b801c80070014009800f001a0024003801f16d2) (ReplayFast.packedGroup 0 0x280030002010407a800f001a001c004803d0136024405e80870102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35965 : (runProg 6 (evenMask 217) (s35965,get4 s35965 0) p35965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35965 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R (R Z7090 u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4781 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1834 52),Z5670,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2667 52),Z6497,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z270,(R (R (R Z4048 u63 63) u76 76) u127 127),Z7298,Z270⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,Z5780,Z2032,Z2032⟩,⟨Z2888,(R Z6744 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R Z461 u26 26),(R Z4402 u93 93),(R Z7500 u82 82),(R Z461 u26 26)⟩,⟨Z1373,Z5245,Z1373,Z1373⟩,⟨Z2246,(R Z5968 u68 68),Z2246,Z2246⟩,⟨(R u62 Z3193 62),(R (R Z6834 u68 68) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,Z4604,Z7654,Z676⟩,⟨Z1651,(R Z5519 u93 93),Z1651,Z1651⟩,⟨(R Z2425 u63 63),Z6232,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3472,(R Z6941 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7163 u104 104),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z4835 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨(R u52 Z2683 52),(R Z6560 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4112,(R Z7333 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),Z4989,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z5814,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),(R Z6767 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,Z4464,(R Z7531 u82 82),Z514⟩,⟨Z1449,Z5274,Z1449,Z1449⟩,⟨Z2262,Z6032,Z2262,Z2262⟩,⟨Z3317,(R (R Z6856 u68 68) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7737 u28 28),(R u7 Z707 7)⟩,⟨(R Z1706 u99 99),(R (R Z5563 u93 93) u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2477 u64 64),Z6300,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,(R Z6975 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7204 u82 82),(R u1 Z45 1)⟩,⟨Z1032,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1032,Z1032⟩,⟨Z1937,Z5735,Z1937,Z1937⟩,⟨(R u62 Z2783 62),(R Z6652 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R Z7398 u82 82),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,Z5850,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6790 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z555,(R (R Z4510 u63 63) u127 127),Z7575,Z555⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨(R Z2294 u76 76),Z6100,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3373,(R Z6887 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z4700,(R (R Z7798 u99 99) u104 104),(R u71 Z746 71)⟩,⟨Z1754,(R Z5594 u117 117),Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z6356 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7026,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4003 u76 76),(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z4885 u76 76) u117 117),Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z5754,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2837,(R Z6723 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4350,Z7457,(R (R Z386 u68 68) u104 104)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5054,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2212,(R (R Z5868 u63 63) u127 127),Z2212,Z2212⟩,⟨Z3071,(R (R Z6811 u68 68) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z620,Z4568,(R Z7612 u99 99),Z620⟩,⟨(R (R Z1603 u93 93) u127 127),Z5492,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),Z6168,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z6918 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z787,(R (R Z4731 u63 63) u127 127),Z787,Z787⟩,⟨Z1791,(R Z5643 u117 117),Z1791,Z1791⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z6428,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,⟨Z3707,Z7059,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,Z7112,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z4815 u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1838 52),(R (R Z5679 u63 63) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2671 52),(R Z6508 u99 99),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z288,(R Z4068 u93 93),(R Z7302 u104 104),Z288⟩,⟨(R u7 Z1141 7),(R Z4966 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R (R Z5787 u63 63) u127 127),Z2042,Z2042⟩,⟨(R Z2902 u64 64),(R Z6751 u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z473,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7508 u82 82),Z473⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨Z2250,(R Z5980 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3198 126),(R (R Z6840 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z680,(R (R Z4618 u63 63) u127 127),Z7674,Z680⟩,⟨(R Z1656 u94 94),(R Z5527 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6245,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3517,(R Z6950 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,Z7176,(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z4839 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1898,(R Z5709 u109 109),Z1898,Z1898⟩,⟨Z2723,Z6580,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4119 u63 63) u127 127),Z7337,(R u71 Z319 71)⟩,⟨Z1182,Z4993,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),(R (R Z6774 u68 68) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z519,Z4472,(R (R Z7539 u82 82) u99 99),Z519⟩,⟨Z1459,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1459,Z1459⟩,⟨Z2271,(R Z6048 u82 82),Z2271,Z2271⟩,⟨Z3322,(R (R Z6863 u68 68) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),(R Z4660 u117 117),(R (R Z7750 u28 28) u99 99),(R u7 Z716 7)⟩,⟨Z1726,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1726,Z1726⟩,⟨Z2481,Z6308,Z2481,Z2481⟩,⟨Z3596,Z6979,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7218,Z88⟩,⟨Z1046,(R Z4863 u76 76),Z1046,Z1046⟩,⟨Z1950,Z5740,Z1950,Z1950⟩,⟨(R u62 Z2790 62),(R Z6680 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4316 u93 93),(R Z7408 u82 82),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2183 u122 122),Z5855,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3020 57),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,Z4532,(R Z7581 u99 99),Z564⟩,⟨Z1558,(R Z5428 u93 93),Z1558,Z1558⟩,⟨Z2310,(R Z6116 u82 82),Z2310,Z2310⟩,⟨Z3382,(R Z6894 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z754,(R (R Z4707 u63 63) u127 127),(R Z7822 u99 99),Z754⟩,⟨Z1758,Z5603,Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z6372 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7038,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4012 u76 76),Z7266,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,(R Z4889 u76 76),Z1100,Z1100⟩,⟨(R u7 Z1986 7),(R Z5761 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2857,(R Z6728 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R Z7474 u104 104),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5221 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2221,Z5886,Z2221,Z2221⟩,⟨Z3116,(R Z6817 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R Z646 u93 93),Z4580,(R Z7617 u99 99),(R Z646 u93 93)⟩,⟨Z1608,(R (R Z5498 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u126 Z2386 126),Z6184,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3439,(R Z6922 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z799,(R Z4738 u76 76),Z799,Z799⟩,⟨(R u52 Z1821 52),(R (R Z5651 u63 63) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2623 52),Z6452,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3713,Z7064,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,Z7141,(R u1 Z17 1)⟩,⟨Z917,(R (R Z4824 u76 76) u93 93),Z917,Z917⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),Z5693,(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6519,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z295,Z4086,(R (R Z7310 u28 28) u82 82),Z295⟩,⟨(R u7 Z1148 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2052,Z2052⟩,⟨(R Z2926 u116 116),(R Z6755 u68 68),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u90 Z485 90),Z4423,(R Z7516 u82 82),(R u90 Z485 90)⟩,⟨Z1391,Z5262,Z1391,Z1391⟩,⟨Z2254,(R Z5996 u68 68),Z2254,Z2254⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6845 u28 28) u68 68),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z691,(R Z4628 u109 109),Z7701,Z691⟩,⟨(R u1 Z1672 1),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u127 127),Z6260,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3528,Z6963,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7191,(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4844 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5715,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2740,(R Z6604 u99 99),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R Z7356 u28 28),(R u71 Z324 71)⟩,⟨(R u20 Z1200 20),(R Z5004 u109 109),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2159,(R (R Z5832 u109 109) u117 117),Z2159,Z2159⟩,⟨(R u121 Z2957 121),(R Z6781 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4484 u109 109),(R (R Z7557 u82 82) u104 104),(R Z543 u76 76)⟩,⟨Z1470,(R Z5299 u117 117),Z1470,Z1470⟩,⟨Z2279,Z6060,Z2279,Z2279⟩,⟨Z3337,(R (R Z6868 u68 68) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4672 u63 63) u127 127),(R Z7763 u28 28),(R u7 Z723 7)⟩,⟨Z1741,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1741,Z1741⟩,⟨Z2499,(R Z6324 u99 99),Z2499,Z2499⟩,⟨Z3615,(R Z6995 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3976 u76 76),Z7232,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,Z5744,Z1960,Z1960⟩,⟨(R u126 Z2813 126),(R Z6714 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,Z7428,(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5039,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2188 u122 122),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3033 57),(R (R (R Z6801 u68 68) u82 82) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4548,(R Z7591 u28 28),(R Z572 u28 28)⟩,⟨(R Z1577 u63 63),Z5452,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2320,Z6128,Z2320,Z2320⟩,⟨Z3388,Z6901,Z3388,Z3388⟩⟩,⟨⟨Z771,(R (R (R Z4718 u63 63) u117 117) u127 127),Z771,Z771⟩,⟨Z1762,(R (R Z5616 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2560,(R Z6392 u82 82),Z2560,Z2560⟩,⟨Z3670,(R Z7043 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z261,(R Z4024 u76 76),(R Z7278 u104 104),Z261⟩,⟨Z1112,(R Z4895 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1993 7),Z5771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u117 117),(R Z6733 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4368 u63 63) u127 127),(R Z7489 u82 82),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R (R Z5227 u93 93) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2238,Z5906,Z2238,Z2238⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6822 u68 68) u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z652,(R (R Z4588 u63 63) u127 127),Z7627,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z6196 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z6926,Z3446,Z3446⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4747 u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨Z2652,(R Z6468 u99 99),Z2652,Z2652⟩,⟨Z3719,Z7073,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7154 u99 99),(R u65 Z21 65)⟩,⟨Z943,(R Z4829 u76 76),Z943,Z943⟩,⟨Z1876,(R (R Z5697 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6536 u28 28),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4100,(R Z7325 u99 99),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5804,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6760 u68 68),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z496,Z4434,(R Z7521 u82 82),Z496⟩,⟨(R u90 Z1424 90),(R (R Z5267 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2258,(R (R Z6012 u68 68) u104 104),Z2258,Z2258⟩,⟨(R u126 Z3304 126),(R (R Z6851 u68 68) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4642 u109 109),(R Z7723 u104 104),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5559 u93 93) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z6276 u104 104),Z2461,Z2461⟩,⟨Z3572,Z6971,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7197 u104 104),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1928,(R Z5725 u109 109),Z1928,Z1928⟩,⟨(R u62 Z2774 62),Z6628,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4228,(R (R Z7378 u99 99) u104 104),(R u71 Z328 71)⟩,⟨Z1217,Z5012,Z1217,Z1217⟩,⟨Z2163,Z5840,Z2163,Z2163⟩,⟨(R u121 Z2961 121),(R Z6785 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,Z4494,(R Z7568 u28 28),Z548⟩,⟨(R u62 Z1510 62),Z5305,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2290 u76 76),(R Z6076 u99 99),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3352,(R (R Z6875 u68 68) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4688,(R Z7778 u99 99),(R u71 Z739 71)⟩,⟨Z1749,Z5588,Z1749,Z1749⟩,⟨(R Z2504 u104 104),Z6336,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3619,(R Z7018 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3992 u76 76),Z7244,(R u20 Z161 20)⟩,⟨Z1076,(R (R (R Z4875 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨(R Z1972 u104 104),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2821 u117 117),(R Z6718 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4340 u109 109),(R Z7439 u104 104),(R u7 Z344 7)⟩,⟨(R u90 Z1317 90),Z5048,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2204,(R Z5863 u117 117),Z2204,Z2204⟩,⟨(R u121 Z3048 121),(R Z6806 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z606,Z4554,Z7599,Z606⟩,⟨Z1585,(R (R Z5472 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u62 Z2356 62),(R Z6144 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3420,Z6909,Z3420,Z3420⟩⟩,⟨⟨Z779,(R (R Z4726 u63 63) u127 127),Z779,Z779⟩,⟨Z1779,(R Z5634 u117 117),Z1779,Z1779⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6412 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3689,Z7049,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z266,(R (R Z4036 u76 76) u117 117),Z7291,Z266⟩,⟨(R Z1126 u94 94),(R Z4901 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5775 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,(R (R Z6738 u28 28) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4390 u93 93) u109 109),(R (R Z7494 u82 82) u99 99),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),Z5235,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,(R Z5934 u104 104),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6828 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z657,Z4595,Z7639,Z657⟩,⟨Z1639,(R Z5509 u93 93),Z1639,Z1639⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3458,Z6937,Z3458,Z3458⟩⟩,⟨⟨Z811,(R Z4772 u76 76),Z811,Z811⟩,⟨Z1829,(R (R Z5662 u63 63) u127 127),Z1829,Z1829⟩,⟨(R (R Z2662 u99 99) u116 116),Z6492,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3733,Z7078,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7100 u99 99),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u52 Z1835 52),(R (R Z5671 u63 63) u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2668 52),Z6499,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z271,Z4056,Z7299,Z271⟩,⟨(R u7 Z1135 7),(R Z4929 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,(R (R Z5782 u63 63) u127 127),Z2035,Z2035⟩,⟨(R u52 Z2890 52),(R Z6745 u68 68),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z462,(R (R Z4408 u93 93) u117 117),(R Z7501 u82 82),Z462⟩,⟨Z1375,(R (R Z5246 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2247,(R Z5971 u68 68),Z2247,Z2247⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6835 u68 68),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z677,(R Z4608 u117 117),Z7659,Z677⟩,⟨Z1652,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1652,Z1652⟩,⟨(R Z2427 u63 63),Z6236,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3501,Z6942,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R Z7164 u104 104),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4836 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5705,Z1894,Z1894⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6568 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4114,Z7334,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z4990 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),(R Z6770 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z515,(R (R Z4466 u63 63) u127 127),(R Z7535 u82 82),Z515⟩,⟨Z1450,(R (R Z5276 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2268,Z6036,Z2268,Z2268⟩,⟨Z3318,(R Z6857 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),Z4652,(R Z7738 u28 28),(R u7 Z710 7)⟩,⟨Z1712,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1712,Z1712⟩,⟨(R Z2478 u64 64),Z6304,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7211 u82 82),(R u65 Z66 65)⟩,⟨Z1038,(R Z4859 u76 76),Z1038,Z1038⟩,⟨Z1945,(R (R Z5737 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u62 Z2786 62),(R Z6656 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4250 u63 63) u127 127),(R Z7399 u82 82),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R (R Z5020 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2175,(R (R Z5851 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6793 u68 68) u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z557,Z4516,Z7577,Z557⟩,⟨Z1554,(R (R Z5311 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2299,Z6104,Z2299,Z2299⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4702,(R Z7799 u99 99),(R u71 Z748 71)⟩,⟨Z1755,(R (R Z5597 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2518 57),(R Z6360 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7031,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4004 u76 76),(R Z7254 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R Z4886 u76 76),Z1086,Z1086⟩,⟨Z1977,Z5758,Z1977,Z1977⟩,⟨(R Z2849 u63 63),(R (R Z6724 u68 68) u99 99),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z387,Z4352,(R Z7463 u104 104),Z387⟩,⟨Z1341,(R (R Z5055 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2213,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2213,Z2213⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6813 u68 68) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4570,(R (R Z7613 u99 99) u104 104),Z621⟩,⟨(R Z1604 u127 127),(R (R Z5493 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2365 62),Z6172,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,Z6919,Z3430,Z3430⟩⟩,⟨⟨Z788,(R (R Z4732 u63 63) u127 127),Z788,Z788⟩,⟨Z1818,(R (R Z5646 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2613,(R Z6432 u104 104),Z2613,Z2613⟩,⟨Z3708,(R Z7061 u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7119,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2672 52),Z6512,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z290,Z4074,Z7303,Z290⟩,⟨(R u7 Z1143 7),(R Z4967 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R (R Z5788 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2908,(R Z6752 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7512 u28 28) u82 82),(R u90 Z476 90)⟩,⟨Z1388,(R Z5254 u117 117),Z1388,Z1388⟩,⟨Z2251,(R Z5984 u68 68),Z2251,Z2251⟩,⟨(R u126 Z3201 126),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,(R (R Z4619 u63 63) u127 127),(R Z7688 u28 28),Z683⟩,⟨(R Z1658 u94 94),(R (R Z5528 u93 93) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2449 u109 109),Z6248,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3519,(R Z6953 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7178 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),(R Z4840 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5710,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2729,(R Z6584 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4120 u63 63) u127 127),(R Z7338 u104 104),(R u71 Z320 71)⟩,⟨(R u20 Z1193 20),Z4995,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2131 u109 109),(R Z5825 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2954 121),(R Z6776 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z535,Z4474,(R (R Z7541 u82 82) u104 104),Z535⟩,⟨Z1461,Z5295,Z1461,Z1461⟩,⟨Z2273,Z6052,Z2273,Z2273⟩,⟨Z3324,(R (R (R Z6864 u68 68) u99 99) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),Z4664,(R (R Z7751 u28 28) u99 99),(R u7 Z719 7)⟩,⟨Z1729,(R (R Z5577 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2486,(R Z6312 u28 28),Z2486,Z2486⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,Z7223,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z4864 u76 76) u117 117),Z1047,Z1047⟩,⟨Z1955,Z5741,Z1955,Z1955⟩,⟨(R u62 Z2792 62),(R Z6688 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4318,Z7412,(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),Z5036,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z5856 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3021 57),(R (R Z6797 u68 68) u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4536,Z7584,(R Z569 u28 28)⟩,⟨Z1564,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1564,Z1564⟩,⟨Z2313,Z6120,Z2313,Z2313⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R Z4708 u63 63) u127 127),(R (R Z7823 u99 99) u104 104),Z758⟩,⟨Z1759,(R (R Z5607 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u121 Z2547 121),(R (R Z6376 u82 82) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7039 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4014 u76 76),(R Z7267 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,(R Z4891 u76 76),Z1101,Z1101⟩,⟨(R u7 Z1987 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R Z6730 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R Z7479 u104 104),(R u65 Z415 65)⟩,⟨Z1359,(R Z5222 u93 93),Z1359,Z1359⟩,⟨Z2222,Z5890,Z2222,Z2222⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6818 u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4582,Z7622,(R (R Z649 u93 93) u109 109)⟩,⟨Z1614,Z5500,Z1614,Z1614⟩,⟨(R u126 Z2388 126),Z6188,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩,⟨⟨Z800,(R Z4739 u76 76),Z800,Z800⟩,⟨Z1822,(R (R Z5652 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2625,(R Z6456 u28 28),Z2625,Z2625⟩,⟨Z3715,Z7070,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7146,(R u1 Z18 1)⟩,⟨(R u20 Z919 20),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5694 u117 117),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6524,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z296,(R Z4090 u109 109),Z7320,Z296⟩,⟨(R u7 Z1149 7),Z4979,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z5799,Z2053,Z2053⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z6757 u68 68) u99 99),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u90 Z486 90),Z4428,(R (R Z7517 u82 82) u104 104),(R u90 Z486 90)⟩,⟨Z1392,(R Z5264 u117 117),Z1392,Z1392⟩,⟨Z2255,(R Z6000 u68 68),Z2255,Z2255⟩,⟨(R u126 Z3301 126),(R Z6848 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z696,(R Z4632 u109 109),Z7704,Z696⟩,⟨(R u1 Z1674 1),(R (R Z5551 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6264,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3531,(R Z6964 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7192 u28 28),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z4845 u76 76) u117 117),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5716 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2741,(R Z6612 u104 104),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z325 71),Z4207,(R Z7359 u28 28),(R u71 Z325 71)⟩,⟨Z1206,Z5006,Z1206,Z1206⟩,⟨Z2160,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2958 121),(R Z6782 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4486,(R (R Z7558 u82 82) u104 104),(R Z544 u76 76)⟩,⟨Z1472,Z5300,Z1472,Z1472⟩,⟨Z2280,(R Z6064 u28 28),Z2280,Z2280⟩,⟨Z3339,(R (R Z6869 u68 68) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4676,(R Z7771 u104 104),(R u7 Z725 7)⟩,⟨Z1743,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1743,Z1743⟩,⟨(R Z2501 u104 104),Z6328,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3616,Z7001,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3984 u76 76),Z7235,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4869 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,(R (R Z5746 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u126 Z2815 126),(R Z6715 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4332,Z7433,(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5040,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R (R Z6802 u68 68) u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R (R Z4550 u63 63) u127 127),(R (R Z7592 u28 28) u104 104),Z599⟩,⟨(R Z1578 u63 63),(R (R Z5453 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2348,(R Z6132 u28 28),Z2348,Z2348⟩,⟨Z3390,Z6902,Z3390,Z3390⟩⟩,⟨⟨Z774,(R (R (R Z4719 u63 63) u117 117) u127 127),Z774,Z774⟩,⟨Z1763,(R (R Z5624 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u52 Z2563 52),(R Z6400 u82 82),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3671,Z7044,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z262,(R Z4028 u76 76),(R Z7283 u104 104),Z262⟩,⟨Z1118,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6734 u68 68) u82 82),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4372 u93 93),(R Z7490 u82 82),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5231 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2239 u99 99),Z5910,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6823 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z653,(R Z4590 u109 109),Z7634,Z653⟩,⟨(R (R Z1632 u28 28) u64 64),Z5506,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6200,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,(R Z6927 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z807 u76 76),(R Z4748 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u52 Z1826 52),Z5658,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2657,Z6472,Z2657,Z2657⟩,⟨Z3722,(R Z7075 u99 99),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7155 u99 99),(R u65 Z22 65)⟩,⟨Z958,(R Z4832 u76 76),Z958,Z958⟩,⟨Z1877,Z5699,Z1877,Z1877⟩,⟨(R u52 Z2680 52),(R (R Z6544 u28 28) u99 99),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4102,Z7326,(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2938 57),(R Z6761 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z499,(R Z4440 u109 109),(R (R Z7522 u28 28) u82 82),Z499⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨Z2259,(R Z6016 u68 68),Z2259,Z2259⟩,⟨(R u126 Z3305 126),(R Z6852 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4644 u109 109),Z7727,(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5560 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6284,Z2463,Z2463⟩,⟨Z3574,(R Z6972 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7198,(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4852 u76 76),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1931,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R Z6632 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R Z7383 u104 104),(R u71 Z329 71)⟩,⟨Z1223,Z5015,Z1223,Z1223⟩,⟨Z2164,(R (R Z5842 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u121 Z2962 121),(R (R Z6786 u68 68) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z550,Z4496,Z7569,Z550⟩,⟨(R u62 Z1515 62),(R (R Z5306 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2291 u76 76),Z6080,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3353,(R Z6878 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4691 u63 63) u127 127),(R Z7779 u99 99),(R u71 Z740 71)⟩,⟨Z1750,Z5589,Z1750,Z1750⟩,⟨(R Z2505 u104 104),Z6340,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3620,(R Z7022 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3996 u76 76) u93 93),Z7245,Z163⟩,⟨Z1077,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z1077,Z1077⟩,⟨(R Z1973 u104 104),Z5750,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2825,(R Z6719 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4342,Z7443,(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5050 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2206,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2206,Z2206⟩,⟨(R u121 Z3058 121),(R Z6807 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R Z4560 u109 109),Z7602,Z609⟩,⟨(R Z1600 u93 93),Z5478,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2358 62),Z6148,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z6911,Z3422,Z3422⟩⟩,⟨⟨Z780,(R (R Z4727 u63 63) u127 127),Z780,Z780⟩,⟨Z1787,Z5635,Z1787,Z1787⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z6416,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,⟨Z3690,Z7050,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z267,(R Z4042 u76 76),Z7294,Z267⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2019 71),Z5776,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2881,(R Z6739 u68 68),Z2881,Z2881⟩⟩,⟨⟨Z436,(R (R Z4392 u93 93) u109 109),(R (R Z7496 u82 82) u104 104),Z436⟩,⟨Z1369,Z5241,Z1369,Z1369⟩,⟨Z2243,(R Z5956 u68 68),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6829 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z663,Z4598,(R Z7646 u28 28),Z663⟩,⟨Z1640,(R (R Z5513 u93 93) u109 109),Z1640,Z1640⟩,⟨Z2405,(R Z6216 u104 104),Z2405,Z2405⟩,⟨Z3469,Z6938,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R Z4774 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1830 52),Z5663,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6493 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3735,Z7079,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R Z7102 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z5673,Z1836,Z1836⟩,⟨(R u52 Z2669 52),Z6500,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z284,Z4062,(R Z7300 u99 99),Z284⟩,⟨(R u7 Z1137 7),Z4935,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2038,Z2038⟩,⟨(R u52 Z2891 52),(R Z6749 u68 68),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4412 u93 93),(R Z7503 u82 82),(R Z466 u26 26)⟩,⟨Z1376,Z5247,Z1376,Z1376⟩,⟨Z2248,(R Z5972 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3195 126),(R Z6838 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z678,Z4610,Z7661,Z678⟩,⟨(R Z1654 u94 94),(R (R Z5524 u93 93) u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2432,(R Z6240 u82 82),Z2432,Z2432⟩,⟨Z3503,(R Z6947 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7173,(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,(R (R Z5706 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6572,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4116,Z7335,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z4991,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R (R Z6772 u68 68) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z517,(R (R Z4467 u63 63) u127 127),(R Z7536 u82 82),Z517⟩,⟨Z1455,(R (R Z5284 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2269,Z6040,Z2269,Z2269⟩,⟨Z3319,(R (R Z6858 u68 68) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),Z4654,(R (R Z7743 u28 28) u104 104),(R u7 Z713 7)⟩,⟨Z1723,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1723,Z1723⟩,⟨(R Z2479 u64 64),Z6305,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3593,(R Z6977 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7216,(R u65 Z68 65)⟩,⟨Z1041,(R Z4861 u76 76),Z1041,Z1041⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨(R u62 Z2787 62),Z6664,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z334,(R (R Z4251 u63 63) u127 127),(R Z7402 u82 82),Z334⟩,⟨(R Z1231 u84 84),Z5027,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2177,(R (R Z5852 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6794 u68 68) u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z559,(R Z4524 u109 109),(R Z7578 u28 28),Z559⟩,⟨Z1555,(R (R Z5312 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2304,Z6108,Z2304,Z2304⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z4704,(R Z7803 u104 104),(R u71 Z749 71)⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R (R Z6364 u28 28) u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7033,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4008 u76 76),Z7261,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4887 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u63 63),(R Z6725 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4356 u117 117),(R (R Z7469 u99 99) u104 104),(R u1 Z389 1)⟩,⟨Z1352,(R (R Z5056 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2216,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2216,Z2216⟩,⟨Z3104,(R Z6814 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z625,(R Z4576 u117 117),(R Z7614 u99 99),Z625⟩,⟨(R (R Z1605 u93 93) u127 127),Z5494,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z6176,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3432,Z6920,Z3432,Z3432⟩⟩,⟨⟨Z794,(R Z4736 u76 76),Z794,Z794⟩,⟨Z1819,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1819,Z1819⟩,⟨(R u52 Z2619 52),Z6440,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3710,Z7062,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7124,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4819 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z5691,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6516 u104 104),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z293,Z4080,(R Z7308 u82 82),Z293⟩,⟨(R u7 Z1145 7),(R (R Z4971 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R Z5789 u109 109),Z2047,Z2047⟩,⟨Z2913,(R Z6753 u68 68),Z2913,Z2913⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7513 u82 82),(R u90 Z483 90)⟩,⟨Z1389,(R (R Z5257 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2252,(R Z5988 u68 68),Z2252,Z2252⟩,⟨(R u126 Z3202 126),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z687,(R (R Z4620 u63 63) u127 127),(R Z7698 u99 99),Z687⟩,⟨Z1659,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨(R (R Z2450 u109 109) u127 127),Z6252,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3521,(R Z6955 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7179,(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z4841 u76 76) u109 109),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1920 u117 117),Z5712,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2732,Z6592,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),(R Z4200 u93 93),Z7339,(R u71 Z321 71)⟩,⟨(R u20 Z1195 20),Z5000,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2151,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R (R Z6779 u68 68) u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4475,(R (R (R Z7547 u82 82) u99 99) u104 104),(R Z540 u76 76)⟩,⟨Z1464,Z5296,Z1464,Z1464⟩,⟨Z2274,Z6055,Z2274,Z2274⟩,⟨Z3326,(R (R Z6865 u68 68) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4670 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R u7 Z720 7)⟩,⟨Z1739,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1739,Z1739⟩,⟨Z2487,Z6316,Z2487,Z2487⟩,⟨Z3613,Z6986,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,Z7224,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z4865 u76 76),Z1049,Z1049⟩,⟨Z1956,(R (R Z5742 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u126 Z2809 126),Z6708,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,Z7419,(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),(R Z5857 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3022 57),(R (R (R Z6799 u68 68) u82 82) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4540 u117 117),(R Z7588 u28 28),(R Z570 u28 28)⟩,⟨Z1565,Z5431,Z1565,Z1565⟩,⟨Z2316,Z6124,Z2316,Z2316⟩,⟨Z3385,(R Z6896 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z765,(R Z4712 u117 117),(R (R Z7824 u99 99) u104 104),Z765⟩,⟨Z1760,Z5608,Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z6380 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z7040,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4020 u76 76) u109 109),(R (R Z7273 u99 99) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z4892 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6731 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4366 u63 63) u127 127),(R Z7482 u104 104),(R u65 Z418 65)⟩,⟨Z1360,(R Z5223 u93 93),Z1360,Z1360⟩,⟨(R Z2236 u99 99),Z5894,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6819 u28 28) u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4586 u63 63) u127 127),(R Z7623 u104 104),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5502 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6191,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z6924,Z3443,Z3443⟩⟩,⟨⟨Z804,(R Z4745 u76 76),Z804,Z804⟩,⟨Z1823,Z5653,Z1823,Z1823⟩,⟨Z2630,Z6460,Z2630,Z2630⟩,⟨Z3716,Z7071,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7147 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R Z4826 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,Z5695,Z1871,Z1871⟩,⟨(R u52 Z2677 52),Z6532,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z297,(R Z4092 u109 109),(R Z7322 u28 28),Z297⟩,⟨(R u71 Z1158 71),(R Z4983 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z5800,Z2054,Z2054⟩,⟨(R Z2928 u104 104),(R Z6758 u68 68),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z488 u76 76),Z4430,(R Z7518 u82 82),(R Z488 u76 76)⟩,⟨Z1393,Z5265,Z1393,Z1393⟩,⟨Z2256,(R (R Z6004 u68 68) u99 99),Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R (R Z6849 u68 68) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4636 u109 109) u117 117),(R (R Z7713 u99 99) u104 104),(R Z699 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5552 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,(R Z6268 u99 99),Z2454,Z2454⟩,⟨Z3534,Z6965,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7193,(R u1 Z36 1)⟩,⟨(R u20 Z982 20),(R Z4846 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,Z5722,Z1924,Z1924⟩,⟨Z2744,Z6616,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z326 71),Z4216,Z7367,(R u71 Z326 71)⟩,⟨Z1210,Z5009,Z1210,Z1210⟩,⟨Z2161,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2161,Z2161⟩,⟨(R u121 Z2959 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z545,Z4488,(R Z7561 u82 82),Z545⟩,⟨(R u62 Z1504 62),Z5301,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2282,Z6068,Z2282,Z2282⟩,⟨Z3341,(R Z6871 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R Z4680 u117 117),Z7772,(R u71 Z733 71)⟩,⟨Z1744,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1744,Z1744⟩,⟨(R Z2502 u104 104),(R Z6329 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3617,Z7010,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3990 u76 76),Z7237,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4873 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1969,(R Z5747 u117 117),Z1969,Z1969⟩,⟨(R u126 Z2816 126),(R Z6716 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4334,(R Z7434 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5041 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R Z5861 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R (R Z6803 u68 68) u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,(R (R Z4551 u63 63) u127 127),(R Z7594 u28 28),Z602⟩,⟨(R Z1579 u63 63),(R (R Z5463 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2351 62),Z6136,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z6903 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z776,(R (R (R Z4720 u63 63) u117 117) u127 127),Z776,Z776⟩,⟨Z1764,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1764,Z1764⟩,⟨(R u52 Z2576 52),Z6404,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3675,(R Z7046 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z263,(R Z4030 u76 76),(R Z7284 u104 104),Z263⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4898 u76 76) u117 117),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),(R Z6735 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4380 u93 93),(R (R Z7491 u28 28) u82 82),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5233 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2240 u99 99),Z5918,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3124,(R Z6825 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z654,(R Z4592 u109 109),(R Z7636 u99 99),Z654⟩,⟨Z1637,(R (R Z5507 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2396 u109 109),Z6204,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3454,Z6928,Z3454,Z3454⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1827,(R Z5659 u117 117),Z1827,Z1827⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6476 u104 104),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3724,Z7076,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R Z7158 u104 104),(R u65 Z23 65)⟩,⟨Z961,(R Z4833 u76 76),Z961,Z961⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6548 u28 28),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4108 u117 117),Z7329,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z4987 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),(R Z6764 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z500,Z4448,(R (R (R Z7524 u28 28) u82 82) u99 99),Z500⟩,⟨(R u90 Z1433 90),Z5271,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2260,(R Z6020 u68 68),Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R Z6853 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z7734 u28 28) u99 99),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5561 u93 93) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6292,Z2472,Z2472⟩,⟨Z3575,Z6973,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7199,(R u1 Z41 1)⟩,⟨Z1023,(R Z4856 u76 76),Z1023,Z1023⟩,⟨Z1933,Z5732,Z1933,Z1933⟩,⟨(R u62 Z2780 62),(R (R Z6636 u99 99) u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4240 u117 117),Z7384,(R u71 Z330 71)⟩,⟨Z1224,Z5016,Z1224,Z1224⟩,⟨Z2166,(R (R Z5846 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u121 Z2963 121),(R (R Z6788 u68 68) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,(R Z4500 u117 117),(R Z7571 u99 99),Z551⟩,⟨(R u62 Z1516 62),(R Z5307 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2292 u76 76),(R Z6084 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4692 u63 63) u127 127),(R Z7787 u104 104),(R u71 Z742 71)⟩,⟨Z1752,(R Z5590 u109 109),Z1752,Z1752⟩,⟨(R Z2506 u104 104),Z6348,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3642,Z7023,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,(R Z4000 u76 76),(R Z7248 u28 28),Z194⟩,⟨Z1079,(R Z4883 u76 76),Z1079,Z1079⟩,⟨(R Z1974 u104 104),(R (R Z5751 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2826,(R Z6720 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R Z7444 u28 28),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5051 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2207,Z5866,Z2207,Z2207⟩,⟨(R u121 Z3059 121),(R (R Z6808 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4562,(R Z7605 u99 99),Z615⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5480 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2360 62),(R Z6152 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R Z6912 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z782,(R (R Z4728 u63 63) u127 127),Z782,Z782⟩,⟨Z1788,(R (R Z5637 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z6420,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3691,Z7055,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4046 u63 63) u76 76) u127 127),Z7295,Z268⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2884 52),(R (R Z6741 u68 68) u99 99),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z440,(R Z4396 u93 93),(R Z7497 u82 82),Z440⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨Z2244,(R Z5960 u68 68),Z2244,Z2244⟩,⟨(R u62 Z3191 62),(R Z6830 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z664,Z4602,Z7652,Z664⟩,⟨Z1649,(R Z5516 u93 93),Z1649,Z1649⟩,⟨Z2408,Z6220,Z2408,Z2408⟩,⟨Z3470,(R Z6939 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R Z4777 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6495 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3737,(R Z7084 u82 82),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R Z7108 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4813 u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1837 52),Z5678,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6504,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z287,Z4064,Z7301,Z287⟩,⟨(R u7 Z1139 7),(R (R Z4965 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z5786,Z2041,Z2041⟩,⟨(R u52 Z2897 52),(R (R Z6750 u68 68) u82 82),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4416 u93 93),(R Z7506 u82 82),(R u90 Z472 90)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨Z2249,(R (R Z5976 u68 68) u82 82),Z2249,Z2249⟩,⟨(R u126 Z3197 126),(R (R Z6839 u28 28) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z679,Z4614,(R Z7672 u99 99),Z679⟩,⟨(R Z1655 u94 94),(R Z5526 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2434,Z6244,Z2434,Z2434⟩,⟨Z3505,(R Z6948 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,Z7175,(R u65 Z28 65)⟩,⟨Z969,(R Z4838 u76 76),Z969,Z969⟩,⟨Z1897,(R (R Z5707 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6576 u99 99),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4118 u63 63) u127 127),(R Z7336 u99 99),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z4992,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5818 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R Z6773 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,Z4471,(R Z7538 u82 82),Z518⟩,⟨Z1458,(R (R Z5288 u109 109) u117 117),Z1458,Z1458⟩,⟨Z2270,Z6044,Z2270,Z2270⟩,⟨Z3320,(R Z6859 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z714 7),Z4656,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 Z714 7)⟩,⟨Z1724,(R Z5575 u93 93),Z1724,Z1724⟩,⟨(R Z2480 u64 64),Z6307,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3595,Z6978,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R Z7217 u28 28),(R u65 Z70 65)⟩,⟨Z1044,(R Z4862 u76 76),Z1044,Z1044⟩,⟨Z1949,(R Z5739 u117 117),Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z6672,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4252 u63 63) u127 127),(R Z7407 u82 82),(R u7 Z335 7)⟩,⟨Z1232,(R (R Z5028 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2180,Z5854,Z2180,Z2180⟩,⟨Z3018,(R (R Z6795 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z561,Z4528,Z7579,Z561⟩,⟨Z1556,(R Z5419 u93 93),Z1556,Z1556⟩,⟨Z2308,Z6112,Z2308,Z2308⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4706 u63 63) u127 127),(R Z7808 u104 104),(R u71 Z751 71)⟩,⟨Z1757,Z5602,Z1757,Z1757⟩,⟨(R u121 Z2541 121),(R Z6368 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z7037,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u76 76),Z7262,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),(R (R Z6726 u68 68) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4360,(R Z7470 u99 99),(R u1 Z392 1)⟩,⟨Z1353,Z5219,Z1353,Z1353⟩,⟨Z2219,(R (R Z5872 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3107,(R Z6815 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z626,Z4578,(R Z7615 u99 99),Z626⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨(R u62 Z2368 62),(R Z6180 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3437,Z6921,Z3437,Z3437⟩⟩,⟨⟨Z798,(R (R Z4737 u76 76) u93 93),Z798,Z798⟩,⟨Z1820,Z5650,Z1820,Z1820⟩,⟨(R u52 Z2620 52),Z6448,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3712,(R Z7063 u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R Z7128 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R (R Z4823 u76 76) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R Z5692 u63 63) u127 127),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2674 52),Z6517,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z294,Z4084,(R Z7309 u82 82),Z294⟩,⟨(R u7 Z1146 7),(R Z4977 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2051,(R (R Z5792 u109 109) u117 117),Z2051,Z2051⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z6754 u28 28) u68 68),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z484,Z4422,(R (R Z7515 u82 82) u99 99),Z484⟩,⟨Z1390,Z5258,Z1390,Z1390⟩,⟨Z2253,(R (R Z5992 u28 28) u68 68),Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R (R Z6844 u28 28) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z689,(R Z4624 u109 109),(R Z7700 u104 104),Z689⟩,⟨(R u1 Z1663 1),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6256 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3524,(R Z6961 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7185,(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R Z4842 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5714,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2735,Z6600,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z4204,(R Z7348 u104 104),(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5001 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2157,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2157,Z2157⟩,⟨(R u121 Z2956 121),(R Z6780 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4478,(R (R Z7549 u82 82) u99 99),(R Z541 u76 76)⟩,⟨Z1469,(R (R Z5297 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2276,Z6056,Z2276,Z2276⟩,⟨Z3328,(R (R Z6866 u68 68) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4671 u63 63) u127 127),(R (R Z7760 u28 28) u104 104),(R u7 Z722 7)⟩,⟨Z1740,(R (R Z5581 u93 93) u117 117),Z1740,Z1740⟩,⟨Z2493,Z6320,Z2493,Z2493⟩,⟨Z3614,Z6988,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3971 u63 63) u127 127),(R Z7228 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,(R Z4866 u76 76),Z1050,Z1050⟩,⟨Z1957,(R Z5743 u117 117),Z1957,Z1957⟩,⟨(R u126 Z2812 126),(R Z6713 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4328,Z7420,(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5038 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2187 u122 122),(R Z5858 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),(R (R Z6800 u68 68) u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4544,(R (R Z7590 u28 28) u99 99),(R Z571 u28 28)⟩,⟨Z1574,(R (R Z5442 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2318,Z6127,Z2318,Z2318⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨Z770,(R Z4716 u117 117),(R Z7843 u104 104),Z770⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R Z2556 u117 117),(R (R Z6384 u82 82) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3668,Z7042,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z247,(R Z4022 u76 76),(R Z7275 u99 99),Z247⟩,⟨Z1106,(R (R (R Z4893 u63 63) u76 76) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z5769,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6732 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4367 u63 63) u127 127),Z7483,(R u65 Z421 65)⟩,⟨Z1361,(R Z5224 u93 93),Z1361,Z1361⟩,⟨(R Z2237 u99 99),Z5902,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3120 u122 122),(R Z6820 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4587 u63 63) u127 127),(R Z7624 u104 104),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5503 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z6192,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R Z6925 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z805 u76 76),(R Z4746 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u52 Z1824 52),Z5656,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2632,Z6464,Z2632,Z2632⟩,⟨Z3718,(R Z7072 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R (R Z7153 u99 99) u104 104),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z4828 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1874,Z5696,Z1874,Z1874⟩,⟨(R u52 Z2678 52),(R Z6533 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z298,Z4096,Z7323,Z298⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R (R Z5801 u63 63) u127 127),Z2055,Z2055⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6759 u68 68) u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z493,Z4432,(R Z7519 u82 82),Z493⟩,⟨(R u90 Z1421 90),Z5266,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2257,(R Z6008 u68 68),Z2257,Z2257⟩,⟨(R u126 Z3303 126),(R Z6850 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4640 u109 109),(R Z7714 u99 99),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2456,Z6272,Z2456,Z2456⟩,⟨Z3550,Z6967,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7196,(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4847 u76 76),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1925,(R (R Z5724 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2772,Z6620,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R Z4224 u109 109),Z7371,(R u71 Z327 71)⟩,⟨Z1212,(R (R Z5011 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2162,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2162,Z2162⟩,⟨(R u121 Z2960 121),(R Z6784 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z547,Z4491,Z7567,Z547⟩,⟨(R u62 Z1509 62),(R (R Z5302 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2285,Z6072,Z2285,Z2285⟩,⟨Z3351,(R (R Z6874 u68 68) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z4684,Z7773,(R u71 Z736 71)⟩,⟨Z1746,Z5587,Z1746,Z1746⟩,⟨Z2503,(R Z6332 u104 104),Z2503,Z2503⟩,⟨Z3618,(R Z7016 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3991 u76 76),Z7239,(R u20 Z158 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4874 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1971 u104 104),(R Z5748 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2818 126),(R (R Z6717 u68 68) u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4338 u109 109),Z7435,(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z5046 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R (R Z5862 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u121 Z3047 121),(R (R Z6805 u68 68) u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z605,(R (R Z4552 u63 63) u127 127),(R Z7598 u99 99),Z605⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨(R u62 Z2354 62),Z6140,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z6904,Z3415,Z3415⟩⟩,⟨⟨Z777,Z4724,Z777,Z777⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨Z2585,Z6408,Z2585,Z2585⟩,⟨Z3677,(R Z7048 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z265,(R Z4032 u76 76),Z7287,Z265⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6737 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4384 u93 93),(R Z7492 u82 82),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2241 u99 99),Z5930,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6826 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z655,Z4594,Z7637,Z655⟩,⟨Z1638,(R (R Z5508 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2401,(R Z6208 u99 99),Z2401,Z2401⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4770 u76 76) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u52 Z1828 52),Z5661,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2661 u116 116),Z6484,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3732,(R Z7077 u104 104),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,Z7160,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z4834 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,(R (R Z5701 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u52 (R u20 Z2682 20) 52),(R (R Z6552 u28 28) u104 104),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4110,Z7332,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z4988,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),(R Z6766 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,Z4452,(R (R (R Z7526 u28 28) u82 82) u104 104),Z503⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5273 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2261,(R Z6028 u68 68),Z2261,Z2261⟩,⟨(R Z3315 u127 127),(R Z6855 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z705,(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z7736 u28 28) u104 104),Z705⟩,⟨(R u65 Z1704 65),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),(R Z6296 u82 82),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,Z6974,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7203 u82 82),(R u1 Z44 1)⟩,⟨Z1027,(R Z4857 u76 76),Z1027,Z1027⟩,⟨Z1934,Z5733,Z1934,Z1934⟩,⟨(R u62 Z2781 62),(R Z6644 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4244,(R Z7391 u104 104),(R u71 Z331 71)⟩,⟨Z1228,Z5018,Z1228,Z1228⟩,⟨Z2171,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2171,Z2171⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6789 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z553,Z4506,Z7572,Z553⟩,⟨(R u62 Z1520 62),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2293 u76 76),Z6092,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z4698,(R Z7788 u104 104),(R u71 Z745 71)⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨Z2507,(R Z6352 u82 82),Z2507,Z2507⟩,⟨Z3644,Z7024,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4002 u76 76),(R (R Z7252 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1081,(R Z4884 u76 76),Z1081,Z1081⟩,⟨Z1975,(R (R Z5752 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2828,(R Z6722 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),Z4348,(R Z7449 u28 28),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2210,(R (R Z5867 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z3060 121),(R Z6809 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z618,Z4564,(R Z7607 u104 104),Z618⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),Z6160,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,Z6917,Z3425,Z3425⟩⟩,⟨⟨Z783,(R (R Z4730 u63 63) u127 127),Z783,Z783⟩,⟨Z1790,(R (R Z5642 u63 63) u127 127),Z1790,Z1790⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6424 u99 99),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3696,Z7056,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7297 u28 28),Z269⟩,⟨Z1129,(R Z4923 u93 93),Z1129,Z1129⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5778 u63 63) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u52 Z2885 52),(R (R Z6743 u68 68) u104 104),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z453,(R Z4400 u93 93),(R Z7498 u82 82),Z453⟩,⟨Z1372,Z5244,Z1372,Z1372⟩,⟨Z2245,(R Z5964 u68 68),Z2245,Z2245⟩,⟨(R u62 Z3192 62),(R (R Z6832 u68 68) u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z675,Z4603,(R Z7653 u99 99),Z675⟩,⟨Z1650,(R (R Z5517 u93 93) u117 117),Z1650,Z1650⟩,⟨Z2412,Z6224,Z2412,Z2412⟩,⟨Z3471,Z6940,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R Z4778 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R Z2665 u99 99),(R Z6496 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3738,(R (R Z7088 u82 82) u99 99),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35965 ok35965)
