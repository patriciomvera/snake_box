import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32697 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 15301689444) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921869) (lf 1035953266137808996) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 8560145016600784257046) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 614411) (lf 94565113888779) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 6493992579054663139336) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (node (lf 12819194011) (lf 981890279399964736) (lf 12819194011) (lf 12819194011)) (node (lf 990912328639266970) (lf 7231799293808627335180) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 8560172060188781084734) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 12214501430) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571876035) (lf 1035940071595622476) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214430625952) (lf 7453205263087864905748) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3260743))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 7896071249239915102252) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301381) (lf 5460866824533992112136) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194667) (lf 828753601236353050) (lf 7584194667) (lf 7584194667))) (node (node (lf 95118293049477) (lf 1026926274868150283) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 8043744286519220420662) (lf 16040452263) (lf 16040452263)) (node (lf 5704818709) (lf 8191147077034557440008) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 909818389160575014) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 774704904928591900) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575583) (lf 1026930672914825288) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 8781370831999322030092) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 1044949469739221062) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 12885770304) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1117012562409111636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304034852) (lf 8560145015501272629268) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 85769423388683) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 8412634126500250615852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 7584211051) (lf 8781442900588476366880) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433745) (lf 125351037141003) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 1026920778115612726) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167561) (lf 8560172030501967134728) (lf 5839167561) (lf 5839167561)) (node (lf 140754200363192) (lf 7231979457584931782704) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 188425) (lf 981870486714220572) (lf 188425) (lf 188425)) (node (lf 106115691389089) (lf 1008916275210747976) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 1044936278015803404) (lf 123710025195727) (lf 123710025195727)) (lf 3326247)) (node (node (lf 4362346513) (lf 125358016593996) (lf 4362346513) (lf 4362346513)) (node (lf 4899512329) (lf 8412697199984778100822) (lf 4899512329) (lf 4899512329)) (node (lf 61029942616135) (lf 720658408449245206) (lf 61029942616135) (lf 61029942616135)) (lf 3391845))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 8265123224305089069100) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 7453160220494521352200) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 1071944679626948640) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 1026940568519524359) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 9150503900445091135552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 6272559594774731063308) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 1044939579503476798) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 112157702914124) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 6493929535256949604372) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 1008926170815397978) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365787996326) (lf 7674638250666331865110) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3162479)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 15435956326) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1117018059967430756) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080093924) (lf 936831191234428950) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 963870384875814966) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 7896107283534492270646) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 828753600028393480) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958565) (lf 855785095410728998) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 119857237147676) (lf 1812127763) (lf 1812127763)) (node (lf 1392794) (lf 9150593972437638709312) (lf 1392794) (lf 1392794)) (node (lf 6241869909) (lf 6272586616372495335436) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 936856480001867844) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 125356540198966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571875973) (lf 1117004865827897420) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 828753600833699860) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 1597587) (lf 1105931) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 9150449846254446313516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 6272523563778688778248) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 8781415875692177211418) (lf 7584194661) (lf 7584194661))) (node (node (lf 6346382602072256233604) (lf 918844280247222283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 963870383332311094) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376054807) (lf 101164197134344) (lf 6376054807) (lf 6376054807)) (node (lf 16577781943) (lf 8560226090190170095654) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 864776895999770652) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 1117002666804412488) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 7010510422517748121612) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8781695128555888640080) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 13422461000) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 123152819290196) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681061) (lf 1071938082557181972) (lf 130307497681061) (lf 130307497681061)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 12885426183) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 981879282807242796) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (node (lf 7584210991) (lf 999900283084193824) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695883) (lf 7516880907) (lf 1695883) (lf 1695883)) (node (lf 12416491669) (lf 7896107289032050409536) (lf 12416491669) (lf 12416491669)) (node (lf 794711) (lf 999873890375745544) (lf 794711) (lf 794711)) (node (lf 761917) (lf 8560145030894435418160) (lf 761917) (lf 761917))) (node (node (lf 270345) (lf 85769423847452) (lf 270345) (lf 270345)) (node (lf 106115288670369) (lf 9150611991234194735176) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099727) (lf 7674701295563557027852) (lf 122610245099727) (lf 122610245099727)) (lf 3309867)) (node (node (lf 123705863954589) (lf 136353133035596) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874249) (lf 1008923971389489238) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798918) (lf 8560009908611962896406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 868363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 981879284283686956) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 8781325793804024987656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312604388730732592) (lf 8560226086891635212320) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288604689) (lf 1117012563415990362) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 1035933474257272896) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625000986) (lf 7231790286609372577804) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 11543412780) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8412679180088710447180) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 7453160227091591118868) (lf 123710025212113) (lf 123710025212113)) (lf 3408193)) (node (node (lf 3422871587) (lf 123159932829786) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 1026940569324912730) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500755045) (lf 855785094336987158) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 16643981424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 136347495825514) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 8560199059796312801302) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 100063074762763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8265060179407863906358) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 8781397851398063046664) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 936849888703545382) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 10469851164) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 1116998268758130752) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 7453178237092054122508) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 8560199085085080240196) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 117654858416212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 792714902975676436) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8265042159511796252716) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7453115184498247565320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 8560027928508030550048) (lf 7315693613) (lf 7315693613))) (node (node (lf 385035) (lf 109958276907019) (lf 385035) (lf 385035)) (node (lf 62126769446929) (lf 981884781841825846) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068439) (lf 1071957875511640072) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956300009) (lf 101166478835754) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 963870385950048390) (lf 9150485866255372320796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356162593) (lf 963880278534307912) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001951) (lf 7453250294686092181516) (lf 53332690001951) (lf 53332690001951)) (lf 3490077)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 125351842578516) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 6272586621870053474326) (lf 128108474179749) (lf 128108474179749)) (lf 3473755))) (node (node (node (lf 13221601413) (lf 13422911560) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 94565114216492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 8781316786604770230280) (lf 14966989007) (lf 14966989007)) (node (lf 16040902830) (lf 8191210140623480274976) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433759) (lf 1008923973335646294) (lf 1433759) (lf 1433759)) (node (lf 1343636) (lf 900825486107148352) (lf 1343636) (lf 1343636)) (node (lf 8120967253) (lf 8191291192222633558024) (lf 8120967253) (lf 8120967253)) (node (lf 1941725) (lf 8781560002974881234992) (lf 1941725) (lf 1941725))) (node (node (lf 10671595675) (lf 8486484144393913319452) (lf 10671595675) (lf 10671595675)) (node (lf 869299194036617376) (lf 109958679838792) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926708973726) (lf 1071933684510670860) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522861)) (node (node (lf 123708011454621) (lf 15301640276) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595131529) (lf 1026938370301657174) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407277777063) (lf 828753600967917590) (lf 131407277777063) (lf 131407277777063)) (lf 3309929))) (node (node (node (lf 900799099506311300) (lf 16643981323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 1008900882047959084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 828750301493461000) (lf 114912858317001) (lf 114912858317001)) (node (lf 958515) (lf 8560054952304818077732) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287310998) (lf 8043744292016778559552) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122610379350219) (lf 8191020978444014092300) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 114361557975110) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 125355869110316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 981896876067078220) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 8781325800401094754324) (lf 141302345490593) (lf 141302345490593)) (lf 3522881)) (node (node (lf 15235063971) (lf 14630649946) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 1117012562409242714) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500755017) (lf 999900282413105174) (lf 66527500755017) (lf 66527500755017)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 8264961094718503436332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 101166881873968) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535279146) (lf 828750302701420570) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112709673787525) (lf 963875879145439243) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 1026920777310175286) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 8560054936911655288840) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 7231979452087373643814) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 7895981168451274506268) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 9150503904843137646664) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 7010483400919983849484) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 8781695121958818873412) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 119859653066816) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1026940568519524436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 999900282278887444) (lf 57731139018789) (lf 57731139018789)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 981870486713761803) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 918828887621337132) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 6051198663690790535176) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 7453250305681208459296) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 1008906379203444790) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135254360342678) (lf 882780298453483528) (lf 135254360342678) (lf 135254360342678)) (node (lf 140754200477928) (lf 8781559999676346351658) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1543675913) (lf 8412634117704157593628) (lf 1543675913) (lf 1543675913)) (node (lf 11806208975238779502624) (lf 8486484168583169130568) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6376087583) (lf 7453277316283856453644) (lf 6376087583) (lf 6376087583)) (lf 3162407)) (node (node (lf 4362346527) (lf 136352864600136) (lf 4362346527) (lf 4362346527)) (node (lf 5436416069) (lf 7517061204) (lf 5436416069) (lf 5436416069)) (node (lf 1044961022799544484) (lf 6493974572352735019030) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163))) (node (node (node (lf 1105927) (lf 688139) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 8265105209906579554348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 828744803935240200) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 8560172043696106668064) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 117655261069323) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8265060184905422045248) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967241) (lf 5682263784414951669772) (lf 8120967241) (lf 8120967241)) (node (lf 210014640652382) (lf 882809992917844030) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671579283) (lf 1008892085552283676) (lf 10671579283) (lf 10671579283)) (node (lf 1153027619828400288) (lf 1008918473160163404) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843297) (lf 8781695091172493295628) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 1008911880453079196) (lf 16643981396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044949476249731208) (lf 1117010363386036310) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1108016365787996386) (lf 8560036930209727168534) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3441003))) (node (node (node (lf 1138699) (lf 963864884028997643) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1026915280557473836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724066449) (lf 7674566185375712411656) (lf 114912724066449) (lf 114912724066449)) (node (lf 811059) (lf 7674701308757696561188) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 7517061131) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 8265123235300205346880) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 6272568601973985820684) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 1044949475108126800) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714698912) (lf 7453178241490100633620) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342661)) (node (node (lf 1017906985415508131) (lf 15033253984) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 981897982089117834) (lf 123152819372128) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642313) (lf 855766397270605846) (lf 66528037642313) (lf 66528037642313)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 15301738596) (lf 11611185315) (lf 11611185315)) (node (lf 51132458688581) (lf 9150621013826612281444) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608659657) (lf 8781505945485701529622) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155211) (lf 94565516541963) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1116987273641852972) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 7010501413119470108680) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 828759099599880230) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1556650) (lf 9150566950839874437184) (lf 1556650) (lf 1556650)) (node (lf 999919527894007962) (lf 7453160222693544607756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 936853181466984510) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 117659958689846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 1035940071998275660) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 7674566191972782178324) (lf 1859683) (lf 1859683)) (lf 3293511))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 8265006130714777223212) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 5534653800828964536328) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742821) (lf 7231889373497756303386) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479093893) (lf 105560230330379) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 8265105215404137693238) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 8560081958509419560968) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 936839987327451174) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 774704905331245084) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 1035937872303784008) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 7010501415318493364236) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 1071971067906097222) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 12885819456) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 1026943867054456916) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 882786895523250196) (lf 128108474425541) (lf 128108474425541)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 918828889097732140) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7010429355525432049672) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 855785095008075808) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695889) (lf 7114227719) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1116992771199942710) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120885333) (lf 8781532959386884407304) (lf 8120885333) (lf 8120885333)) (node (lf 958525) (lf 855780690921766960) (lf 958525) (lf 958525))) (node (node (lf 2214764553) (lf 1026906483659014172) (lf 2214764553) (lf 2214764553)) (node (lf 141300197744825) (lf 9150593976835685220424) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195679) (lf 7231979437793722482700) (lf 123710025195679) (lf 123710025195679)) (lf 3162411)) (node (node (lf 6510092321) (lf 126457528238156) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 981902373625217110) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 7453205264187376533526) (lf 61029942616103) (lf 61029942616103)) (lf 3424613))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 8412697176895033917484) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 7674521149379438624776) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 8560199065293870940192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 963875879145603136) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189259) (lf 6493920523659648335884) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018049) (lf 1071961177267748926) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 1117004865827668044) (lf 6644359235) (lf 6644359235)) (node (lf 53332555735073) (lf 828744804740546580) (lf 53332555735073) (lf 53332555735073)) (lf 3309887)) (node (node (lf 2617548835) (lf 14362165334) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846502) (lf 8191147084731138834454) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 136354877866086) (lf 15369347237) (lf 15369347237)) (node (lf 59928551661581) (lf 126451354255462) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 999881586957139990) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 981884780365135883) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 900819988146356278) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 882806693175001126) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 1026926275271098432) (lf 12752076954) (lf 12752076954)) (node (lf 6241869901) (lf 828747003226963980) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 999906875724578884) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 126456051843126) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 981902372551442516) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7010510426915794632724) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 1597603) (lf 105562176487435) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 900814489111822380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 6493884492663606050824) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 828759098794573850) (lf 7584194637) (lf 7584194637))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 9150548930943806783542) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839052823) (lf 936849886690279432) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 8781587019075087368230) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 8486367050803601473564) (lf 118209782210711) (lf 118209782210711)) (node (lf 864796144030826654) (lf 8043744296414825070664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 7453232280287582666764) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 8781695136252470034526) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 1117015860944044116) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 7674755343157132083220) (lf 125909316706469) (lf 125909316706469)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 1008900880974118956) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 7674512142180183867400) (lf 7449731143) (lf 7449731143)) (node (lf 7449960551) (lf 1044936279357980704) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 136347495596039) (lf 1302663) (lf 1302663)) (node (lf 1507492) (lf 8043681241621995257920) (lf 1507492) (lf 1507492)) (node (lf 712777) (lf 1044909887320539144) (lf 712777) (lf 712777)) (node (lf 1711431637323710524) (lf 882802288686039088) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 1116978477548601372) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1035937872572366920) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245099679) (lf 8560145011103226118156) (lf 122610245099679) (lf 122610245099679)) (lf 3375405)) (node (node (lf 123708011454623) (lf 14362001492) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047028745) (lf 1008923971792142422) (lf 7047028745) (lf 7047028745)) (node (lf 108203214782563847118798886) (lf 8781370837496880168982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))) (node (node (node (lf 110510650499205) (lf 1106032) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577765) (lf 9150566939844758159404) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 6272586614173472079880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 8781587015776552484896) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 123154362876000) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 105560230494272) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955624935450) (lf 666609715362562060) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195139) (lf 999906881764573252) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 117659287601196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 963882477557563468) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 7674521155976508391444) (lf 123710025212065) (lf 123710025212065)) (lf 3440961)) (node (node (lf 6644097059) (lf 125358956118106) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 1035947768177016922) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498697) (lf 882806692101259286) (lf 57731273498697) (lf 57731273498697)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7527091331768779194412) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 74774642999304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076604459) (lf 8191291199919214952470) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 918839882200645643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9150503894947532996662) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 6494019600652427411464) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 999900283486847014) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 10469900316) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 918844280784126024) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 8191048000041778364428) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 8781560013969997512772) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (node (lf 1026930679425286276) (lf 117655261069396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007331) (lf 8560081965106489327636) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 900814490588217388) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 5534689829625983565832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 828753601639006240) (lf 7315497005) (lf 7315497005))) (node (node (lf 385031) (lf 963882476215304203) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 9150566945342316298294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145746) (lf 7674701293364533772296) (lf 135254830145746) (lf 135254830145746)) (node (lf 141303956299961) (lf 1044936280029069354) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 963870386419851398) (lf 918820091528314908) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738221944865) (lf 963880278936961096) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338079) (lf 8560054939110678544396) (lf 6510338079) (lf 6510338079)) (lf 3522845)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (node (lf 7047028807) (lf 1117018059967332436) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 6493947550754970746902) (lf 130307497435301) (lf 130307497435301)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 11074183301) (lf 11074183301)) (node (lf 33538124849165) (lf 94565516869676) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730831) (lf 5903633718300100444168) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 8560145022098342395936) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 1026938369496236043) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 9150485886046581620800) (lf 12349374612) (lf 12349374612)) (node (lf 794709) (lf 8560226073697495678984) (lf 794709) (lf 794709)) (node (lf 17181802716) (lf 8781587024572645507120) (lf 17181802716) (lf 17181802716))) (node (node (lf 10537361555) (lf 981870487788011548) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119024) (lf 1117002666804592712) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926708908190) (lf 7674755338759085572108) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178801)) (node (node (lf 123708011454609) (lf 15435874388) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035209) (lf 1035945569556414550) (lf 128107132035209) (lf 128107132035209)) (node (lf 135805324288167) (lf 7010510428015306260502) (lf 135805324288167) (lf 135805324288167)) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 819749693805658123) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 9150593961442522431532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 7010483398720960593928) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 125351439925259) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675685179542) (lf 8265105220901695832128) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610379350171) (lf 8559955859918876213260) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 122058139484230) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 981896876469731404) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 6272586620770541846548) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 1117012562409291866) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642341) (lf 1044936278686892054) (lf 66528037642341) (lf 66528037642341)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 819749697295401004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871749) (lf 855780694075883568) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355929156955920744490) (lf 7010483408616565243930) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293082253) (lf 981890280943468608) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 100062672355382) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7010555456314998652936) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 855775193363628070) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704491029) (lf 8043555121041219354652) (lf 5704491029) (lf 5704491029)) (node (lf 11732417495893667069982) (lf 963880277192114248) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305051) (lf 720652910891106316) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 1044946171204288582) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1035947767908483156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 7231979442191768993812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260753))) (node (node (node (lf 2483134469) (lf 1008892084880637963) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 7896125292435443646508) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 6124985639985762959368) (lf 5436465227) (lf 5436465227)) (node (lf 130307430383788) (lf 792721500045443104) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 1008906379606097974) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830145686) (lf 7453367386077380771848) (lf 135254830145686) (lf 135254830145686)) (node (lf 1153058410315186360) (lf 855785096081817648) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 188437) (lf 918820093004709916) (lf 188437) (lf 188437)) (node (lf 1441187619047604256) (lf 981894677043822664) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376054815) (lf 8560081960708442816524) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 4362346525) (lf 13690896460) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874309) (lf 136347495776340) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062975421309026468) (lf 828750302432985110) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3514795))) (node (node (node (lf 73735) (lf 14362402902) (lf 73735) (lf 73735)) (node (lf 90673421238059478307602444) (lf 963864885371519020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978771065200842) (lf 7010438362724686807048) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129856913489) (lf 8781532972581023940640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957193) (lf 1117010364392734806) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 8412634137495366893632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794697) (lf 5903624713299868942348) (lf 794697) (lf 794697)) (node (lf 210014640652350) (lf 104465953243198) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14698143899) (lf 9150593952646429409308) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 1026932871938080844) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 5682272796012252938260) (lf 53332690051153) (lf 53332690051153)) (lf 3309873)) (node (node (lf 8265006124671624773776) (lf 119861129461846) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127556839309448) (lf 8412724223781565628506) (lf 127556839309448) (lf 127556839309448)) (node (lf 9076870068535266394278) (lf 828759098526138390) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457387))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8560009900915381501960) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 8560145024297365651492) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 136348770959472) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 8412697187890150195264) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 6493929530858903093260) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 1071971072872398928) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 105565330604086) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926090784102505085681668) (lf 1026932872340865100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 6493974571253223391252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162439)) (node (node (lf 1351717) (lf 15033303136) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1117015860944126048) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 7453340372176197894166) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 125351842627684) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 882787995034877974) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 9150449851752004452406) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 7231862342004387381256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16510632146) (lf 7010555472807673069606) (lf 16510632146) (lf 16510632146))) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 1556634) (lf 8486511185782886891584) (lf 1556634) (lf 1556634)) (node (lf 1810525) (lf 7674521151578461880332) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8191291221909447508030) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 119858981978166) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840344261) (lf 112157703094348) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 8560009907512451268628) (lf 6913040483) (lf 6913040483)) (lf 3342663))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 8486367059599694495788) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 5682227753418909384712) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 765696603746287642) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 105562176880704) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 8412679167994082541622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 855785093397463048) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 8560199068592405823526) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 9150359765465805717532) (lf 5838921751) (lf 5838921751)) (node (lf 106115691372703) (lf 109958277005384) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 8560027917512914272268) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 1071984262045827142) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 1035951066443415636) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 909808493555925012) (lf 128108474425509) (lf 128108474425509)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 12214919222) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 918828889500385324) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 7584211047) (lf 882806692772347936) (lf 7584211047) (lf 7584211047))) (node (node (lf 1302667) (lf 7114227723) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 1116992771199991862) (lf 105564995960976) (lf 105564995960976)) (node (lf 712789) (lf 909801896486158344) (lf 712789) (lf 712789)) (node (lf 893021) (lf 7674701315354766327856) (lf 893021) (lf 893021))) (node (node (lf 270357) (lf 1035913683047972892) (lf 270357) (lf 270357)) (node (lf 106115691323553) (lf 8486529204579442917448) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162959) (lf 855760899712466956) (lf 123710025162959) (lf 123710025162959)) (lf 3195179)) (node (node (lf 87046201075363972919820304) (lf 13691076684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047094345) (lf 981902374027870294) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 7674566193072293806102) (lf 57731273252903) (lf 57731273252903)) (lf 3457381))) (node (node (node (lf 1237127) (lf 15435874315) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 8486484153190006341676) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 8191029983444245594120) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8781559994178788212768) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473609) (lf 119853881704459) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 981890277923520576) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 828743704692031500) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 107764488126532) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236557) (lf 109962706092076) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8043744298613848326220) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 7010438369321756573716) (lf 6510223393) (lf 6510223393)) (lf 3350935)) (node (node (lf 2885984291) (lf 14362214486) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 8560081966206000955414) (lf 1908841) (lf 1908841)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 917610) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947140) (lf 1117019159479009382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 1044917583901933590) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217805837) (lf 1008906378532012043) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 9150485880549023481910) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 747672309632122888) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 101166210400294) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 1026926275673751616) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 7010456379322219577356) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 1044942872669372484) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 12214681654) (lf 1302559) (lf 1302559)) (node (lf 1026932878649893058) (lf 1008923970718318676) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 10469212171) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 7896107278036934131756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 7231754255613330292744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 882806692369694746) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 1008916276754251848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 8265123229802647207990) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 8781695105466144456742) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 864776897476165660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 6510338139) (lf 8781397853597086302220) (lf 6510338139) (lf 6510338139)) (lf 3391773)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (node (lf 5436416071) (lf 1035953265466703956) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 8781695095570539806740) (lf 130307766132933) (lf 130307766132933)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1026915279752036396) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 8191020976244990836744) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 1071957877122252832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 136348502523988) (lf 1433735) (lf 1433735)) (node (lf 1507476) (lf 8265042170506912530496) (lf 1507476) (lf 1507476)) (node (lf 991319) (lf 1071931485487415304) (lf 991319) (lf 991319)) (node (lf 2105581) (lf 8560172052492199690288) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 8265123215508996046876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695649) (lf 1035937872975020104) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708973774) (lf 8560172032700990390284) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391789)) (node (node (lf 106113677893777) (lf 14630469716) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107132035269) (lf 9150593984532266614870) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608643239) (lf 7010501420816051503126) (lf 128108608643239) (lf 128108608643239)) (lf 3457383))) (node (node (node (lf 79174032212100) (lf 16643981319) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 7453178234893030866952) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 8781695102167609573408) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 123152416636939) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552431766) (lf 105560633147456) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765561280206010400794) (lf 7453151215494289850380) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 1044942878038360132) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 119858310889516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 8265123241897275113548) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 8191029990041315360788) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 1035947768579670106) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 101165136658454) (lf 66528037642343) (lf 66528037642343)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 819749695819005996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 666609718516678668) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535475786) (lf 8560226081394077073430) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81000834017453136398098442) (lf 105558753935371) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 963870381587464246) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 7231889363602151653384) (lf 14430134467) (lf 14430134467)) (node (lf 974951) (lf 1044936279760633894) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 8265060189303468556360) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8781343810401557757964) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 8560226106682844512324) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 12885590080) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 1117010363385823316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1035953273856082082) (lf 855785094202769428) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 85767544340491) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 900814490990870572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 5682263782215928414216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 7674593220167616217120) (lf 15906676941) (lf 15906676941))) (node (node (lf 647199) (lf 981896874993221643) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 8412724203990356328502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060220809366) (lf 8560145008904202862600) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775456441) (lf 882798990151155754) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7896026205551422750854) (lf 8043699236229295472668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 9150548940839411433544) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376087639) (lf 7010555458514021908492) (lf 6376087639) (lf 6376087639)) (lf 3277089)) (node (node (lf 14966841503) (lf 13422641224) (lf 14966841503) (lf 14966841503)) (node (lf 4899528713) (lf 126450951569492) (lf 4899528713) (lf 4899528713)) (node (lf 1062977070778040516) (lf 828747003898052630) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 688135) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 1116987273641623596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972619) (lf 6272568599774962565128) (lf 14966972619) (lf 14966972619)) (node (lf 16040706222) (lf 8781505950983259668512) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695919) (lf 117654858416139) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 918839882737614912) (lf 1499191) (lf 1499191)) (node (lf 696393) (lf 8781695088973470040072) (lf 696393) (lf 696393)) (node (lf 7986733119) (lf 8781650074967428808752) (lf 7986733119) (lf 7986733119))) (node (node (lf 120407060603027) (lf 981870488190664732) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119008) (lf 1117002666804641864) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008928926440472734) (lf 8191264172823892541452) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211569)) (node (node (lf 864779649745649808) (lf 868436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127557309112516) (lf 117655261233238) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407143526567) (lf 747680006213517334) (lf 131407143526567) (lf 131407143526567)) (lf 3359083))) (node (node (node (lf 109960827576454) (lf 94563637493771) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 7231844327605877866504) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 7231979450987862016036) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 125351842578443) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220062870) (lf 8412679173491640680512) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066907) (lf 8781316788803793485836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 127555697705030) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 11543593004) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 1008918473831350348) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345375905) (lf 7010456383720266088468) (lf 141302345375905) (lf 141302345375905)) (lf 3195205)) (node (node (lf 15235080355) (lf 125359358771296) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300426) (lf 1035951066711900256) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129454227529) (lf 1071957876451164182) (lf 62129454227529) (lf 62129454227529)) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 999910175803162698) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164155175485482) (lf 720660607472500762) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112710479126669) (lf 981890277923356683) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 100063075008566) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 7231916385199915925512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 7674701309857208188966) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 8264916049926136627228) (lf 10537312403) (lf 10537312403)) (node (lf 12953575607) (lf 981894675970031688) (lf 12953575607) (lf 12953575607)) (node (lf 14832853197) (lf 7453205258689818394636) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 1071967769371164742) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 119853881704532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 855765297758978068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293521))) (node (node (node (lf 4630618117) (lf 1026906483658555403) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 8043699245025388494892) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 6272559592575707807752) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7674638256163890004000) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 112157702848523) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 8486529194683838267446) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 7674728314962298044424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477880) (lf 1044936280431722544) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214780937) (lf 918820093407363100) (lf 2214780937) (lf 2214780937)) (node (lf 1441187618913386528) (lf 9150566955237920948296) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105784551419033653416149022) (lf 8781442889593360089100) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943)) (node (node (lf 6509830173) (lf 119860458373196) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 136347495825492) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070777794724) (lf 7010483406417541988374) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3539297))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 963864885774172204) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 7231799291609604079624) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 909815090625691680) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731789) (lf 1008926169741606919) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 918839884214009920) (lf 105015777091751) (lf 105015777091751)) (node (lf 991329) (lf 6051198665889813790732) (lf 991329) (lf 991329)) (node (lf 210014640521278) (lf 936853188446388286) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14698111123) (lf 1026906484061798428) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1035940071327039564) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 5903633724897170210836) (lf 6510338129) (lf 6510338129)) (lf 3326257)) (node (node (lf 1008911880453079184) (lf 123159664394326) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127557309112456) (lf 8486511200076538052698) (lf 127557309112456) (lf 127557309112456)) (node (lf 1071984270166999206) (lf 7010555464011580047382) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506539))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 8781370829800298774536) (lf 123709085524113) (lf 123709085524113)) (node (lf 13651122103079349665842) (lf 882795691616272420) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 94568469331996) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 8486484164185122619456) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 828744804203675660) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 1071978769453793374) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 109963377180726) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 1026932872743518284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 7010483405318030360596) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211591)) (node (node (lf 1315075282931302404) (lf 136354475212896) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388921925) (lf 1117015860944175200) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196222757368004680) (lf 7674701301061115166742) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 15435907174) (lf 15369281699) (lf 15369281699)) (node (lf 59928820162629) (lf 1117018059967381604) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 8560172038198548529174) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1400971) (lf 918834384642424843) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 900819986669961270) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 738665110377365512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 8781442903887011250214) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 10469670940) (lf 1543675923) (lf 1543675923)) (node (lf 12752076954) (lf 1008911876761583680) (lf 12752076954) (lf 12752076954)) (node (lf 6510321755) (lf 8559964867118130970636) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 8560226103384309628990) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 123157516910646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112713432342661) (lf 1117004865827848268) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 7010501419716539875348) (lf 7181475939) (lf 7181475939)) (lf 3162443))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 864785693569187884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 6051162634893771505672) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742765) (lf 7453250302382673575962) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 105560632983563) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 963870382929657910) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 882806691161735176) (lf 6376054855) (lf 6376054855)) (node (lf 16577781975) (lf 8781559997477323096102) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 819740899725983772) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 109958679658568) (lf 12819292335) (lf 12819292335)) (node (lf 1008927827197264028) (lf 828753600296828940) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3277083) (lf 8781695125257353756746) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 112163608428616) (lf 12819112095) (lf 12819112095)) (node (lf 4899528773) (lf 123152416637012) (lf 4899528773) (lf 4899528773)) (node (lf 130307497681093) (lf 999880487445512212) (lf 130307497681093) (lf 130307497681093)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 12214255627) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 963864884029325356) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731147) (lf 666607516339306504) (lf 7449731147) (lf 7449731147)) (node (lf 7584211023) (lf 101165807747104) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433739) (lf 9329000532) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 900825484228100160) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120967255) (lf 936823494653034504) (lf 8120967255) (lf 8120967255)) (node (lf 892989) (lf 8191210149419573297200) (lf 892989) (lf 892989))) (node (node (lf 172041) (lf 85769021194268) (lf 172041) (lf 172041)) (node (lf 141300197744801) (lf 1026930673720262728) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025162911) (lf 7453340366678639755276) (lf 123710025162911) (lf 123710025162911)) (lf 3244331)) (node (node (lf 106113677910173) (lf 13691125836) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436416009) (lf 9150566962934502342742) (lf 5436416009) (lf 5436416009)) (node (lf 61029808136231) (lf 8191075027137100775446) (lf 61029808136231) (lf 61029808136231)) (lf 3506533))) (node (node (node (lf 1368199) (lf 1106026) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 981879283881033772) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 8559964864919107715080) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 8191291205416773091360) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957257) (lf 119854284357643) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1008911876090396736) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625001034) (lf 7010429357724455305228) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303889002688) (lf 909834889216999492) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 8265105227498765598796) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600452128) (lf 675621312663830548) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375425)) (node (node (lf 2886000675) (lf 136353804124246) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1026940568922259546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 8781442895090918227990) (lf 62129454243941) (lf 62129454243941)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 16643981418) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 1117019159479058534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 1071939182068809750) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 100062672109579) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 8043699250522946633782) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7674593206973476683784) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 909828290939273254) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 1116998268758081600) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 693631313126834188) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 1071964470836248644) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 12214730806) (lf 2214846491) (lf 2214846491)) (node (lf 918844288368394372) (lf 1026938369496236116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789603) (lf 7010555462912068419604) (lf 15369789603) (lf 15369789603)) (lf 3391821))) (node (node (node (lf 1089541) (lf 819740897712504843) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8043681230626878980140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 630578719320277000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 1044936278955327514) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 1008916274136809483) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 8412697182392592056374) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 1044936277747367944) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264583272) (lf 8560081977201117233194) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963857191810515078) (lf 9150449837458353291292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356260913) (lf 8412679177889687191624) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510338135) (lf 828755799320117260) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 125351439925332) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132901) (lf 5903651740395191353366) (lf 130307766132901) (lf 130307766132901)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 13422878792) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 1035922479140995116) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448523) (lf 8559955857719852957704) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 7674701306558673305632) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695879) (lf 981902375571374166) (lf 1695879) (lf 1695879)) (node (lf 12349374612) (lf 900825485704495168) (lf 12349374612) (lf 12349374612)) (node (lf 6510256201) (lf 8560199052099731406856) (lf 6510256201) (lf 6510256201)) (node (lf 2105565) (lf 1071953475719970864) (lf 2105565) (lf 2105565))) (node (node (lf 10404368998033136959498) (lf 8412697168098940895260) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197630113) (lf 9150620998433449492552) (lf 141300197630113) (lf 141300197630113)) (node (lf 8265145767599913156766) (lf 909804095509413900) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457325)) (node (node (lf 123705863938193) (lf 15033172052) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455598217) (lf 1026938369899003990) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726957799) (lf 7674584207470803320854) (lf 135805726957799) (lf 135805726957799)) (lf 3228009))) (node (node (node (lf 900799099506311300) (lf 16644104312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1008900881645305900) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461164236816) (lf 6493974564656153624584) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 828753601907441700) (lf 958547) (lf 958547))) (node (node (lf 9731940489) (lf 123152819290123) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287311014) (lf 1116998268757901376) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765570287405265141786) (lf 7674512144379207122956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 1071964475802632260) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663780156267462668) (lf 123156845821996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1017928978064244931) (lf 8486484170782192386124) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025113761) (lf 8559964871516177481748) (lf 123710025113761) (lf 123710025113761)) (lf 3506497)) (node (node (lf 11476967587) (lf 14630600794) (lf 11476967587) (lf 11476967587)) (node (lf 120410416439491) (lf 119854284488794) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454243913) (lf 936849887629803542) (lf 62129454243913) (lf 62129454243913)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 7896026213243641315372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 1071944680097038368) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355938164705535475754) (lf 8781695096670051434518) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95117487743109) (lf 963875882433953856) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 1008906378532257846) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 765686708141637640) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 1071957877524906022) (lf 974935) (lf 974935))) (node (node (lf 945840594210685075) (lf 774704903452196892) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362592287) (lf 8486421118188385828936) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 6272613637970259607564) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 8781587035567761784900) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649892996) (lf 1008926169741606996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 936849887495585812) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 963856087935844363) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783114616842) (lf 9150485875051465343020) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8707854109071898083468) (lf 5903624711100845686792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 1008918473160097803) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 8486511180285328752694) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568553951382) (lf 8781505937789120135176) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 8191264189316566958122) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214780949) (lf 8265060165114212745244) (lf 2214780949) (lf 2214780949)) (node (lf 1441187619047702560) (lf 8265123239698251857992) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6376087631) (lf 792710504929165324) (lf 6376087631) (lf 6376087631)) (lf 3195173)) (node (node (lf 1318945) (lf 13422690376) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 126451354222676) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062977070778040484) (lf 7010456384819777716246) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1106004) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 8043744281021662281772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 6493929528659879837704) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 882793492593016864) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 117656804786262) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 8043699256020504772672) (lf 30239992635415) (lf 30239992635415)) (node (lf 991317) (lf 5534689831825006821388) (lf 991317) (lf 991317)) (node (lf 7449862207) (lf 8781695110963702595632) (lf 7449862207) (lf 7449862207))) (node (node (lf 14698127515) (lf 9150566931048665137180) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231053472) (lf 981896874993287244) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1004422578034032798) (lf 8781559983183671934988) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244337)) (node (node (lf 1008894837821505680) (lf 917588) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114362699776136) (lf 1117010363385987158) (lf 114362699776136) (lf 114362699776136)) (node (lf 135805726941351) (lf 7674593214670058078230) (lf 135805726941351) (lf 135805726941351)) (lf 3391851))) (node (node (node (lf 109960827576452) (lf 963864887317676076) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 1026915280154820652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 720650711867850760) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 855774093852000292) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 1117018060974129252) (lf 10805715081) (lf 10805715081)) (node (lf 12953526455) (lf 9150548936441364922432) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 5682272791614206427148) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 130854232637510) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682651) (lf 11543642156) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 1008918474234003532) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 693635711173345300) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227973)) (node (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 1035951067114553440) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66527500738633) (lf 7231979443291280621590) (lf 66527500738633) (lf 66527500738633)) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 864785692092792876) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871693) (lf 1071971068376105040) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 8560009910810986151962) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 1008911876090232843) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1116992771199762486) (lf 12819226791) (lf 12819226791)) (node (lf 5704933445) (lf 792708305905909768) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 8560145025396877279270) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 8486276978811053899804) (lf 10537312389) (lf 10537312389)) (node (lf 12953575599) (lf 1008916274136907848) (lf 12953575599) (lf 12953575599)) (node (lf 14832853149) (lf 8560009903114404757516) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 999913472794427462) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 119854284357716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 7674701299961603538964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 85769020735499) (lf 2483200005) (lf 2483200005)) (node (lf 11745452195) (lf 8265060173910305767468) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 8560081971703559094304) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 117656804573268) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1026920777712959542) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510272597) (lf 8191237149027105013768) (lf 6510272597) (lf 6510272597)) (node (lf 136905708339384) (lf 1071957878195994672) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 270359) (lf 9150503880653881835548) (lf 270359) (lf 270359)) (node (lf 106115691389105) (lf 1008916274808094792) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 855785093665898508) (lf 123710025195735) (lf 123710025195735)) (lf 3309863)) (node (node (lf 53330676293661) (lf 123158993305676) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028805) (lf 8265123247394833252438) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9150548925446248644652) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 675614715594063880) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 1044923081460072480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 918839884616663104) (lf 105015777091735) (lf 105015777091735)) (node (lf 991305) (lf 6124985642184786214924) (lf 991305) (lf 991305)) (node (lf 210014103650366) (lf 999903583229689918) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043492070650799079562) (lf 1116978477548830748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 112157300260940) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 6272568606372032331796) (lf 6510338081) (lf 6510338081)) (lf 3359031)) (node (node (lf 1008911880453062800) (lf 125358687682646) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 1008926170412744794) (lf 1663051) (lf 1663051)) (node (lf 1108013067185963174) (lf 7453277321781414592534) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539307))) (node (node (node (lf 352267) (lf 1026915279751708683) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 94565517049900) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 6272631650169745866760) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023651) (lf 8781695104366632828964) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 100066027552796) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 981890278997311552) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 7010438364923710062604) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 1071984267011932264) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 112162400469046) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342723) (lf 9150611993433217990732) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564843680) (lf 720657308937617428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227975)) (node (node (lf 10773348923200854310916) (lf 126459138850916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132727140427) (lf 1035953265735155812) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196226605860044872) (lf 8191210135125922136086) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p32697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be2854c05b01021bc483f50a78fea42963b987710679428e391877c8e2302e43bf8710a1431a1c7a0509f97be192c5ee5009a01202e27f7c2851fdd427608087128f13171c5f5864117d91dfe40587888e27021c14880d687eb02241fa470f81721c3c38988090ff61be43bf8399000e01a21fcc08907f1426e504864b14194266033829301ad425e1de8468a113066403e9088a12b030c849c0d50585424622c908a8faf1f5c408908f903e1b62846c4510aad422e1508654a113042416c871ca10f030c16250858062024a841c6fd0e8d41c6072844320e141fe21d805b06c241fa840c05b20ff0ec41cd5077a0ee02e283ec79508d541ee22b8654a0f30a7432a50778e261bf403447198e3202e283ac0bf20e7034416143e78c260f9a82ac56120a941c61db86ef80b61bba837c3830b7541b638780b8a0d73fc410b506981a6034432a50678b7e1962832c331056d418e2b0846ca0c3174432c5009a012086a3b0c7e50ec1417e05f80d10589400612182be8dd7003c05c90010dd5417608582cc8e931ee43a447778ff61dda82dc10b1fe91e163b28784a0b30cfc162473f8e7e02e282bc71101713db605c8f6d08d1415605c846d1edb3db4387500583da4012383c6fd0e0d14ae28384910a5613a27f2c0671fc908ce03f8232a08b1a1c822505380c6011c7ef504180c64102828c0fd05891c2e3a487b90e15413e14982c4a05f020c0798269205d1dae400876aa09b07ec168504b8526089a824c6af0d961ffc408880ea08f02fc065900e9fcb0a4c7f250458d1e1aba821c81f0f5b20443d648019006200238bc71701711e8e40887a2a08303e4807503f83a20d5a81ec6970a5e1b7281dc5e91ea93fa60788fe8a073114c32a406d809201b281bc45301ad1ce60778738a06b0a8c32a406d80c601b406186549feb01940d88ff48e8720243a1473d8ff61cf237ec7fb0df94046077806c8e3b017405c871d024d1d163a2901105691c1640587049fd73fac15a503390361b727abc6871fb2206e3658f57103540c679f87be9ffb167433e8ffd0f7d40be02780a8a03701fc02f81e7203608d4816c73b2057202c3a25009a0121cf2814c1d106b1409e02f901aa00f063c0b280b901221cfe38788090e051ce6041804501511bce022804703111bc63c280b90de61c62374c7390e7e1ba437886f90f06401a812c71301711bbe05c870f0e261ba437786f90efe401e8038068a0470d74810c0b907361c4c80fc7fb0efd407639f87b90f05406e0f38216a03305f40ea501786c212b41d0501580923dea809c173059940464058754a01f011c036500d8112402e22780d68e3b1c74804c7fb0e251d6e378875aa00f001c1cd4fe9810605f47f45005853e019c16e82268e4f1f94393500390121ce2391c80b0e451dee404877aa003202c3884fff821604b27fec81d0fed3e4e0448f929ff71bc439f4ff9903e3fde40887d69feb0b7c0964ff381e60b0a7f8c73f01721bc438b4fef83ce08527f6c2b31fd702e43a988090e1d3fa602680a89fcf019c14f8fe583da089a039c06300e53f8e033829f03da08a27f0c8230fe3199437ac6f50fe101be025806e9fbf03dc0364f418d1e3d020fac1f50d093f7630286b89fb7027421b46f78ffa1bdc40d8fd98d1e1b727ebc6a505f21af27eac6a50dc60bec35e4fd38ede0cda7e8cf9500593f3e3b386f710363f2a7e6c1ef009e08427e5c6990db93f263b3875f903a1d7a7e3c1b506553f1628e86d29f87049416d47f98ff219f23d2c8030f491eae3d5881d0e553f0602982109f7f20743d54fbd804e00a42ca4fbb8a4a02740e781869f7307dc14e824083830ac40e0833c9f6f0a641204fb58dc21ae2244c6d90cc6206c40e87ea88ff11fc06184889f670054014838e9f6307bc1844faf860a0c247d6c08703de0a6c1204fab80c603e40364fa98dc21b027d3cf9f19a60ecc6634fa5856a3e8e39c88090ea53e8605f80c30aa53e7e1e283ad19953e763c0871f8fca1c7a7cdc0c9019e00b27ccc6290d1216847cbc6cb0f86200c4094f9583e21a127c9c45507f13e46351854c9f1f116406b4f8d8a4210ca7c5c67f0d0612da7c4c1a90a9d3e1e37186c09f0b1a8435f4f8381ee06940eb4f8181ee3dfe031806c9efb042c09041df8a4210da0ecc1df017e07627bdc06307a601c27bcc6390da53dde2b78451090d3dd603180f900e13dce03183d100e13dc607e834905893dbe3bd8f6d90121e522bac2970cad12ee25d8681096915ce2ba85730da53dae2b685690da53d962288487017e154a2b5c1a903aa075c372856b0da5154604483651ec915362a880d30a993da60d4856f1ecf11442a9406f80c603ec1e7806e9ecb105422783f09ec7125424b8f5f05953d863658335101e20443b44f5f841e081c0164f5d827e33fa7adc5250da53d6628583e30c4a139c36587ab1eaf20744064f558d0e1abc2ce8f538ffe1f0640887c09ea309547a7c6cb0e9e1fcc40a4f4d8c723d2e29086d29e93142c1f184ec9e8f141c2744f4588ea11f406b4f438d0e1a3c2ef85e30bca18f47a0c6af0db61ff479fc81d10353cf608a815e9e773cec5d484c317953cee26384d117253ce6576830d14a53cde3138a0c9e6b18b415686689e6707cc14c822e9e63141c295849109cd3cbe315851108193cb6156862d04a9) (ReplayFast.packedGroup 6 0x190430c51a58dca07441aa51a386260c128d0c51f2335467e3988812a33b1f543c6519b82ae13f28ccc58f0059465e29684eaa32b1dd43cb519388ca103e315840ea323163c2c6802ca303144c8c0518f8faa20328bdc50922f51dae3b58336a31b073c0e480d684af0ab412b518b8c3e1b4a8c4c1ef0481460e040807b2305461e040807f22fd461640087d8a3071194207518180fa01ec18781bf02d945fe2c3861aa2fb1b94369517b891e13b28bcc7910e5d002602f8783203e3fec8128009042d45de04180f101ad45d628e8500a2e70144055517187ea0fe41b281dea23303fc88c516f8e0a1df28b6c361076e42ae1cd90ab00d142de0d480ff216d45ae1408331063545a601b80e5078601a28b3c28106621c5c3b1831aa2cb148c0c55163876a0f0476551619aae171c6a7515f88a6194a8aec11121c5456e2a4849309f5456631c843489eb13d479e51578186030432a457f8cb6170432645798afe1b3c2bc515581f23dce0258f72a2a706ac09651518b620e528a7c4930a3614fc27d514d81c200f42048092a12f1c1481590968e8b09140f28744a2970b0c06a8482a29306941a281dca28f069c0ee5145836a15528a1c1010585450601a8068a27f13842ab513d8b2a1a12630c13b18c144ce7f4817d009a09b4899513b8f0a0e62899c1810ae644cc0ec51398ae6076289bc295067e44ba89ad06b071d44ce1a786d28fcb069c80c47af8fca1ebc273513186961b4a80ed01d043144be08082c4a25b10fc3dd512b81e60b12894c56f03b9449e0d9812c9f933f2419a5125802a3dfa891c0131efd448614b82c2a1870194861511f81a2075288ec34522370a5482851198ade076a88bc2950589445619080d6a2270a540da90b89f1f06d47c751118aca11a2887c35d07314436252812ea21741ac1c951098a2a1b2a883c217001a0e6a882c45921f5440e16a821a9f1f0a8c7c7501da03a0e7a880c50b1ec13dee07d8f7aa1ff0f44039508581f63dfa213c249210909be13786d2830303d40c0842701553e967ca82108fa709fc2e1865d1f4a085a2fec2170e761d043ba87850fa60df41ce84c30bf943f62568126a0fb1eec83e50fb8546195a6b4c1471ad143e637e80689ad305046b450f780923dfa87ac35d073543ce0d88ffea1e31dc4365474584fa1d1411a50ef8c521f82873c79508d142a62d88392a12f023c0028234a11303d421280aca10b023c3858234a10303fc0eb50718d9641b63b88336a0d70da41b38684a0cb066c3dd5063808e3dfa240c0ff0901406e804812ea02f1d1c39e8feea01f01340be90e6a0131aac1775007a03a0e6a39fc07b0e7d3e9e02f906a9f3f017c8044f2f81ba401a796c08120e1207622190a88dd30184374481981ce425a40bc43f20c52056140906487cf02041f3481185164222407c445202d202e2f28fa6901310f4840480380f642123fdc28520351fe61e38f9e80d3016c034459f8d12167a10ac05f0429024e03d8092846b01fc11a414d80fa05320a7c07d029d0e76030839c873701841cd408f80f6023a1ccc06107310e8603083a0873f01841cf421980be086210ec05f0439085e02f82168437017c10d412780ba049a1f2c08107c9024603d8090812b01ec04a47f388ca3cba251c68b094508e603f82388d5f1a1c357423780fe08da3f4c30d1e59168634485a08b371a242cd459d8d1216723f3c065201d1f9640187f88f87200c3e147e19022203a3c7c8110f1d1d36408874c8e5b2044396400f8ff6003a3e7c7fb0f9d1eee404906c8f0f20243f0477390121e1a3b8c7730ee11d463b987508e671dcc39947b38f761eca3d4c7bb0f511e4e3dd87928e631eec39847db8fe61f6a3e6c7f30f991e463f987908f8b1fcc3e2467d903a19f23eac81d0fa91f2e40e87ca8ecb1d943f447d38eca1f4a3cfc7650f3d1de63b287788f731ee43f347d18f721f423dbc7e50f6d1cd63f287348eeb202c3ba473790161cda365c8190d95204e40b86ca901f203c365480d901a1b2a3fbc8150d951bb640986ca8cfb1fdc33e400f8dda003a7f7c05f1fdd412e033904aa1db1a8c35e4fb9810e3ee27dbc0871f6d3dde07f8f7687e302241f840ad810602b2113c067044d0fce04483f287ef02241fb422f80ce08ba115c067045508a60338228845b019c1164241810e0902096c065025904ce0328132826b019409a407580c601d2055c083015502a604180a882630194098412f80ca04ba038c06300e13cf60428f3c82bf02140af4f7580923dd280ac0fb20293cce0338f32a1d706947ffc0651ffd43a637386d28e9f1fcc3a750e781e2020c05580a903ae436c0ea50e58dca3d2a871c065034a04b2870c63904e5437e35186b8a1bb0a04074833105653f7e03281a51fbd436e3728f4ca1b3030432b50d7848a07f286ac5530aaa434e2498500a1a303fc24147638f721d8a867c52f14ad1e2e3b2878aa19b01ec06f82510076023a865c0290729432604281af2171431e02382d0a18b019c0d282e30259430e0d280d6a18307b410850bf853a196238ac063009201c205cc715017140460228063202142f60248f80a17701247d550b9820242de22880d68e7f1cfc0494fdf9fbe04b285ac065025e3f7e00a8fde80ef012c03b50b3852e0b12858c65f08d542be22b908aa15b0f8c4d650ab8ef6)) (q (ReplayFast.packedGroup 6 0x30cc978813f186d07ae03180671876033405e828b04fe310c82c8c3e83d307ac0f4867ca5e315bc1d68c4aa57b0e8c95e52ef875232f2976c5870c461672975c58b0b6d3cbe01d8f2ea1531a0c33f84b89c8b006c0088f5b02411786308860f0b1616ea2eec5e10cfe177270ec3b51de937ae6f5813d1c89343e00f80112151059e6878e1d02ce346a687c16902c6343a974ce05027a395a973c68f0db14b962528554a5c713dc2a952e18c72029c21b52df86c20f9296ec0cb00363d6c0af52db801a001485552d9a2de024296bc01f002216b41c952658d4a0bec93252d38c6e1b4a961c6a505f24b0a968c06700c60eb41e38c8c915b4b4496948ab915a234426d88aa915b132426588aca5a74b4c264885ea5ab01940318c6509563322969c0650976216a968c0cf019601942aa85530d46124c25c4efd9dfa019403192cf827e316277ec06318e1392609e8e489de73bcc2e38efca59b0c547e592cb866a4b263b88826a58f033405e82c4a58b082c16552c380ce019417952c18c6e16f295fc58b0bbd4af606780bd090d4aee7bf92b9802e089a8b5c19322d54ade13f8fa6a56b1ba410b52b386ba0e9c1cc52b183c64abe1468216a1f311a487c8798a53b011494e52ad81a6030c0ee52ab8532098416150d981864362954c36507e102a60548f5b01594a9e272814ea54b065c0848126a5471254950c36d0d094a7e142821ca2b714741f5915aa53b03bc038529b8b8e020430981e71f4e085c3fd8741055e1d9432652998aee47247a2529788ae0db41f95295a31a15f2949c7f70fb61852948c7db0f614a3e09782f4a51b019c114802301ad4a2e3ff87c10b351eae3d5816ca5131aac3425287808e01ca942c3772507161c2cd457d8a4615f2940c493097949fe0d391f2a4f71884296927b0cee19d493ec7d70c2949ee2968621058e49c293bc31124ed49e63688187030a013405652638b16498a93bc633011a49d63fb8791082549ce35584b2a38718a4320858723861852938c5070a5a139a937c63f0b121852936c639014e09d2935c381071200b2865c015219549a618a91f8a4cf0d4c15386648fdf1f0c3f752658dc61aea6adc11b1ab5498e30185b4a4c3118c331525f8112021428f84fea4bb04946f8525b819202ec243525988ee160292bc1210599495679f86daa4a7149421952518106021c917c637245d492e04180852495448e05d9122a49f03240628089010a48cc2aa84fea49b161c2ce524b8a4607440c3524987c618527e1c3e309cd356e6ad8cd702ca357234fc69f1f85491e1f1861aa48b1b440c352438fee1bd433147f18fe21fda920c7f70f8a166a91fc7db0c2d48f613a80c701760b128b6c44322d948be10582769afb463c30b4d758fee1bd43334d199aea48bc6be81671a3135d66ba8e1aa47718ac409523984d60b0a91bc487086548d629684e8a467022404290d2a4630084062812c9aeb35d40b48d0ca45f058c0b28ce6a45b0a640f98228a4570a4c90e522980a202b2913c9d113760dd44d452258c4e192c3f0881f241d488e0fb8684a4431a140fb8308a43f01fc13e8716a43b07b411442bf81fa0d2415f521b888e0d842e383a0a433171c1cf5217810211143dd521585160684812521383c607f2908c1a7034a37f2907c6950db5483607e920b834e035a904c3490581481e07e92058352035a901c291058548060148120a3ff17dc2f98b4ca3fb18a48e94b478bda17c42f48b469ea73d4c35751f9861a0cda8e4c0650975425e249919a8b3f161c2cf4d7b80ae442a6b4d1f301ae02141844d5f88020ff4674403380660bfa630c30d055a3d8262ac66518471bd44024033a3921a8c0d381d5094a0c240b9817502ae054c871832b01aa0a5425c84bb092a0fe48f58033184630f662b813b187d308e0a38d7b1ac100ce0d381dd0ade0cac151829f04f607540b08033084e308c6308c489847109c611813b187a184c6284c2398aa184c63444279ad2051c0a08d5f0c2635c2019c42723f200c4019870b8282335a213c4270276308c62a80390e15109e2138c47184230f46288c4b1876001c21e80df0492171c1d090970ef947e60a3814123f147ee82184e8a3f3335c6af870b81be0924047870b046d109e6108c3d1876037c0f384269c1f03fc0788cee9bab383470785c31ba947de27283e4a3eb0a5419551f3810e0a6c06b51f1853e089a083c10702123362841d083046547be12481e7046547b602b802c9af704fc0a08d7b187e47ae85e82d0a3d316448f3c6a90d09479613e81e5048a08d28f1c44b0b820e6a8f0c65f056d477e0d581110269477630b91db862608c418142c78f6620943d887db0c82185433986d885830b1c06082c0a3b30c7418151d78a4a029c0c55113a2260d628eac4590ae9444e8898580a3a716142ce51d18b961f2c3df4ffd8d8e1b0c2c28ffca39f1b8c36951cd892613f28e5c6410db547260d391c785360caa8e2c4590cad470e2cd91c18f861f621cbd19d08210e361c68019072d46fe3fb86f50cd146f607a80aca3771ae433f85b6a3731b8436951878c46461a8dbc157061146d628a8379082113be29a84ee8c33188430c51b384160b428d8c157031146be35584bca35b1aac17851ab8fee1f6c30d51a98d0616dc2da805706ce0e3a3a5c7d50e95469e2948fd88c33) (ReplayFast.packedGroup 6 0x15fe225857e903b039c40e50278c46409a7a0c45d1e81452607e914891a300ec46852bb85264aea609c3b718250f2e1da83caa4f7190493d52a783364a9a942c62325090b1e31082c6a42700d49095219889648628ffc5e923fd483614a920c89df124427751978a0e465a8c1c62b23051f9607887e4a60b0a1c119481781d6205a40ac0e910290f9e22383e6901f018440752f18a3e4bc2705c43b1c15368e0d78da2a60706bc6504c478072311a970c52525c14c0614b8f70a5ff0694097459f8c46167a937c62124dd47f62f391fca5fb0c547e550978a3e425a8a9c11122a544660d491189007036c40152fb8dc243b227ac1af09e906060268180a5f3107c13392f7a5de4bdc056519b87ea0fcc1b5919aa5ef005c00c824101aa0fca97ac5c723a14bce33b84eca5e3055c27f52ef8182030c120802b07e54b8e22c829d01ad4b7604088d51e62239296bc1d10af94b560f68226a5a30a4c11652bd83da08aa95ac6290b354abe96d821880670d04019529f86ba0e72945c457217d474696d92b4a32b11640da8552a0b3079c94f4ff18a123fc2813c3790b3d2df65be90270c5618a45bd502796fa30143178b8496fb1884312862316f94066528862d17713fc628b851512693ede08080fd0af13bf62fa8efc980717d42f785f918053d061d88c4c969719143208b4a9e5f1aa42c585d8901726e42f689b28cfb19f44054f1f81f20b12786c30904ba3eba3fcc67d0ff2334a33ec3b50cf93c2e4d88efd8bf228125a7c37906ee269a5a3c5e70bea17cc5a74b4596922d1c5a24ee5808e3df2751c1ef0421395e342906b1c8b164c0164e0b86be0ff41f24e0983e63eda702c1a501e240626d1c45525c5359e0888ff49a1f17742ec82eb0d4e04d2328c1b10655193e32780d50ca133462c291fd0c8a4742100c1e3042a0804632c7370e751bae1dc8409007a038421e835d0dd64acc3be901f0eea1e641bd84d308d11bae1dc8409007a038426284c906f64654234410980fa04240cb86ea98bb131426484cd17551bc603e8061094e066c37892b2987718bc2cd4c2f8d22161494586ae8aa318bc7aa44178b8e4aba02ccc3b00b20ed4032806307460eb41d38c6318ba105c2a88c2f1ed6472463284a709be46e446d4cc98a4a062a65fc6290cc5328627b815e991708cc3a4921e80b304ec02c4c878c6a3d6a642c3130ded31de20a8482987701640a38c3a98bf0ab4186833c989b31341de83c31e41313678483c91e19312628e8432988f05a406e80909877016403180650276317a61cc5af0c2130b603386a70bbd304e1d792ee91a3094404948ab8b1616d2452c1e3042921de32285c890bf01947c5482b8c8a0c5490741eb83d632a41e08ee483d70ed41d38ca680b320ac1d1801f002201642908523071e006c008812100c607ac62383c11b4507ae1da83a7188901660f580589057016443b885f114a2344415852923920e8c25388ab2392304a468c063101614a48e48065198e317c665855d09522344609c5770d6e137c46d48a58a52472403283b5078e2294704487790ee0ed443b92bd0746019460983c11c0a105c2b981491b81304e02c85292392229243bc87700b123c61d983bf197121de29491c900ca018c43b8c5f114b12a442d48778a524724253885a90bf30b41da83c71de120ae03183b510160eb466943cb87820f2c78641eb874614a48e488aa80b301641da805900ca07ac1e381411c1115b61429026882f033c05e8c3883d701641e08551082e15bc0f58e5700ca04f470241eb817a0e8c06784830aa2016420b856903d6108c369445f90d60ab4425441783d60e8c06780bd07820f1c7858f1f189230ea0f5c3b50282019470583c70ada382202cc55103d60e8c032806310ee105c4058c2d189a217c6638c5f077232e41648c8703c623c437286e10ae24b1c63b8c9f01d620ac198805908be2292415c063258e327c609886b10de197c7a0405984fe064402c82d9066208544158ff0989b018c43b83a300ca0eb41d38c63197a23c42b88c3f827e31e237bc6f7208923c600f801111e130be00f80110a420e3a616c06319520eb4655441783d6154443b856f1dfa0e8c06780bd082e120a3aac7370ea9235e66583a71981105e2a881eb10ee30fc164856f0ada15a420b8f6b00c6033405e801d0c7210a41618241185e327c46b8842882f0e8c06680bd00ce019403183a70766322c62e8c75190a33040f181910da6105c31a8639085232ec30582c3185a020422185bf193a037495b4c3f83d6108c2a88f6b10ed235e124825118fd21de1d180cf019a02f40318cad1992472496a83ad074e334465f82c9189230fc36686e5225e225c24188d719421094156827910ed312600f801108420e3a61fc06319920e9c65f83ad19a20e8c06780bd18771b4c61cc423090530d60ab8304882f033c05e8417090523c61c9838f0c6a391242fc06725a23a8a33ec3c707963c822a8c4db10bd07ae03181eb188e01940a08d6683d70ed40318c41189a19f447888ad0d461b8435c83ad074e07ac6258551188923c633e8063189a136c0318c41075a0ecc1d38c4b189e31140f5855109be23c22a8c0630746016400f80110a7e4bc42b685511a1e4b5c1c78c37189230e41fd842525ba02042218c211e5e30d233ec063189a0e8c455806300ca))) (q (q (ReplayFast.packedGroup 6 0x48d62479234a8d751ac3128627147d51ae5ba863314dd51262c7858d2891406680c86210c4e294a98ec5250c6a028c98e54698a4a18d400c80a307164dfa42fc15302a2055c042858f0b1a3e6c42f9448a8cf163ca024be38a1e14245f1546585ba501aa31c3eb0859518622a8554a8bf0ab48df52378106022405d80c9246d51765cf852b17254d969b2944ea8b700740fc823f01ad51662838ba0a89f513ca245457810a008ca02536b817a4daaa2ad3b1063a054409782eca6d7033c9b584870859514e2c4863f0c2d514636685b490bf154c42f53fd87c64ff2a27c0cd04815136a218305034e06127f9c2911fe5512e0428087060d51260168f0582a65012728d4491e0a159472854498abe157472754478b1e07e2a22c1dd030d510e0c2818901e20772a20cc11055a2a029bfd37f086950fe1488240a20329145ba8bf914de2f7c58382ad220150f61b283f2a877190497354398b1e1a125c2c3e324f529165c286250c4e188452254378b12192c8ee920e94cf299c5f7862714d1299e310862d14cd5066a0c86270c422a0aa1ac6010d7d50ce34786450bda12229e9ca670c662dc2965c3e327b12a4696586da89df190454883e327a613bc34c942315e52a4656c936f152150c67d785bca31f0f8c285918f0fee203411887db1e7e0c0c189941ea85f3154822542d86264a3aa15c6450bda198aa14c1b50609509e31a935ea84b4dbc18a92caa7fb141c4068fbf0fee1f6c296919724e2052c33b86750c3640cc11893fca84714d436c53d395762ab43208619283e185411883130cee0c1c0a584ec89df1864a0f823106264f4c277528f8d4a0c0c1828e0902a2054c94754218c821a5c36d44ef862a2ab42778aa2a83f190430a86730db550763f4874f0eda0cd2a0dc7e10ed20cf239cc73907b15066608862d15015056287850717392e16a0a8b850c6629faa0bc5130a2224eaa0ac62b0c5a290aa09d4130c5a18a453b5413980a18c453f54118a22141c5b8540f837a05aa985c51326154dee296937aa81b05e4183540b95660c5458154098d52164c34254079c120c0a9ffc6830d024ffaa02c309060a500e14d8240a803141c48453ff8446178a9fec313060d4fee0a58308a7f308f413b53f786e2167a9fac6a70d093f4e3988fd2a7e70c9c1814fcf9f9e0cda9f8c51912154fbe7ec93ed8296468a9f5c3151ec12e6e5cd850b16b94ece32593b327d33fe490753e78d4a1a1299ad33504814f9611d926c9267142c49953e386560c0a9b9d37309653d4e3118f5325054f669d98ff927b14f8631887e09fb714947ed53df844e178a99ac58f26694f76284850f17bd4f6e02b8392a7b3192c34a86d8a7af0c3440953d58a1214542878b6ca5471aac95153d382960c1a9e8c6a30d094aee07c92baa79f08c48bf53cd8fa21e0a9dfd1d9063a1a9417d93bea79714bc36c53c98f961ff281dc5850d2240ea8ccc5bd0b6e0e2c8cc53c7a5964dba9e2c6a905e54f0e2499272a7830c4c81953bf9c120bba9dec29d06054eee8ed86daa7730c4c18153978d224e5a9daca39149e18949da53b78c7a4dba983c3790c4a1a2c40986ed260e1e4c3e18411049a409a950c36b25414ed63fb87db27653d3e3118f4ea767162432586149f733ee42ef53b1863a0c125bdcb7b0c6218bc5214b7b94ee18cc5bd4f4f8c4e189452042599e9e09629d7c08d10261e4c20853ad929614645b153ab837e41c29d4c315152d4e9e18a8336a74b113c2bb53a3854e09d29d0c0f501554e7e22e8576a73b126c0ae84fca737113c1f95399811609e29cbc5e90d5d4e5635385d8a7270f5402583dca0db41b4413539186520c0a9c7c5870c464e367cb859ca527161c3119292a7170dac08a8f9b07f14e262278486a70f1a842f153858d4e178a9c1cbc5156214bc92e53818d2e14d4819537f87f2113c21b537d81a60caa9bdc52f17814de63ec87c325054dde2f085bca35718848d5537588f2035a9b5c01f26d54dce34185d8a6e31254016517f8c4645fa9b7c699062a1b6a9b6c151030d4dae06783f8a6d30db41fc53678d4e12ca3e3c7a90f8d4bce979866d0cde186c94884eca5e720348d58fbf25e54d960fb81ef0b6d4d8e2f6934d26434c8441053618d0619fc259535f870a498a9aec2f126b706ac088815ea6b303fc24353578be619929aad2a307f14d4e1b884a29157180445553519fee4d3e3f68662a69b1a5432286d8a6934d245dc534b8d4612ca9a4c64517694d1e320864b16994d16320864b17ed4d0e320864b176d2e2e296852f17154d0635192a2a67f00b43fcc4970d0919f633e87f8a67b125c09491aea67703b483e53398a6a497299bc0d103b918762c4864b0c394cd60f785baa66711dc2bb53318c0a176a997c3850b754cb602b8436a65711e4994c387086d4c9e30c8641264b1f6c41186daa6470e2c10685baa6432004822531f8c8a483a98ec38b086d4c6e3f087ff20894c6631486caa627161c9895317a382167298ac6211811463e30c8621231d4c4e3478f54a6230a44162530fa30a1862986c689260d4a162fa9284a61706fc0b553098c42188c5d853078c46161c8d54c07982218a460350f981ce43e294dc27d253549de28c9276a2a3015c8a84cd18bce3342378c4490de130be2f48c2e90ef1a5443b51e181da478290ac05f2429) (ReplayFast.packedGroup 6 0x141c5cf535f8a1e141c5cc50a7a14e19a29a9c2ad1e6a2f7c19a533588ba10ba91fc7f70b0e48fa977cafb061a298a965c45725420fe291bc47126e9488e8bd91a9a52218527a7c4a30f8e4a0a5bdcf4f16f54406a028309004e44028cdcfbf0f7d4406015849d24452fee344938e962f1f1c2d0485f85fa217a565c4db09922c6a230c46102ae3ebc1658b17190e501400e8acb0d6e0c141a186e6965b13542628b2c962f11840ab8faf05960c24a0283050a3e2fec58b86e70da63ce4a14948b238e0774a1c8f598186155279cc51f09fe466c97b92ef01a6511258bc30506120a6c7d782cb05f22c5c1958607017e069c93c946e9aeb189c9eb4bfb8a3e055c190834306821b4c93c80c325de43549784bdf8dea1db25a0c509091e0b442dd811926a52cee24a8f5e960f181c86f4a6f81fe0774475c0d30909226e156899488c311844e784d711351186475846111362ae4537863526be0e142928b06963f12541b74b078a5a134480c89d724f60f7c216845d2866274a475c89b11d62ae626889d491d7226c4758a6f89a22732475c89b09a22d0244dc46111362c7c5fd88eb17be2e9c303868b159629bc37193bf05fa437c55c82cb0a9a2f247d78535024a477c6f84a6f94de2c1c186910106260c541818f5915712c7e44d8ad989a6275244dcb1f13d22c7c230889b070a321ca34863513e61b8c56c489b963e226c4f94afd855a0c346ba489b88c24f544e6860711361b8c86f84bf13b5226e4f8889b08ca26f244dc68b12da1904a5594570c0e4f4c5b386670fda1fac8ee8ff70fc23cfc29794a7061a50dc86f889b15fa1b34a248b3a96cf0ab44cc4b1f88c22d9c79c946913fa18d464383850c0e1b8ca1885b5010a163458f4f3996ce27f44e784610c0e52944fd8f39137d3d6670486a505f20bba79cc68b28d63c4e8c78c1f92de0c344cd4b6796ce307c64386e309a6276260fcf1309a6307a789cb6708c2181ca524b6788c22d9c1c28c8728d218d43738ad98c0e50c42da85bd010a054c0a8858d15b1307e5b183e324f62ef25b3c4d316812d3617c86be968326ec5c289d6967f11541fa4b3b8d421a1424b91a8966f12543424b1d889e0fd2230c46109b313645744b158c8250ba26cc4d109b226a2589c17905a12ba626b89ce88c31184566c9fd1372133c4ec4acb8c6a51bc0a994ab28ae51242da85b707063d7a517c3df06e210b242fcfaf05951fc679f943688c3217c23086e305fa0b2c1668faf0b5e05ec3694467855a1fc2230c85f295611842928c870c6a1adc35882cb059a169410385b11f5e05e4342938b0869118642f86010c9e11842338ba726865242233c46110be29149ea85e50d16119c59b8a6115f22db45f0830d08c6517a233c46113f2217c230868b08ce18049a289bf08c22c5ca55885f0c02193c7ac83e306e6513c1fb838f1e25119e5228b3f159a2c545188b41061a463a230c85f08fe0b04300864f08ce28bc5728b1d16ae52845cf8b9d08c219047694a2f948a193c2968a2f13aa4d0c4dd83e308c249ec60f8f39294528be5928b1325962c8a233c85f0bca18049ea8b1702961a2c23384cf167628bc565830d15d1119e267846696970be4166446788ce48d258bc3051f5e4cd416582f91695119e52287b10f661f6c37a882508ce50dc5a68b1688cf28cc567846716a12d363d988250f621f6c1f1943724f62d3242fd4a510be1494a348635246e4dac1c18b1f8c6a4d941818309035a054c56c82cb23320be400e93e295b3081ca588f5e90bf2c7ca5293d5293251ac5ac8a3f16da2b6442f868b091e0c34a338b67101a052c29a94ad9f7e13a2a4ccb1f09a6136c5894b1fa94a0fec42f9499295a2e342658b1ea95b3d6426a8b369eb31a2c24784d5167e2b345968a310a6a0c347ac5499a932134c26d94ae90bf52aca33815102a6515c42f944f295a0074a58d2c327c552be59283e324f62c9aa56c38f1ebe16e2a27c49529594f8ea2b802d289e03349f1549989a65262a56c6a310be1a12a55c11f2953083c16854a795e20c3452b54a58dc60bf436054a3a7fa2e7aa50cb9f055a2922a4fd477293b01440c4549b89922e42a4cc4db1639519ea3394051f5e005c015838f0b7151fe320936ea6d751a4292863526d651242da53b585ba0c0a5a5d1c7017e069c93c4ae9948a204c3d98ae928fe2d2a574cae9276a28e41f18a48a38f0c248e383049697143c91a896c88cf0ab479a866508ce2d2aa3fc50f101a1f5440987b328fe48d44f64ae9901a1f543f087ed28fe4d0c5db8ae9292f0ab43325495871216e2852d0a5104d524623f82c114962d645d48b1f2922118c769549392de5246156899aa35318042c588ab0b6e46a493581ed0bbd523e3278ebea3bb1fb43f58ff71e7e1b6436f867323b952363f687eb1fee3cfc30c91db283d522ea14818724f2030c18492f721a9522632086990db1423e3f0908ea873124c3559438a90f11541f9533586120c1414d9334a90b1904156942ea907162c9ca543f83de50faa40c58b0b7151fe912864b0b124772a38c1c306794f569ea9470a8fb0a441ab547b855a0cf2a3cc48f1e8d51de0c2818901e202b2a3ac48f1e914cd699a824128e7005c015838ea8e351c4288850716ad51c65ac850b172d51bea338faf0b6d51b62c591e6a7a74f4c31286271479)) (q (ReplayFast.packedGroup 6 0x4dbc24785090a6a47ea553c46114431a9494782f90652440416582cd02a6014c51047f586721b0c5508a4101520544553830304622aa43fa8abb0a124ea255dc31515591fd63fa8bbf155a2f8409282ad058237723fac509171a14d43fa4aa9861a188c34487f7101a1f6c79f94330c822a92553c54d06260cac1518295154e2aa42848b8d175214d476a4aa9977e2ab45f08b67024a19046f34aa7861a188c344880d1e7e3184552cabb17c22f2c215c53525f902a629286c30c46471c1829101061250147d7944d017e069c189868d0d4208c400b82cb030e1ad435980a9085210ac808936b0cfa5122550caf3098a2b9a54cc4c514b1298e63089fa8d87055c910815710be1b0a52ec7c323f91fd63118ba90c82156a361cf3906724dd4295cb2d139d0ce619c8a5b0a560ce49df86e308c20bf442f945714820b2c166815702a205e40b981fb02f615341ac83550da60a9c14a83130c3e1fd43618bc3097e2e7252dc6e305fa43b2295c339277e1b8c23082fd10be2904166814b02ae05cc2a683550626296c9bd8aa50dba207c3d694790a562e3a52dcaaf17824dec92e4a41a3be04c40139404919f04944b047f586724efc371846105fa217c16582cd029607ec0bd817302f21b4c1aa8313119e1fd431d48cf8a5a233c40f87ad28f2526a467d03d1f962a9a3fac6e306b20a9c1aa83130a5a1fd4467881f0f5a51e4a2e48cfa07a3f2c55447f58a5a49ec32083df0dbe4774333881f08ba1f049fb842e8d8718ec9c185870c821fd436f91dd103e199c3e08ff708ba1b0a3fac6410b0e14bc5c588cf1542133c34c8b2b0db648dc40f87c11fee1b0e2cf861506e20f7c217455ba8663fe436f433988c22c8c19c8bd10ab61b0c5bd8ad914822a64560868b0fea2ec2520cb7b14c62fa2361d2ef0d860c345208a77170a29e2361cb0b14ba2b6a2adc46116460ce45bd8bd10a9a2b64586937b16ca156c36184c9179d1b0e33783e327b249c460e87b307ee0dac1b688250d0a4f9c97e86a11579156e2308b2306722dec5e886c3161a2d942ad8a5a96cb13245b44b0d89922f0256ccb0b15b62bec52ec3e324f62c32361c46117a21b0c2ad8a5d1619156e5e88339164611842ad8b0b15b62e1457d4ac1a7fa2b6254cc4d3137529761868a5c94b713249fe8bd494770c348789268944304bc86082f28ab7118419c8b7b1646156c283944f1442132452d4a21a4f60f8c2648a3a8ab72884a2785112822156c5b2869728cd0ce62308bd10672134c5d8433997a2118455f83391646267453184d30feb1a8c5268baf055a0c3429681c30c821fd433285e50d7e0be49668a9894c74d7c5318b99061a070c3458ac097a32f44852c4d313ad3d1e3f6881f0cca0cbc36f4bd188c22afc5908b2317a23d1c26989689e8f141c344944e97a325b4344830d139a143c3f08769038651ea3fac30d28721fd2127c5870cca091c127931728652c86269899495eb0f7c156830d0d121b2c3a8825b01161fa43fb87c50b3e184c1b8933515f92b063f0876928f52afea0986210c4e188c53c43399642052c591846106724dec55f8b0d17d22f4434b852b0f66209497e86dd285a2b0255fc33908c22c8c590814b26f62bd48528507219e513c335866f1e8e1ecc41292fd0db21b743208313251e2afa852d37b14c62f9c5e0830d055a070c3208697214a1b6257ac4c915e9158e045837107be4cd219ccb2102962c8c19c8563277229762648a5ca773433c2838a20a19f433c51093b914b619049e0881f0f5a48d452353c1a5fa1b7ca168a16a7731a5c29587b3104a4bf481e86d9062619049478a1a9443132452b45638992288219cc6891642052c59193d72782141c4f88507061a0ab42ad93b9178619042b181c30d322a8494783130dbe4b2419c53b98ab61a5ca3545638c821b6440f8823104e3fdc37a87712866199c118856327720ce2a35d41528cf0ab4186864123ba1b6433388270ac650e63b8947a8ab70ab4283852f0ab62f0c32086670fea1dc4a1c53c1861a1f84406881f1f7e513ca2f92fd28ce14ac7a38aa90cea4f04947546789922f12a2fc52d0a5e2f12a27c2ad061a1f843b49470a8730ab41869470a7af13242698ae2954b1a5c34c8aa4a19f14b48674ed58c820ab476a4b21a7ae1494a268305280a005c7d7846128721a948e380bf034e0b2c0c386b30d6a3dfc369842908564dac33e8b20a8732c8c88053d788c24f5c2928305280a0c240fb943927ce471c0d38187165e51341898231002e3ebc05f86a10d1a149416586b30d6a3dfc369842908564dac33e89b528934d1c992d325286550e659194050056009c24e54338b0e185a9b5d04707ad2c8e79c8157164648863518493165f4884a024b2382ae4dac182831306123824a0280171f5e1a0c34094330a3e118416582f9238e107c03980bf01a650a47ad848709fe1adc2ef83df0cfa2c8c590cb21097e2cba591d3d709a62c949d98b22a8674dd479c54318a3e055c8d085012852518279cc15706123ebc79c82cb28520be48e353d78c46504a7cbcf9725054dd60ab93751f5e4f4e17c82caa6eb4dd428f8157060a51347d791c7059602fca1481a70d6e418c27f8187083a0f6a9bac51f083e1b4a9b5c15722ea46841f594290aa9107e28f8157060a471ca1481a709fe107c0c353658a1e) (q (ReplayFast.packedGroup 6 0x52c0158ab3072614a49bf86cd0af509560548abf1606107c98382cd05fe02a40e4930705a2471c60f8303046207ec0db9097157e1b8435186b90bca09543a88a5109aa28ca3a8d24d0f7e1f54a198ed509aa15f63208a5284ab02a437086b90bca148c12a857d09aa2b3c5a88e45151515f65758a9b1c8a2ee212ac6e10d721794344924d0f7e1f243e187d50ee21d44a19857d04aa1bb418684d50c822b422bec64113ad107e5168a8901524d4c239852323721b8420f857d0af605442ab4a8994be3fe45448b30945b2b244b484d5098a28b2564c0a926a615cc20f8ac916672ccc598c4d5098a2cc2599cb9109962c92564cf13151313542628ac916663e1c5444f13939a2a1c2658ae31e262e4a543cac7164e3e1c5434ff9972a132c5944d75977613545a94b03957e02a423b9353269e158c2bc89d90a5230748e38b0315022b0c5879441061a4b32581c14b212e2acc5148a6b1506142424786411ff12ace3448ab30a12123c27487b3104a35d4588948915092ace5598b02a69f02a423b9353212e148c0e49307238e0b341688c1f02ea4d3c18180d5047e0bfc351935504220e1c21753538152148c9a985810af21b3460e91c702ae155c06a8455269e2c4c7c653538152148c0e49307238e0b440ab8175269e03542ab85770d9a45c4219534f865646241814a5f94aa131452f51278972449c259533987ba4e4c7bf52ef84624bba99ac1570a014c5e00e91f2a60f07240b991c688c311847a452ef87be186a947c0c1017e0caa2bec0a90a46471ca1481c90af94a1692e943307be08c4a06842ea4bb161c30a52558bd6303a910c50b144147ee2fb85f3136d466e24689daa31f142c4dd5101973e142c5b04a4194822bb22bec57d030d2ba61bc8ae88afb148c36984290af943c6320928520624dba84bc53f212d2fce1188a30951b52245464b3d97e6190481e845d08ee2cf494285f5219f1f049a74c8b94aa2e845de8641207a117423b8b290bea322c125503d8dca07442918580a02715e42c085450d9a4d547c64ff98296287434c831526de4c9440f82310f5a0c0c2748c1f1fbb14a42bc4fb997e62cf41568641250a1fbc3334bcf82ea1602559c30d28162acc5f98699179d3e1e1868f398d320c545e74f138bea0ab4320824b09c61992782d457060a501418482dd03ee516a76ac6411469158e05492fb0dc21a8c35c85232372158ca2b8b2d0af616043058545183a11ec214812d199212e408f82c90d0612549f1801d28b6088456042558d92142412a8b67160249a45584e45861a0ab418a92cd26a614a49cf4c8b89c6198a60fc1cf02e600cc16644ef8dca148c2774c1d82a250a25ead4ad10192f46294857a979f19041568a9097870bf41aa44e38c824774271948c977f1c1404a4b998efe1e5a5c7c6a10dc23f725b4c23128652d9634b8535092247ec36c4b2d8dc24962595c0c30aad2c8e0ab8305063e0c8457a4b0d862a206c98f4b0b862a318257ad4570152055ca028fbb003a035c1f5854125e12bce8de916495d30ddc58c4adb891e12445ca4ad9823e1eda560c47b08e6035a55ed2911e912aee18a8a20955b19847f54aa98d4e1a14553c5911c892a66a04802c815302a454c8ae8954b14d4552439180ae0e440158210948319045204aa58ffe1ff43d68f3f27de13a2551c50f13992a8602b8fa4953313740544a978be6275a53ed0131f5d29c68c2917e94b30a7c2ee40a9815229644fe4a198ac62862536c4950b224fd252cc4d314b1298e24a91e89433476418e82f71c122864355945494c319045de4a5981522762520c5f3049528fea03824f06051c0e3b98702849f17942f38a7d1f721772125c6310d12092c3f0880d271e1fb43ea8665048a50ca125c24f0fda1f047fb924d049650ca518d379286523760f387c784fa322a3dbc2ff05991b0e17f82ca88c3466c2cf43e18f8e409a19cd2550fd50aa618a833484b70c5432093c6815302a419c846113e902a6054833913f102a612d80a90d86188c344833914b60aa45308a3f1e2627ea154d3d50d461a2460f82a905f20b2c0fd938f0bca1afa154cc1f094a0aa44fd86230d12463c4df42a9a7aa188c3448af911be23745b68aad15762e5c18693070d3240cc1f08a3b1ec203a40dc82a90a7b02e43db853c9433501c177425b81521b0c31186890672296c60f825b14c2288c5388a4b0c82142440684d51e7e1f54518936f286e2864536885f85f21fd63028f8484b727ec4f485250fea0be416581fb04b614244e747f58fea14243208ae7152e0ab4a1247f58c461a244cd8a63062a261a12dc6890c46266c57a8641252502a612d80a90dc6118417e885f059a05ec277c63b0da5096e29286c3015215349df86e306720bf442f8a4105960b340a581fb02e60d641aa82a706261fd4364825b0a122e3499c8a9684b72984277825b17c11fd631187f514422a8c5e586990c821b6c40f87c1249a17947c34a218d2e124429a91fb0db91fd65df84c5172d158e0138f0484b719042c38623103e208c3e0874d1fee1bd42cf825b0c2a158c33344ef977e50845f040a98d860ce423084ef144202a2277ca99149502a619c86c301522a84311868927aa0c3440687d51e7e35d43d98aa518c213bc55d40a98d860ce45508aa701521fd40a58a611496286452c8a710c82) (ReplayFast.packedGroup 6 0x78c803539387563c52611cc230d5d4e3e09c813718f54e0e33f82f2a66b4b5c0fd823104e54cce1538352a6170c3c98553238a424cca668c69519a1478614191e082ab147c0aa48c3814e230a596c52116594976311925ca5ff147c99a52d78c4650ca941c6e525ad460e31c932291a3188c94140df81be23428b8c51123051f961a087e49ff3146c7fc47a98a3e1ea28b3c63722e110c608592fe885f064c8b3437d88621b44217403f807e0ecc1ae859909420df2803c5c7200e105a9bdc0491fa14de634493e0a6eb1a243f0536b857a0aec06b53578a161bb29a9c0551f6604829a7c04700e10e3e02a838e8ed71dac357532183a60d5a5c3d321182218ac5c353218c4218945c44fcb8a5a3f2a7b6c08501063db298bc083011210d2983c12909714bc609482f2a50b0b8434240ad81de02b2926c5bd0b6e16341c752038bae1a128eec1d122c9473624784a2a37f1aa42ef51718b1e08142db5115821e0622878c0c1266d434e0168153060942260a98116966f1aac59b501b82e6404e18281a7238d3ee60c58187023a3ee25acc4dd16b13fe629f91cc8ff31a9c3fc4fb9810a00b27cdc085010e0c227c3cf87175614445b14f878a1e14545bc4f6d81760314a224b6981122da27a3c153023a0622789d0d309fe11442aa4f0581fa07720aac11d02aa062276ac6810bbd1ea60aa87a89c8b124c9444d75809601ca645c313214132160d5812e983f0b841824bf380ae16d25ebc49509652f561868a90972f0d041824b8b9f7e465a5b4c36500592d4e3098234967b0dac1f84b3b85e60bbc0d8812e966b4a24598cacb16752cae05f8b2a96470a7c1144b0f834a0772585c3ed08592c0e80d82ec910b147c24d8155110a521c28048858a3e221427e83f302aa3e6a57ecf5f023a0b3257bc1130d092bd61d783c919512bbe2db858d0b1e0b44571c11d00590146028908895b300d41004ad380b2213a568c2a104512a0676e85651c8509565c58a80849f093c12a4acb8d561fe2564ce4b195e04f46f94a8d841609e2544c0a724a52a065c68535172d29f62698aca94d714bc29689da9483148c8dc4a3f821e1a12516c1a90aa9230e29291589017202c4db48858a3e13ea323c4630c8d1f2604d81868f53126c27e46478c5646fa2bed32125cd13a618f911489c7148c8be441f94fa0b2a12aca8915dd093e26b824e8383004400f8063072a0f5a0dcd1a125e212641f9409d813a286404e81b90152148c37281d10af6160429480a903a211dc23d86e523f632141ab9203060506e60548523013a1b940e8858108ee06e40e08a5b1ae907060548523013a1b940e8857b0372425c2c08abf183a14a423b847308f6117452d841f1916052c59e87c9091e142432084e923ba1ecc33188250bea2a320dcc0a90a461b940e8857b183a16042398b230aad027655f825509c606e452884d7013906e62718abf0f5202a42ac83fb09ae2ee457585f3055a0c3446188c509be4114a178805100e191c32486f50ee23cd4a3d81c103723db2271c255157e02a43d484e309ae294c2be85f30d1e161c2918a8b08ee41147aa8f5321421ffc0fd837106263fdc94282d089c7135c4eb85f3290a28745728a410c82138c44d93568f53095455f809c8ac7135c516424f899a2b8a04ed4570152148c5438a1d0f522a0451488851506295452f86410d56135451b8477049e496480985790d9a027460e854526aa035c216832706e228fc5f98302849f1aac50e80a9150e29ac284848f150219042c3888528ae1a240e781c9159214a42a2918d083e0c9c0a583030ac613a4704824f0f5a3d1a564c0a908ee148c2bb86cd09762b240a5817524460f7c7c64ac9860a3ebc16f82ca8f5328740548a870d12148c5648bbb18222c3c5f8830d09aa1314247850916a62f5c40986cb08ee1aac3d44ac981522a1c5648acf13b22b443e48a1d01522a1c344864115a606dc56c845d1f72142457e4ad9861a1aac50e80a9150e1a24291901313e615e404e8529183a15142b1814b083d2b4e156830d0d120cf43b487e10a1227ca568c4d515a52b3e7fc84d5098a2cd250ec0a902ae28741828fbb1f5e11cc1948f0505950fa61f48f8c959302a454389d9142202a423b8a1d150e1a2432089a5061a27cc2848c61101a0c4c3ea8b6906052ace5de84c517b12a262628af6943b055c1828a1d064e2bd23d4c7a90ee251ec0db814524b215e425186cd0a8a0dc49aa842c950f1b847eb43e9a2e20fa47c94255950e09545458a8909ae2942545c4d709be28aa544ca8704aa2afc054852308ee4d3c2bc8581183a1b348e384d71512294a543c25515162a1c54bc4d709be2c92545c0a904aa2afc2918477269e15e492c8529183a1b348e38a8b09ae2bac54d8bb9062a17cc37b4a8b89ae11dc5458a9d151317cc3478a88951711dc3498a971513161c7aa8f5303f60dc4168817903bd2a1e26f84d7150d291e26b84cd148d28b62668b90943b02a4a1481c90af11d4679f936e8ac7123c2848bd4883f0c14a0293170611095655f8b03083e09542b189d90ea22a045148a83143a43c451b4751957e2c0c20f82550ac6276405490970d121d445f88ac318222c3c2848b0a8f9313545aa4751957e2c0c20f82550ac60bfc55f8b03083e09542b189d901522b6484b852305960b347d7821102f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d260c6865f01da10f43a4839b203e1e64858846d07f61564a438da3005233640cc819719ce335c173812c8e9306341ad835d290e3e4c674851d083613dc66c8199031e065c6738cdb19ae0a7c1a382e7065517fe972921886c700cc672424786ba33a4005835b0afe33cc141865f01da10f403087190e2e41f43cf87650e920fec23682470c9a16fc2e38cdf22a233748f2922d19c1091e288836106ba0d8c00680ed087a018460a862508221e343c887d50fee186c12387c68aff1d748f0875d0b820ebc141865f01da10f40308c15056a0c343e7839b0f06407c3e887b90f3217ec2ff857f28e242c4236851126f2203440f87d5230e409418b85331fb11f3e32f828301da1d7415a830d0b820ebc21e806100161f3c1cf8783203e1f443dc8799204a17fca3890b108da0c5c29985111ead1f3e005865f050603b43ae82b5061a17041d7843d00c230543e787990fc64094858846d28e214442988697062e40ca3e7c35d19d20034003865f050603b43ae82b5048617041d786fd0e7a1f3c03482170bf6308466f85970096430466e82451c1233823aec5c1075e197c076843d0eae1d7480f879f23c60e7c858846d06b60d8429783fb19da5436a438cf0aa1706c40968015075a0ed41d98cef18423dec6794033831a542c66d90e3022204cc66c819919ce0d049478032aa17063c8a98cd8a1bb1b5c67850d783ca435a3acd0dd0662064c3ac55098c0618dc2f0409b8136062a566c4d91599541e16582cd2a0b014c090550389ae13745d14d5d9b8a15746e34c7198e205046dd4a738282051c0a48d5c9497292c5394deb9bd6329a6d5d5031b561014677550388120ff46765501850241daa7fc43d0aca0eb423654fd80ae0e52a7dd22d245609daa7cc309035a0c0aa7bc50f0a26241aa63d4c7038606f448054c7933606ec485534f8aa6493c06b529381f64d3a8d4c3b1074a33025aec0f900e9204e28b851916b905ae409873102d5139e1f186252352139a767c2f91f09324e3449292990318e47ad4c618c5a3182626c5e5076e3132615c6a5018e02ec041808705f20b1464986ba98531714666416782ce531a613cc291902309c1228c2a990309241268c809d0f3a1c2e28ece8b3333742cc8ce8a83f407c1cd50a38f0a507a649c6cd04e931fe40790a3254d30a66148c7f04a2324a8ccc6352331470e31a85b4886710dc219837107be470aa7ad4f129e708f418154f1805a057418254ef84ee03cc05554ed8622144c3f054eba1760d627c4c4f71f1153a611d8302a9cf055c9d854e583a215eaa71c27f042d10962129172a5b303849e0840125b14906314858524813e5e3118f968ed71a4c3b54ba589ba2e929dcc12d004e08ba020c041277140c68e5903125d9538674a8df305b23b82a1cc63f287249ba3e2c2a70f89537e51f802ca9bb08f418454db861a0cd2a6cc63704164baaa6bc6370b6d50a6565802c967b06bca14475589262cf20fec0e504fa079401a824505661d540fe54af81ca1984a5740ad8a36148c0af4045808a02b2a6ac04f2379534e2488fc2a9a3190430b54cf88b240d2a66c73b0e6e07f2a65c6350b7912262f386450d2a1222a64c68105dd4bd622592f4a83f064c075871890371884a6487db0c2a507c336881aa993208c3fb866b0db53c9e2bb80ff0af53c6e34585170fc13a967508ea51e36171c7934ea1a9923a842e08ea6a99317142e18f1ca98f33ac6bf81651aed53166748cdf19d6112c0f1835d074e401aa61c3a706ba079c22590069847530c5028a110bce282a334cc230cd1530ea618a030bda27faa61c5e90be628223acc1c50e6a1d62967c149259d315e0a4813f18ad4aa622a84f7255130ce09f8c32a98307cc2e88228a97f13840af4db7832636daa5ec6d3084652ee0808482a97302fc0698482a96f113ca1e54b58e260c0aa59c1b3026552c603f807d1a1152be13e82b6a95b01bc2c047798ef21c32587c0f7161d529e37085809ecf06cc7b354a58b1618042db54a383e60a6411354a18216411c09652d5a5aa0124a4dc0c11efd510ea2181a5030932160888c84a93303dc0ee5491a182523617b80530599522e004839b28f7002c0068fa6a2230eb488854718c5a189c326546fa892140427e85b928d70d94a435467821604c2a2ec2a10459516e0d88132a74b15049d284faa8af13a4181871306a5515637090dea89f1a8c35f544d8b22177aa24c68309fa14041b69486a88b11541f853a7861e4e9a539ca5509a629ca525c4dd09ae292a52fca4714bd510632090cf25d9499e32291d328261f0418987ed24cd4cce99991caa8730ff4331533386264ccaa19c31304260bba18cc1a106323fb2a16c6a72843125c25c5413a63e40c48fe541185ee0b3299ac2f705953fb6076843f1fd91f162c387c50fb64cd42ce4c8b8c82322c1ab82a7285d4d469a88614a81b3e4c259540b80ae2da291fc689247d501e4d989b50c7e26da9fec065060a044401653f78b8e170c77a53ef847602a2805c1a3010a03fc80550b181da42c29f1c17902bd41de02d9076a7c3112495953d7887a12ac95953c7810e0a6406b53c188860d841cc53bf82224c0a1a3c3470da543f60cf90fca7730d741d384a106f539260728068912f3fec10e4889912e0c544444cad9be2392465653a99dc6171c76d539f8896) (ReplayFast.packedGroup 6 0xa2467a95011f1e33c42568ceaaa0309f4a808ce2aa2f528c298921ea55f0edc2e292aea5771154678521f99ae3f7e00995169ee70ec43f147b98026336c07583a307a233a4a62804329fe197c67187b9199304fc66b47b98a624aea021c04306ba03ac21e80610f321e7c80f93d725660e6c66b84a5094e16fc678922d0366338403f81e50512003c38c81052a2604d229dc3610735004e6758109002633cc7cd80630f7233bc0378ce906ba339485e8f810b32005c00a90c519ae12ac6648f7304522b441498cf50a76338a7b9c225290242dc25d89de99933e0400b801319e61ee4677806f217a166408494a3257608aca408daa8bfb1b5c673446b85b23fbc3a0878509564a7a084ccdf01ee042467a846b19c642ec7bf8cdd00965312084ccdf0212338c235cceb002633cc3dc8cef00de33a41ae83b30b8a09fc07b8f7f217a00bc66e859903c617f2084c29701ee3f64162401399d6004c67a951b0212112421e8cf119de0f4c7bb410981ee3dcc674846b19be487c66492b302121e0c66b8ffb1fbe0b54a8c453b8cba14eaa8cc8a52a31546e672930119c5546685e8cdcaa2f04fc66d533b8cbe4ceaa8ac271048a2592a89c1910326544666b82e719cd543e09e8cd6aa1b0b9c57b8134aa0303f466d80f9027a3082a60c13d025a335aa5bc4a5095a41f28aec19f0336065466b8cd922ba336a82ac43f20a9521e03b8ceaa8e3018c07c80d6a77f45949df540383260a043dd428780fe0a1c812509d84fe0a14671909d19c14f3667282e319bd47b683591eca7730674972cce5256f0b8c66b4077a42e03ac030843b0102018c95b8ce3243e01dc3cc9025032606540c78ce719e23364a7f80850cbe33d48ab8f8ea56f4adc67891551abe33a407c80eb08763dfc00a91110f32407c9e093d7094a335c0d9812ea56f45546af80eb087615842348799203e129c9e0529b8cae33d203bd01f2782129403b8191031e335c6428cd880ef487c0308081087603ac3dd879506c2407c1cd85bf01d610ec88894ff1abe197c1e8807721b233d290fc27b04fa09fc1418ce119be530467a5217874a33a402583a300e53e4e0f1827f087a018407680c308b2115c6788ced01023e4c66d81950ac24adc3dd85c50f2a33cc90b83a51ee633a290bc43d08d23dcc6af4f93810210f403083ad1f261e0c80f8ffb204a08540cf819b05aa335c8ae8cd8a3c30e6c2e28cf2a1af0eb40308ce301da00d403486f90ef6400c86b8cdf04fe078c3e7821519ea0b5422c845719e233b490b93c1033e066c2528cd723be336286bc3ad19c603b401a80690e021e7c37f875b0df21dec21c90d70b7e454467a845908ae33c46768081278212942568cd7277232141738cd919ce0664a80515199c603b4141865f245a0ad41228ce0a1af10e4076907f19da115c67a865f048f091c23650b5875a00d43f150b1867e339283ec13519ad40560f682d09b57338466e8ce304e209144b8410988d6337c13f80f700c23dcc674835d217a3e0403a8cdd005e0f4c0f18cef087a03b49eb81090efa1e0c66c87371ff6085416c8ce721ae0c04670446b802633d415085d10452005c7c040138c7a004c66b8dab08d6338a6d5d15519d2112c66492b30f063fec85d8cdd1b560a4c7f54dab99be0a342e381e3043a339416c83492236339a235c0f71efe03dc7b98ce91992112c00c807507460f4c9598cef203e197c076879908d611b41fd8dab0aba5432009c0f7002633bc278c3d300e9004e67a80f71ee606942788ce321763e0466e80131f4e03547f5d0511fb30d246724fa7a1325312278ccf50896332407b8f7319d20d741d68399203e1e6422e81a50cbe03b4858846d1b5615642ae81d719e211542a98da309e206227c9d3c1199312942558cd7034a42d23f1c0e700d11ee62f280f708ba1ee41ea80748f73012c7c0478781da19842364715848a0ad22fdc75d19be07b407687870f2a1f8c80f87b9089601841d8846d048e16fc916921d19c20a7c90f8ce7033a335c115853185c63392123c3b10896202483f839f048e33b4298874919e114ee2e08ce90b320ea48f193cd0bf50c5e16e8ce4842703ec10983a30e29084e10980e9217a336a109d01519e61974146844b0b8e3d5c3ab80fb00c60a9ca4582b7031a0c5c673853b199233c4803845106c247cc1098cec8ebb171c22580ed0cbe1f3c61090bd19b653fc1d68799203e0e6c1cf835b06c2091c2538ced19e211543ae83f29eaf171c225901f0e7a0e6c60ac00d082d1f3e076828d0bff0ec497a421399c6338414282131842039497a83ab19d20a9620a94b68427113c6718ce1050a079c2e382170e7a1d5c3a0863d0426022403180fb202a33cc32e85ff19ce0a9440a86d701ae336c0d48cf08bff1e142e3844b0bfe33c425383b3073d17fe22781b50f9e17fc66d818f0eba336427b83f48bff1e142b783b30bfd1f3e13e81e70b8a085c3a08785036a01fc32e857f08964a6c3e78cef19da03a42288cdb0ade17fc1d183a909021054674453b84fe170c66482170e821e142268c150a760e7c6754cc98cba09fc0f0800d03ce338414d824104860ad43ab901f23c633aa60ac65d0b861f3c03f807d0fa333841808cd88f9f09fc02f8fa71fd607840f38243280633823b2cd6719c91d760db8191031e335c66c8cc9277d)) (q (ReplayFast.packedGroup 6 0x40ac3918239029e184c63f40b999d602e466f872105363084672811119b2044c007802705c6049c115429b8066030489240b98fa2017c39080af0066044466c807d001e005438b875b1ff602e4673829b1842004c66d88150cba197c6798f7b19dd0a6e057805f0222336403e800f204a33ac1da8f5681730a6c059cce103ce105c67540af806603040888cd9001e006c01080af0336063c0cc8cf119b6339c7c78013053e33d46108cdf19d60ed497a4033806633aa038c4e107f100ce05c8cf50042006c083803301ae036418b8ce70166337c0888cd9001e171c225872519b6063c038472581b2004c70783ad25ea308205cc0330ca901c603e8f9f29160b54a85403380660c5c67380b319be044466c811302121c946778cf508a2113c6758cf10a0633b42e384e500e2308407280e319c6336c1da911b167211d48a4407199b20424677844f19da114467884e519ea004c66d80e919c601c48a085dc80e3337c3c48cea80670c5c673807119ca0b7c0194071887202cc66f805f0222336403e800f002a02e438b90250e4e3fec80f8f0d19ea3e742278ceb19de171c60a843901860e6c40480709f3b044466c807d001e10e40598cdf00be02e43938f0d19ea409480f80c3020a005467692a719e211446758cef0b8e0d8483f839b00e330841d180709e1b041422c845719e24a9c6764c7f89c20fe467647258036008408380d90212035c2298cee862f04448d140b38a6202ca093c65919ea112c2df807d020e04cc35386850b9a33cc1db83630ddd02ce0138226801f003c13d8027044e003c0598cf5051e0c5a05bcc7f024d02ce007827b020a009c059845308b2115c6778ceb19e233b405b822f05aa0eb43928cd7095a43f463fcf9d27811c96013800f04f602dc117811105ce0c1205bc0b319d6115c676836108b233c42298cef001e02dc08285bf0ba233cc1d7839b0efa1c8c9538659022a3362059c27b001e009c05982290cb3175490140b3805209ec08281070226126c08a849719ae0fe466c8ced0cb216fc6758c7f0aae33c2007c27b19be0a3467a800f0ca902c624d8556801f337c1468cf508ae33b4675836108b233c400d909d19de0a14670827f19c60a2c67380b7016602c4082830119b2139495387250e52407c3c58e0b19d23c3466e81e3001e00d46109155242e478284ec28d19ea041c229909c8ecb067c0cd81a119ae33643b28ce6a43f041c09751d5825e335a82ac19520a943763048c2319e540569ff94088fa3112c675471b85224052324c5bf0e35010e67583a30c9216fc2e38cdf245633740218645102d1926675835d087a0e8c084839b203e1e6440b865b19e6192436b90dd0de2339c03f87d0a28733a4675835d087a018404483a30212041c22a914319ea475466d920900c603e4a3890990e260a5466f8ce119ce171c0c9941f050d482622e83d6a3ab117400983d6a287115422e8107052e51c41eb4feb9fd6336a8a0c3d3020201d281bc297206d446e66f85bf19ca3dc49048291048633843fd94c30c2633a4887c2a519d9087610e81a1032a339c66d90b12235419e8628ce4843b0ec4084844b00c20a2403f87bb0df2087488785c719be48ac833510f80fe0a24225810907621bba10ec06102121c5c7fd87190f0a0ec408385bf1012546c1cf800d19ae129409982d5043a4f3286ec10900c2004c8aa8cdb19d20654811c3a5204508de14982c30486115417d8ced20fe1df481590dd19c20a243098236a1bb1154676907f0f0a1c041d8810904ba419e8a08cdc96a733840f0881185122d4a17dc5bf1022337c14992d1058a0b0ca7d86370c120bec67248118b7e171c8ea8cf48e37171c9168cde843703ec03a41ab820e09ec141947119c5042607380eb0e35041e675810719be042466b81b119ce0a2c10d8cef034a336c07581ab18420ec421e91d10b8e33d406980d120cd06ae0d590dc83670e9488741ab843633bc21e810919ae06ac66c807d031a041c66f805f034a336c07581b119ce0a2c812901f036633c406980d10746129c1cf92190b7e4a6a084c21b19de10f40838cdf095604fc66d81090346069c6108cd919ce039c408421baa3a30840098cdb1992086c671951d1842487c8a18cf3020e337c0d890bb19ce337414581e32a3e085a90fc7410f0a4c148a18cf32a3a30840838cdf07460f3c6758ce90b8a4a7c25384ab243e33c210dd14319e65474610801319b6041c66f818d04fe03a498283a3079e33ac67485c506ba522c10d84490e8233c43c281b3073a12ac66b5305aa3a4374610521f8366335a8a1d51d18420f4c86ec0bf00e9405612e9142843702dc0838cdf0b8a112410d8cf1036606d466b82d919cd1c8607480e50e37336c0098c20820f041c2989014820f487c0834317862e339a083c10719ea437461042bf876a33aa083ccd701a21c6c11382d519d6487c610813d19b633940d181a9034e041c6788ce7057e43f238dc0bf002e3dfca90950f18410afe38d872120561e14a9181e103da07cc66e8ce1260a090c12282bf19c5548e11485bf0ba233ac6798449076e546aa90ccdb034e068c0f9830aaa3f1714675551d8e1605240d28cdaa1bb547409e8cd70362339c0d990dcaa3b336c0d38ce703524372a8dc4ad073d40560689015044d546612e82c2aa0307cc6708023003a) (ReplayFast.packedGroup 6 0x337c6708ce70ada1d04235878519ae44341ce40138016084c2df8ceb035633d40218cf31f36018c083843d075e198438c82a101ae115c03b8ced0f320d84a0f400b842606ac67a859919be175c2ea804319e603e467180fb19de198467583af087a16fc0098cdb020e002c66b87610f0e1e643ce901f0eb60e7c40a84a52a1a339a005c59919be010c67980f919c603ec677866119d60ebc21e80d9042616fc030801319b6018c00781910ac21e1c3cc879d0f2a407c3ad839b0e4a0e7c40a800b06c233a467387bb19da012ca808b688ac3084c0d58cf50b32337c2ea80fb19de03e467180d9018616fc675804319e6004c66d81070ab215846788aad04fa0a046708ce7294646547228554955b06441d7843d00c22ab43bd87bb00160e6a556c6610ea6070c15b459999d6010c5568cf2842733ac0218cf30426337c2cc8aad81f203ec6718cef0ec21d722cccceb008633cc1098cdf0b8a06ac67a8f9b0026336c03181070b321c64671829b052e3e7467780d719da10f41d7845906c233c41cd8f6f102d1c6666f81ab19ea3e6c03181070e32035c22980af19dd1c660218cf319d617140d58cf50026336c14e82a319c2339c2b68fa310291666675804319e6084c66f85c5035633d47cd8063001e041c1448ce30cc233bc229806f01ae33a414e82a307523384673856d0e8211ac3c28cd7221a4a7a144cceb035633d40218cf31f36004c66d8063020e0a6c14b8f9d19de035c6768109087a0ebc22c836119e20e6c2b0901f0f3211a46af828780963dfa109c1ab19ea004c66d82a128ba48b4568921d2a26338400b8cdd1efe01fc6758061008633cc06c80f901f6338c677827d048a10f455641ab808633cc0d585c119d506ae0d58cef00de0a1c10994c519b9084e0d58cef19d6112c0218cf300de33a41d4835d07361e0c7fd828719be03ec1098ce3051215b4670428985225462143c28710ca33ac225804319e606ac677806f19d20ea41ae839b0f0a03ec030801319b648b46708289182a544c38c872119c60a4c91582290b32459c1614c15a45a338496892bd19c609c466e824512e50a1e675844b008633cc0d58cef00de33a41d4835d0736407c030863d1f36004c66d8063001e041c2ee8c15009207b401685910bb2343c3548cd71fca528c7f3819119c633846738721050d305631e80430bba06ac677806f2902545c2ccc04319e606ac677806f0b323374675844b19d20ea41ae839b0efa40ac07d8f9b020e33846d581e521320a4c2278ced0586090c40841ab99922194675804319e60ebc32d8109089601847cd801319b653fc3cc879f203e0e6c1cf8361094a129c2558ced19e2335c60a845503561c62664cceb008633cc2bf8ce301f20ebc32d8109089618f47cd801319b6041c2ee909929fe1e6480f839b073e0d8425392bb19d91d7613f843d075e17143c38799203e1cf488340438026336c664804319de086e1e9821a8087041c3ae8ce322aa03e47cd8f9f1f3a010c67a8cf108aa450c7d38f7519b93e7e0098cdb290e33b2021c75d19c63e6c0838f9d19ea1d74671915519d203e40098cdb008601d27cec457052e51c27c9c00f243d305666d8107032a063c6788cd908aa4efc27b854e8ebb33ac3ae8ce90f73012c87f47618026159466d475d86ba0e9421e8ce50026336c0078107025e04b47fa84a505aa339c1cc87810ec245aa392c43d074a43d203bc01319b610f422b845919da33c403b92170ac21e1c67940af99d6030c66f80af19ba3e4c67a87cf0afe308467987b900e902be13f8061021210e43ae8cf508ae11646768cf101020d841d680af204a407c2538398815f003c0838195033e336c66b80130e4a30849e087830f0a3fec3808c15015d3e4e15380d5020e3e4c86b8c208f8f33d422c8cf103c20184084843903da07cc66e8ce1048a1f1c7c7d15d1f13067c0d095109ef7041c84c92d101fa336c7abcce505c6543a786c03501b201a260ac2d502592ce695e82e30e1513c601a82830e424bd40348cdf0df2019c3a181070506479497a8ce1278e337a15fccf309e203ec6108b3919c60afc67244f199e6339459c8ce309e2308415fc7890e42114c60a82bf19c21be47868cdf0542418215fc0131842003c15f80690e1600bc01b803521c633a466e82e5079a16c48854f0d801e400c2b68fef0b7e0b548718cd705b231fe87d8ce6982b004c61080ff08a6021c14e90c30e152ce667991411842339498087898292336a2fec2e70bf91c96007810722191c8e7ec8cda8c9330843908ce3001e041c14b8293052233d466f8ce10b8615b43a0878519d60edc90c84a5025e1c2a18bc10701b204246778f9b0e42338c81b8cf501ae33ac227831706c233b2223c361088e1dec1cd85c719be16fc9e084a500c21d0c040864919c2184c3918ce3052608a40f082388e47003c08387210f7606748ea464986c2111c3bd864907350c5e1db91e28537040481b412788aa3e22007c00f19ae049c7ef8c208457171c0044127801e1c2a004c00928f60e82089d10519e102e683f8cec806700cc66b40af815e01a2059ce49015f001410a40339fbe1c2c610400f8066003c67a829d02220a8c185400f801e1cec01980b919c60a4c66f82910165003e0888cd9006602e4671829119c20a4c66f81e7015e035400781050052))) (q (q (ReplayFast.packedGroup 6 0x33d405c8cf30cba002c6108067001e07b4084940b19d20f0c4db410980163084001829919c20a8467a8ced0c2633ac1db89b4817333ac084910f00060a6467082a119ea184c08480b901aa004c0058c210356337407184f0835716c495e8b4b0c1904260058c2119d20eac05c80030532338400982a702124af4a8a8cdc8213002c6108ce9075600dc00182a119ea112c14c8ce100fe0a7c673827b00261c840058c21277241da05cc003054233d4225829901aa031c03380130e42002c61085bf0ba6088405c8ced03fe33a401b835d075642aa05cccf519c20a9c0058c210c2626d41d58ce901723374138824512e902e600791ec8007019c083800319de40346768ceb000633bc0338107017233c42288f9b01ad02e60058c21076a110c040800319de019c00987210016308405c82bf19ea0a0c7c786ef20ee16fc01a921d19b902e6009800b1842041c7cd80d708a633d42e082830eca3cb2001c0670026002c6108107017233cc7cd83c901ae0424675857f19ea1f1c22c8457045e33c467682d51f124b9425680b72782000c3c287011ee504266798ceb0b7e10e40058c210792004c3308721020e15fc67a845908ae33c4676907f0f06407c3ad87990f0e205c2ac8cdb03ba0cb4a5782b919c2090c70440b9802633ac05c85bf0ba233d4141865f02121c840058c211ee600bc0038037006a20246748cdd0f0616c40f6875b0422090c15a41098cbe10f40058c2107621c8437c87010ef61e7c12340b999d6004c153800b1842041c90e8cdd006a3dcc37f875b22a208a43e3928c808709f438a401399c6004c00582971841004e17d804319e6004c05c8ceb001630840d58ced03fe33a41d58ceb008633cc05c8013035633b40ff8ce906ba0afc0848cf483ff0f3463b41ab99d6010c00982bf19ea112c0d5836101c60e6c3be902b058a0b04148824319c2079c40841098896401c9cf81e719ba1c6c67040e380160ed46104013817233ac0d5810719de042467680e319c2021c389909919be07fc0328cd700163084009881d051608da009c191033a004a071c0e305350c5e16a836319ad0a6e0848ced19d633bc14d82fba09e337a14dc2310356002c610907f0efa40ac0f390b319ea0c0c40882952001042667780b9021207fc162821d852a0c0a109c2d505b241f20ffc107258e1c4a084c0b9020e022484c8cdf19d6042467a80e320f23382071c23119ca0cfc18140b999d603540ff82c5087206ac021800b1842084c66f8fd919b6038c10e8cef021233d422c8457017233c4676901f0102485411bd0b119cd04261468108843b002c6108fd919b6038c21c80d5019e032402d800f020e0afc85c844f213a33d46788ced032a0204812901f2436203c25291d48213002c61081090bfd02e60058c21057e115c05c8cee8427424c36880d5043a084c7f5421da9463f9413b421380163d5c61041ff835633ac0058c2103fe33bc10991212166115c676907f0f0a1c047b9803519ba09ac11b4213887233ac0058c21035607fc677810907621ba496d80d519ea105c66f821319da1154678821d19c24aac1628237a2623392109c43919d606ac0058c2103fe33bc1d8810925b61ba467a841719be010c67983df046e116a0ffc043035610e406a80cf019233cc0058c21020e0afc89790b9089e33d41618cf119da07fc01b803519d233741e685b104d6473c30841ff848644bc1098cdf03fe337438d8ce10c261fea0ffd2b118ca07fa109c361225e002c610821307421df4815829b0bfa335c09e87228537412ca518b528427003c083821283ff0d8412192b103c64e7c39d81ff074640ac2cb86111022473c1308ce08027004c673429782921c8a0d5c1ab19be16fc67585c70c9e33d20d5c5bf052648ac91692d1035633bc89782c304ee18dc7ea90dc835716fc0218cf3245a33843278cf519d6002c610821d05f633c2021c00b1842003c0838f9b008616fc0d58cdf1ef648ac14b8cdd006a33ac2e083b719ea01a422b84590df233b4678877b2782084e67284ad256e52da0d5d51f0087010c0058c2100ca1c2a021c0430bca06ac2ee81ab008633d47cd800b1842003c083909919d6084c677845119e20a6c096870a8537002c61085fd0e15084e0058c21076e3e6c0078109042633747f281ed0d5247b46748725006e1e1438087e283573e6c0058c210356337c7bd922b19ba0a5c1098cea852f002c610800f01c60a26385906719b507d60fa82288427002c61083b7006a10e4007810722da01a467686f908aa1dec678839f2a364b94a5b41ab808633d47cd800b1842041c14681ab01ae1924675844b042506ae146800b1842035421c81ab19d6084e1db91d08357002c610800f020e1c2c18b87831ff6440c09640439f36002c610810705360a5c67780d7021210e422b845919d633b4678907f01021e0c80f8ffb035645b401a8cdd2456010c66f41ab820e3e6c14d8cef0016308422b8ced19d641fc3c287010f063fec80f808108b233c421c83c902120a5c0218cdf0bae1f8c0058c21001e00dc01a8ce919ba01de0f691ec8087002c610800f020e48549578ce705aa53041958013868a336a005c2130b7e002c009828919c5004e00582130b7e33ac0d58cf5008633cc7cd8063001e041c0098cef08a601bc06b8ce905420a7415183a906ba) (ReplayFast.packedGroup 6 0xcf2404c63d0af91e260df87888ff713d425c43a18c560e823f7c58b257e42442ec47e3844607e23ebc6e50a46444c8d247d198aa1aba3e7c6a726e51f1e32290a08f3b1a1c98d478b8a4653922f5c453006d17262c285eb0b911e2697e92c9274d1dee79384830aed1de63bc8c0f0c9630423bcc6410c8a30323b9ce4d1bea04f465847658a3a18d41f6838308691d8622984868077078c128803b29991d6e581812c8ea71a8c3aa86848e9318a432090cf11a11d1619c866284571914115474389be1ca626684d7163514ae53e852a845f142c11747238b164fd2390c4b90216449a38dc157280907d617882f3053e07d238cce331ba204f46444715a9460c0c184829f035a0caa387c2fd05951c2e1f18abd0c291c062c2831686f700f41bd877901211bfe32087d68df33f8436f46ef8a2a40ca374c6e3178519361c294ca8c930c441878a228ba317442fd89c08c87005c01381208bff030488f45fd804e00aca399199072517ee91385d106e626c22fbc11f023a2a9a2ebc055221517465a792268b3310dc28e83f906f915fe32092d687e3113c1f8456d888a47da2b0c187009a0612298c3791e9d13ce087937089e3151425d44eba3d22a62256d1910416049a248c10d02bd11ae02693a0889b04340d1815e815703c402680aa888f126c24c8f5e887310e42f385ef136110e64d985f513fd105e2f58a02800b001460184170bee17c46004417980630242cb8c0324a90f9e013801504210f96024807287431194331439d86da0fda1cdc623247d0d8e4f7858713d50c5e1bc8c3a8617162c301949485f7523499a42bf84120ae608f82d0856f0b2c8d68209025200b215ac223159647b2152c2ad29b50a2662e828909ae13745c6429b89ae2e9214cc08908aa4812006c00d1a7634941228d32851331741448bcc852f11dc0ef428998ba134c5ca4259a8be2f82126c64516c9091e1238d63028e3162123c1410276310211cc0d1045108de31c8482845f0f8c16384ea845718a42f385850cc61fbc2cd422180ce01da109d2cf18e107fe08e91b283cb0c4431993ae83570c44319808d0a3209620a6c62128a5049e31b85ba82271244552410986e20f7c4614107967a5182081c015023a51da071c20327f1038631c80a8816b2f8ca2c8baa816718e454440af85da0bbc18586ab1909010e21f81a10f7500de151920a806704349f140139b6a059467e400f887e038420084e5029a1ca4393878b0e120f940038090801b0034757824d1ce5003612882491ce1002e367818a801303ac8964005968a47fc5a38b548007107491440018066000c0058c21000203f43c4400199d6338c0028cdf04fe3e4c25280010df21dec80180e3001202bc10b800d073900267c984a500021be43bd80e319c6001466f827f0016000c801800f19de040c21e8399001a085416a90e28003003c083812d00163084671800519be3e4c252800301b202f405d800f05aa1aac0008cf1095e0ed4786806919ba00dc7ca91ed19d1000613f800b1842000c2248001032a336c70783ad1ee602cc003913b0e81000600180d90016308402d8009015e33bc1d88000800b003c08385310259000638780011ee5000e675800f020e000c05a80428007000c66f800519de02bc0058c21002609fc39083b523a1010e019910d008502be2e380ae808700cc03281090886010c6764109800a33bc009800319be09fc3908009045602be2e282bf19e9010e0028cef00163084083900d076a001467780130006337c13f800b18421c8497a8cf5057e0a742e28ce10ada1d0480187850df20e740038e48800b004c0018cdf04fe002c6108721020e1f3c05783b1087a33d48e885bf00863384043829d01ae019466b81091052016c81290770e1e1cf40028125042904260ce810919cd010e0018cdf00163084009827f087a1c841d891d10b7e1f3c67a80af008631fa084c19f022502e6279815e8087000c66f81e700fe10f40058c210762004c13f872100b6003c0838043204a1c3c39e84a504260852021c43d001630841d880130006337c13f800f020e067466b8043042a1d0480186f91c92001c09784a52275010e0ce83168007004c390800b1842016c00780670006031c13d82a105320a7c67a8ce119ce01fc0218cef0882197c67583b10afe02e46798cdd03da17ec08485bf0ba6193436b861319e233b48f68749204633a2084c00b1842004c390800304f60a64670804319de33ac1d880b919ba2ce467240438006004c02183a30532338403f829f19ce0a8467a827b0e42002c61081090cba33cc1e68ceb19d2112c1ae803700d241dc37c81a10332064c3bd844719e2336466d839919da15bc2528126821309ec1508cf50532338414f8ce7021203540058c21001e06ac0f28753102a0a220f2c07f0e42002c610805b020e1d0c3b987bb280606840cc8cdb19e233642b785530472368c270800d07ce33b20d5c2a10fa233d2084c00b18421c841d1807f00b6003c3098ced054a33a401b80690df21bfc3bd875b02120ad440a82b70486339466d832d218a335c0ce87bb089a33c42b780a9223104261d186430c7e43d467540b9806a09140f2908300d1010e001829919c20a8467a80130e42002c61080b919e619740848cdd0e8a010c309875719da1bf4152916919d1042600980030542)) (q (ReplayFast.packedGroup 6 0x2dc0588658816f0ad47978dab2182432c1328f8d1892153a036c3d11f3601247bf80c1243a4b543548063217641ac0619011215e0fe46d5405da00a01746ff8d651b7a37e46fd8cff19b600e601c816925b101762bc9005020a017432c81150936063c6c2806d016e33ec6f18ddf1b66058c6b040b78aca02dc0a28d6c816f0cc440b879b0e6a07146ad825480db36e46e08dc31b8e36bc14080611aba129c29e405d8af20be4a08805d181a066202ec05d1bce1b5c6f1405d8cc20cc44d1400fa5aa01247bf80c1243a1aa41e8827b1f36018c85d807720d616fc06c80c3017e404485e806f0746048c007805d1a7601b42c585d52152430416682f9200a36ac1fc82651abe53d486583fb1f1a153c72884690f32407c6cb844880db01247bf80c1243a018c7cd92d50d5201dc85e86851596126c036806f00923dfc595857907a23e14144406d87464b540248f7f0182018c7cd921d0d5201dc007805d15961a1408a849b00de01247bf9005217a404468c8183165615e4728890a80bb4b540248f7f0182487435485bf05aa42f47cd806f00c601dc51f810d0baa0b2402e806d1de2110477b406d887a112c77d405d80ba12ac1cf87810e3e04fc9528e1880bb04fc723400f8246012496a8f7f01824874354831305e20b2403180491f363dfc06080c3243a4b54354831320d601b41fc8077020a048c15a819d01b20b5480890bb217a0e8c69d8da900ba045424d8b2b016e059c09d80011aee36940078da680bb0b54a3690c10486017405bc13f033a12ac09d80b71b01017602e8d7f1a3634dc6a78081085d35fe0ce805d1b2238ec6bf8e5d050200e439f4d9180f6017421781371b210fe670494f507f136a669d90bd088210f46da90af1cc204dc6d44db5887610f46d281451cb901b696a80491efe030490e83d11f36018c85d901100da36ae3548f2f00ee430413a86392195365e33081989b0b19846d986611bc635846dc8cfb1bbe058e0b1800e9ac70c5418790709abf10f4220843b1e3934ee03790bd1a76107409d8d5e856b1aa485482b49abf05146e24d3ba17a01bc6c1813f1ad634ec6cb4d07827e360a38ec0491ac514ee5088979055a269220ecd3b059909ee0378d5f04f638540378d3b1df109ee13d82a100d909ee02481ed1a0e42ec20e83a30e3a357c6c282cd257a16fc0f6822704f63f9c21e8061217a34ec6e48e111c020204851853a883b07b40248365215e36d4a51822701aa36ac86083f3083a106c13a4dab86ca36aa6dac1ed0092341e6838d629b570e141f94d859c1a34ec77a446d8882197c2364d63a93608a26afc13f0e3a42f409d8d849a0f341c38ec71d027e4b540318d5f0fce042c17580bb00ed357e1648df29a67042c823812e8e3b414c72f806f1cd210f402481ed00c642ec96a8f7f202238fc16a80bb0182036468f921d00f61aa48f68105021604340878dc91c3e196425581971cda0a0c38e4d079a661aa42ec85910d0601bc02483a305aa018c85e82cd21763dfc80890051a7602ec06183051cae057408283f91a0e394c72f8dc91cc6067425580b69a0f04fc70a8e0d1c023794683844100c201ec2174d339a6636b485e82cd1cda34ec09b8e169a770b8c96a4d3385923bfa692ce6d1cbe171c71b4d0f8a361b8424986a30a7e315662a84b68807142c2c4863f09cd091635787ff1fee1f441228616850b1f047fb87e111a2100c93742358a224fc20cccf3b17fa2f6425f8bbc8323079c1428234831f063c0cb8191033a386a0c7cd0f031e06646de4d0f9b6e36ba224cec308923b1a67ac607289d33ce343904899e3180c7974cef88ae0fca0d9c1b322de4532676c08725c533ae03e906499d302fc0698486880f101c1fe861480bf017402f8dd899cf018c02394de99cb17447764a9fa75a145c28a893e952b2a5426284d715552a5654a84cd153d338e24d812099c3110499d4cdfa616144c8cf416b861e05aa66ed06d263d336e25384a91bf13366053863926fd335e3188cc98c5e259a65ec45d0e8931fe315880c8dbb1a5429686dc98ef1a247cb4c718c064baa62ecbb90c4a2d82621cc430282359208bc129022d31562bd81a518a9316618a8fce8a7b01f427284450a791cfe200843b0e7d01a61d1806898ab3c9c0ea857a97a306dc5e84c418a264eaa610c2c504e130560df93a698233cfc9074c0f9b0a4e3c6e44c0d981a38f432e8e6a981b198432d8e408df3190437c4c0396be18845b04b5989ae2d625f1c62d292d17ae07f85ea882f17bc20b4bcd84fe47ba224c4492a352f0e34b93ca875f0ebc8d44ba58c4253425c6c50b29a51226314848896a706a48944b4f8a364e92442c02711092d1e3418ed4813b165c04e444388864b7a3c5c6e50f1506ce21e81b284bf097c7f94b4584c63f3259cc6a728992c6e22b90789617129c9f04ad18dc24c8a055c17d015511360b9844c959f01eca58442581ea109255ec06326f52ab631193248ab7188c2ad442f81d210ba442c01511092a9628e8b0a8e871d0c5674a998a424962544c511232528c63118a3094fb142491a44f989f24e2a04cc0992655288e2ae8edc9053014c7e840b9835e04340bd80b887730ee41da83ad074e32f21dcc82907820ee466348299e120f1c65c481d990202a240ac52f0f1110862109130902319143a2480f8cbe) (q (ReplayFast.packedGroup 6 0x1eae3d584ec9abb1efc3ea92d69ab71b4413c4d4f8e6e415a69dc1a5026534de06180d303a9346e8de85809a2309cc895827699ff454ca214cfd8d06178a67dc64305a133b60af849107ce0b42008c01119d905a6008816880ef004403b406d802201b2091c011024520a600888288bd700442f547d780221f5a223c011088d12b600884ac8533004414c45fd802217f215bc011056d13ce00884f299b7004494a4aa780222a9a554c011155117de00885f689d700442754cbd80224032624c01123d930b6008940a806f004401b4c0d802253d25efc01129e12f360089190977f00449a74b6980224cfa5a9c01129692cd6008936a966300448054b2b8022515a58bc01121a52bbe0088aee95fb00445b44af780222cc2571c0111f712b4e0088afc9583004459a44e9802213a247bc011158123a6008923691b700448cc48cd802249aa45fc01124fd1c4e0088712915b00449034889802247ca437c0111ad121ae008920c90cf00448bb486380224632430c011216d216e00890c890af00447af485380223d8a06bc01101ad213e0088f44805b0044016484b861e06ec19e4845a15a26d2421cc8505e1206e311862916a1205e7bc809c8fa30b7ca2d47cb8022029c8eb92e11186402c0c447c58c72473a3cdc639014e09da3c0c6f50c521f143324735811a05ba0b5c1bb02d51c7e22e852925051c76026804f05a1196e0fd865382320b422f4c60f0b6d153e5948ae9169111be1568964883f0afc20f445f98be2f7c5f14427847a1494053842706ce0dac8ac44278022434c01683012229107e00891b7234208f403643ff834605cc0ea434385ba528a16bd01717990ad6008811f15c50a1607e931080cf042c097401d95ee04ba008c28500221c3c00e4011803a0a1417e80108037179c9334011802222b41424011803a006c008806703a2495a033c01d050a1b8c16680670da2153a142c86f09ae215a0e0c63521c9033e3678358819b1b9481440cb8a521e2a05ec6252491019e00e80cd017a1b4c91c835880cb0d0c3694063859209bc8ee405998de05046dc401f8bda107a00ec059003a007c431806500c6007c02c801d10c61334032c86f0c0a213a031c85b00ca4724854852908dd007e00f80cd00ce17740678654803f218c00ec71d10c2007400f81c100c603342df80cf0cae032c05e86a510d63ed432285e703ba39b2031c1c1003a007c06685bf019e195c03185e710d5018e06580bd00ce019469281dd28aa0a140318dd90b8e385a031c0cd01960cac03181410956222465a428580ce01940318ccb028237520e0c0cd017a0b1400e884b00ca018c569886b18ae0f7434a86450bce18a41988cbc803f17a4437401d8bd221bc56985e50e3a070406580bd0d6e21842c2801f1086007464081d5165a22b200fc86b0c52033405e82c510960194031830d08be196c62b90a70ed211743e083d706e24ad200ecad310a61c74430886b0c52070435a85e50b7e033c066801f003a0be442288670b2a194c1f9863f050a1b24342848b056a0b4408c853110ad0ad634e858500ca018c0fd82c90b3a3ff43df87cb0faa172c96b82d70462109c63442858c521a24031863f050a1fb4331845d07ae0dc492083ff05691c762f480590e3a213c303886e8e3b17a44378ad300c60f6c1c283dd017a033c242945510ae131442d45e9a58e1a4443585ed0d5e201c3b887ff1fee196c2f48843041618dc1398231029a219a2f4c5e910c1196e425806500c60ab462b8c5e8bd321ac02c884f272e1ffc3e085850bd24ad41b885970d5a16fc03186598c120f6a20fc6910c4218fc3e842ab814e18e413c42478c6e29020e0c06500c6084c56982ab019602f403181dd03aa148c123811902e60704466841f11b63fe48e482cb11d22d4c2b881fb0a12123c1eb83dd0da60dc42d985e50c3e128c58b88f6883f0aac0e084c51199070606580bd03aa07742918ad300c619648e48b530ae20f5c1ee86d30b5a0704640841e8cb3135c26688be848f0194031824685574b0c1558ad28ba71a8435e454f80360044520812085572114425854f0c0a0334065832b10d6033c32b80bd058a0e8c18a806700c63aec7718edb194a3a2415582b125e9153e7d488ac88df019c61693850bca2022225c5850bce166a0e6c1cd0f91112602a949c875f0ebc66993931e410ebe7a083af199510be1c291c2880f101c331441d8c5649821fcc58f03da16da15ac8d12382497213dc19d05950956372857a838b07148fd8f0b140507165088efd1371067600783e4833301ec0408d10831f190440d4169a152048a007c1ed001e1c720b3c6890d162eca0b1c07f00f6020469841158d5a0a22007c0491efe03ec00783d5217a01240f6806307a6174c30285cd25aa3dfc05d80bf018601dc08a8123966e50a208ac5570af20a2205bc06108964082058c4a71bd901de342806d89361264016405d86d647a2009c639052d003e1d1804900c60f44037827b1f3642f485d92d51efe404406080d9243a1aa403b800f00ba042c51f810d0b16175485490c10592090c7c290cb07f637bc03685591b76376c330846f19fa004c5df879680db365c6f3865b0331017616683d104f63e6c0248f7f0182487420e8d3b001e4b543548063217601dc06c80c3017e404485e806f0746401415a806d00ba) (ReplayFast.packedGroup 6 0x23bc8c08840a0ef0f9494382d0a0db081c361506785560a143cd50658d5a1b0a830d2e115fa02ca82ec04d1b492b965dc882b17692b5656a83e315c9415e94983ab195d2bbe928863715dd413e2ff8866a04707ec1b89022a0970c3c186891695df52ac57750498c4e53b27cbcf971269365e3568d96883f497c20f48178a4a205a236c0ed08d906560118194a05703ac81548db9e76236a81fc603290531363018c4c889718a422550378a3e46c2442c02911093cee2c68f3a833301f40cc41678d0e059a819c4e916a514c6317853083cb14640f24ce185063382615d26518552cae310935095ef3e6c595470b8d062bda2fec6250e1517ee1fd85fa832b005c2fe4009832a00223acc0e90eb1139e28584e697bf512c5ef502b887a4442814c62928814096a2593fc895b49442564c0da8963032569cad30595408e3cd92ef11850e967768ef5074a3be2810c31114a12b1ea3382cc943f2a2c18684d709be2b1a494ca1f062224a2513d021144e0c444965021861a0c3c49050178d0233f2806cb9102262e72805c37f052d401e00c80a500aa4dfa802c1bb274d2a5634786ad1bde2a542b18a35049d400e835839580aa0e52800d0450f0220127fed06b071d3fee919849315513fd66d490449fe719045564fefa7ba3fba5d1d35f17453fbea0a8ba69fd719043f6881f266619927f2c12517212566a0b89590a322dd27efc1150f393f661ed8fd1a10a0f527e7c907062225a27e6d0bd29d52bb64a4830f15d93f16186824e9287293418889429f8705e41384fbd85fe1b0c16682030bee13ca706c6411785045608a8e0c9f73135c26e89ce8bf3454c25d41158bf2179479382a102293cbe2848f2e9f4f055c8e34fa391f2461c47a42a1a9060a848ab93389137226c4b44f9f841e0c2a7cec23d03f13e4e249853f26cd3e3e7c78f9312093e5e28389369f27142c4844f8f8a3214344de4f899f12251c28a893a9f13145c28c8b5e8543520c62682a120713deea7480d6994b37a40a08ca49eb30c0ca7c832a9cbf054c0164a25860a0c0c0a893ef01ad025e104809704f124e617f92c482b30564182490192722402495c48f1f85240672f894291fb3d64480830d11f9247e512891f061a24aa512c30f062228927bac15d28093dce15a82d09ebf0ad41664235846a26fc28989049273145c28a89389e1b0b2c78682cc9de303441208ef09e1b0f9ca824f0b8d4e42a42ef4ef186420c0a4acd41712b132e678685171e15313635392be921f3d7ca7b89ce9027204c4874b738a3214345b94c13989a304c65c83bb198d2bd657a8cab076e3bc22fcc4d71352135c2fc89d69edf0ae489a4f638c6a3f125a8c913062225da51ac315239528ce5198b510c4e28d2519c6210c5a28ca7afc5170a1e242a7acc311061e258a7abc51513813d3e211838c8bb72a9c2ed404f809e46f40c54f458c6e3d0610585bc9e770e0c8e14293a45a0a4a62eca3f0241302e59a93209807300c3158c5c809f013c029818a970700b45e68b368fdf1fbc6058625170539ce24b8e729cc718d47314efb8c6e45f23f7c6210c562e02394d0530b0211f4831400f801e045626b8f3a801f003c70681150d9a1b442f286a9044a3bec3f78576801f383408a8729001e3c9a797c51516e51ca670685e525d63e6c2c58ac11bde17e4394400f8d5217940078f2f257e11d48454f3b93a617b44eb4f37a396426c36d4f2d9fee2e925a7d14f169e0fca793c4d7099a272a78ec4d709be26a2786c9bb0a32241a785c51512093c2697586d10d9a1fbc2bd4a8d8c6e2a3208ac1151dfb37ec2f6829a852708a414982729dc73cdc4bb45f18182035424244d989b21ab440544d98bf217c450441159c1a3b8c26c8115001f162c3548f9b0bca4afc111800f119a1fbc99e400f801e16e2112c6a91e5e089495f4ee39dc6383277dc4531e5d3b8e35485e51e5e4afc2298225844a19523b0d1570ec13b5608683049d8f16f4926805523653926724850f0a2226ea724ce49139d3abe98e8fdb1efd39ce35593069ce3215c2c68ac09cc73e6c2f285bd0706236a0edc0c301a6076a565cfbd1595398601580190421397e28c8b5a9cbb10c41764e5785ee4cd4a4882ee9ca7142428a89bc9c93143c28a89be9c8302fc7ac400f801e0f6271ec3270652035a71dc05505a1386e00c92009c3332141824e1585be4174097484390860c12708d2ad07e5383e34191be9c1b379c2f98dff89ae275a6fdc4dd13f537be26689e49bdb0c749ae93b09bcf135c4e84169825205a26f1c53f2785377e55391be9bb3146c2c0857b0a86213a6eac62b26ad371e26689de9b870c146e0cc8505e936ee11191be9b6f01b42754db582160bca6d9c32501ad36be1878f1a9b2f07146cb44f389e64fd26d5c4951551365e6cb89b69b531ff479f87ff1fee15fc6d3d1db2395369608681209b2f26c482287fd1e7e1ffc7fb868f1b2e0c0c18991cb1369365e118857f13690e8632083a09b231a3c29181d10dca364459382a70cd211742c04d918626032a6c2c46524ed360627483028f9714943e54d7f82ae30d420f81b5238d2f468388bd1206535de28d917c9adb029c29281869ad31b9c7ad4b278dca40fa515c64124b91e0632087808faf074492587d70f15032e06586f685532c9c5638a2b055a0aa26afc51319e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf42289032815b02b4168425fa0e604b2056c15f07220cfc1a5834905ee13041488303060a454c08684bb015a368c12f837c87230d047cd82fd09820e441de84b5041e081c1058ecb1d6912d625a935305a10ef625a83910682057c17b84c10bf21b442ba820b077915d639085b6896b0e441a0815f06923e6c17e82f7098212d4164820f040e3b2c2f48c13217215e42a285751016501c6d6814719a917a626082f706820e4425a820b077a057a25ac7210b710e460af833f0bd212d41c8825d060512d60af85e903f60d0419f82fd096a304c181823104ba28da2f4c2d1071a17a22fcccab08fd17a61a0815f067e0d2c1a482fd098212d46098305021a02b40e28d9716322d0c49881bd1cd102b62c085790a8e02b225ac15f067e0bdc260829186060c14148915310b612ea1a0cf9b05fa130470382d11cfa3e6c17e84c119f617a473e82fd02be0d2c9a983490c1e1784a8486d1077a1604566415f82be0bf41a083af83822b320a1c143181d0d0617e90b11be1050e0a1813d1add057e1a083af0416081c10784b5217213040af81cb1f360bf47658eb5198616cc2fc83cb879623c446b44b5868239f4103820f09823e6c25a415f86820ebc10584c105fa083c7cd82071d9640a40af8eb48c274274508415f89823e6c85c86e506ae0ebc1a0820f040e082c765902905fa0bdca5c8fad1baa2c7432785f90612057c7d983cb0c2632ec46b502989823e6c1a083af041e081c25acecb09690ebe17e838d1cfa07146f883af06820bf46f881c503f6117426a84df17762ecc8148bbca163137c857c4d513b142ae1038ecb8b162a2a75ac67d0bf1381e73e820f040e16947034e7d85fa1842703c60f15171fe46d5802c8bf326e426c90aa896b0bf43074341a1720d040e082d1068212d417b84c1151643ac2fc4a8b898242e41a084b50dca0d5c82d85f9a1524d4c2dc41fd9d963ad40fe8e7c896b0b4485c84c105ee0d0467d82fd0c1e4d4ca8485f9215d0d0616890b905fa1b945458f4d21ca0bdc2608e07068243ac85884930a7e12d2703c521038a184437283570af616042a3854508f610a46f88889001a2952545c2d105fa42e437284c11c0e2a2a7bbcf770975381e1a086e505ee37548584a8b871a0714308835720b6174466081411c0d295654584d514a917a631a8a3507060e2c01682d1021642a43fc85e88e431a0c33f872105a14316311862114050e4e0148392a1873964660813d1c0d42e617e8acca16f16e45aac2d10b1e163415a4b1996aa2c642328b42a1674e3c63350b186ae113418250afa80a3bc424850ab946642aa856c1f90022178a855c9a712ca26e4481851921030c443ce4a379b2e28dc5a48b1912621a240d54e1d990a0bb270cc67d1be3365c4dc4ccf8c9e304ca03880b1dfd174e37185d299231a041b74c8d828237423b9cef91dda10246a045c38b8632342e08c908e331dcc9fb87188fa31f4470c4ccd80aa3172662c0550725330e2b990809853098c18445c38b8630a2599cedf1be20b6474944c189822cca65dc115141d32c6168940500aa369264cc47f24b62b9264bcf9b00ed325612e943e8c27326430983a9192d304e60983ae8c27325466186131975325e6628ccd0c26325a64ccccf1932184c66a48d78796235a655c6e5069252f4653c4510af52f2e70e8cae877b04048a543bb99560ef41e483bb194d0ef665783bd1dd92bd657a8bca97a719043a242d3a50e0f941694bcb995e3be41d88ef484b3517c12c44c18a561b943a18fd705fa2b1c35e86a1059a193c94384c1268e37d40a08cb0898313045e58cb0898319049a1864b09822f4a853c991024a279a851c9c907c627ca84ec5ef14153bdea6790390af1255e28b850912ad2f2e1da8ef684b32f2c29a8258a1330b2c16680531ef93ba677b8e970b8a3bfa655cef919560f0c7745093973e14344a44f2f9e5e4402848d3c90d5d2536288850b0a322532845c9090a12241a517c7c11fee2344517925c926f14342858936a10b242c28689e895cf137426b8ae6a047021c041923ca00b1f043d1859b0cee128a7dec087010609da757c5871ea6408c9764dd58a363fe429f815d0af6438c25d45f99ff214fc2fc4ba397464d7c2848bda973b0f8c2084b25861253e42484ae59e76215c46d4a9584060b4251ac6350bc2532a3b5c8cd024d0aa6154876b09ae2a6a3b5c2a9022a135c3b58aeb128e06ec187908a8ed728d426e84d709be0aa434981150d0e2bac5928ba70d5e200484b8315173a1bdc2948a950ed606dc2bc8bb908ee37545af4a958d260aa408a84d715d61abc3fe8f3f146a231c356830d14a20afc7de8ae4946b135c2668b910553135c4c08115210a0aa484186930d5e201c3b884d7146a045434986af100e1dc43fe8f3f062a49a48e581bb129128d626b9005122d0aa626b84df210a1a4c08a90830d5e1ff44038f3f0ee228d454a9091061a0aa408a9083210a135c34986af0ffa3cfc0548a35152a4244313830d19e6424c31a838508ee3abc1eb5093a12e4dbc325863d207e2e6a848ca8b26de192c31e903f149d2a5608a86930d5e1ff479f8a94a1170c543b550858d5a24e451ac6932106045426b86af0ffa3cfc8428a351761421608a86930c46161c7aa81fb20c9420e26b8994a0ff28043148a0c954b18d41c18aa4a0fb) (ReplayFast.packedGroup 6 0x11d418f89e3a0662c9a4e1c11506151cd608a8735032a0b4408e8f9b20ca02b41d788cd0152148c37281d1207a302423e8475047e360248fc84f0af11cd699a830b8e6a135c4ea89d7132a52144b44195832a162c18586a91cba0c2c0ca86ad0b1651b467d8ce51c8a1d0a261c4df136d0a5e91693b4832b0c2c99a86ad022a1a1c0ca82d10c862dfc65894051b4a013482287ff0ffa3fdc79f891f052e130c3f042979972243c31a8296923f187c522851d052e43a239ac4d72031065618593350d5a04543438195146a411465c87ff0e6a287c3f047358c3e4dda0cac6ad0c1e065465844c3923e50dc51343a18c1e16e2185c6ad05a241940568cfb0a8e50146d2830b074235740e090a905110e868328cfb022a41143fe8f3f100a1bd43ff80ad05a250146d2830b16fe052c70d8119148a32e43ce8a451fee1cb43438b511f9e130c4f184931c3a1cd463983a1286e270a4f1c9e3286e278270ec6e5169d3326347904519e61ffc70e9379199139767cf8c5d05a138764b886331381017608e8203056a312402e88c291d702fc475450f92de143c4b44ccfa0d6333a70cd0c520fd0df6808821b06f9308604380830176031c6104e0795fa4a1a6aec6351aba16da6f8d06b0729064681681909b2f012c7c094ac937f3cf49ad84b6811b24544e4808d12f11cd611a896f121626fc188873498830c3c6204d6f9422282c2f789b89abb4cbc3074ced9aba4bb2672d40516923cf266cc30929f233b2667cf952279330e54a802c99772de42698b62872b0e54a7e82d09957180ca6c4c918d06111c2dd4c7392ea27e4a768910989f123c8cd4c27a57a0b2a607c2bb06923026427858096c318bc5b04bc9a116143428b89cc95fb414c57e8f7e899b13345e443f188ee0fc25d5cbab06f22de2603c52519b1119e3168466976723dc7c64ba9980e188c98a4435a54210d252eca5d0dd90e9677a8eed20ae0e925cdc2a72731153e42783d686eb0dd42a743bd877a2e225bfc64316b511861bc846096ef01340904b6d9c3a0c12514d413286633424adcb9b0a1214545b745758ce615d248dd0930a2e14244aa4917922e145c2868a48922f245c284891a925f4d945f085091751249631786ca90b7216c49781c312b5235e46b892514512d6ea028b490921249646b8924925f216c4974b4981a20904a7c4b439e361da2594d153238e06c41824b199dfa1aba233c30d08cd2c3659e80b9238d2c268c48f5895672acc0a4813f18b52ace63981411b792a0e6f78ab294f701442b9916482bf057c541862914f5050e0a190b3189d2bf623e858095ef076c9ac4ae98c5218c44914a55a71210d2527c0d526f9293624a93d08bb34d0c9a445918b2232442ec436f8d0219fc1b747218e4228dc6044a39803200ac044807707e92496187892492af255c3178631147128de314862f171124c6a77827286eb0dd44988bb292af29343198b5a9297255c5d0850d129524c61b9837716fd0dd61ba837716c524a628d939c91e3412c49448d786220c34497485b837a06ec58448118c522c32390c62b0c522dfa306c5570af117e609f8de88bd31b8435e45a78a262db22bac6892719151e8a990f306091306a1d934d096b2fd42688bb4895b2ddc2688b6088f7213c1ee43519cba0d42239c695102110864a28311149d0ef61bc8bbc875f054412f43218d9e0d3c0c3425f86420c120afc62d0c623022056d07702be02b43eb825e87230b2c1018f5e82bf02b4260815f0d56541c84c942086b315142bc415f84be1b9405684c125f60e440af8f4d04160d2a1aac12105870434184415f815a0b34056825f05861b941ac815f1f360e4426080531e1a070485593531eee0eba161c2c3015a0b32161c3911f36097c05684c100a60d5414a82c302023c340e090ab26a60eba1aad09504be1b94056835501fa072c57b43afa5f6183c6674391815a0b2a1a5c611038a0e34672425f815a130412f8acc868316c4306425f8dc643b20fec6a7154e178a0afd0eb059902b60568f9b0982057c85c86e51e9a07f484a86e503a214942c0857b0202151c81941fd82be02b485c8f9b164e1b940e885250b0211ec23984e882bf02b40af8349069642e429185810af60404228848282bf02b40af81fd2172148c37284e325a616b42d985a705a2138c30f82f7098251cc59391f11f661b9429181d11f360bf408f84f315fa453c327825f06821b942c091bd280a0c04006425f822a283c50590a31d4107f60af80ad03fa42e429186e525a60b4412f903c83fb02b40af8f9b05fa047408f82c9179a12b42dd86d1159a40f40568b2703a2047c17e82c9065a46f40c3830103f90d064bb8975191625e20fec1fd05233c744dc41fd94aa309c1e083b503f9057e1c6815e84bf0b24a6a91dc82bf02b417e815f207a2b320afc0ad05fa11fc0e885230dca2c9c2bd81b508a218441e580ad03a23e6c17e82f709d203d40e28d9723ba2d245948fff15d2430a056c2fd07220ebc0af8391015a097c1a082fd1c31097e2118420815b0e441a0815f06963e6c26080ad15ca3cec0e08f632996470c24b902f0cfe42a4a06837d1ece4d82056c39102be0d2c17e80ad1e9a2b32056c39102be0cfc17b84c1015a40bc1f3825f06fa0c148a993030975097e05683e702be0bdc080825f02be13047cd81010976)) (q (ReplayFast.packedGroup 6 0x190412242dba10a144ca0042358b2e133450f824f03f61544363903b0b2e08d41048203099a0b6c3478f550b06161c45d8b7517022a2c2638b6a8aa3165c12781fb05b619d42a882528ceb165c5be42358b2e133450f8597099a0b6c11a4551849e07ec9898958846b241411a896719ae4202266c115049e19d40fd862f05b61a3c2a885830b0e137410182091f3607ec81d8bf51516133233ac24f05b607ec31786870d1e41142a887ff0b0e31ca16dc2db143e0b6c12781fb16fa1a3c7aa858709ae2d7a16dc2a9022a19d4349862f049e07ec81d85510d5e160c33c85870ffe1f042d083791f12094c362820904061ff43af8693176a231c545900d1aee099418183131fca0b6a362d021128d19d612781fb0ce9009601480248ceb18bc34790450aa21ffc2c387c10b420de454d45c9a3a630443df424f832a093c4e08575849e065448085c9022a15d43ce830f1219172608a8575049e0654363861f0d8a18945bd895d208a0b443ff880702321cb43b881bb10962e6c0b84575817206544ce824f849e15d405c85c9001e19d418790450d1e24ea33ac68f127a4112127c5750cea093a538c68f1fe9093e53886ad0172093a538c57514e219d618785c905a2046400780b915aa19d434790451b522bb256ac4d7128d29c653880b915cd29c62e482d10232003c05c8de3164a08c456f867515aa29c4822467586f20cfc33a8f5295bf135c5754add86f2128a49ecadd1b522b7a49dc93d127515d62e48575169d24f66d4893c969f003c65c879c95df003c3ce4ab98a32094a50fc5f3138d172605c82a8895b18bc31484ac87570eac2e449f9929a3e5a1b7c1b106dd1f8e2c987e2926f141c49b462784162bba122c6270489250e31594388f570c3c66f401b8c52006a012c0251b5519a605d8c0a8a7b124c5a745319f3635fa293c50d0f5513ce0cd853c884f03ac82a436f9c2a516a1a4c087084d0cfe28a853084bf161c27340cb8602491205cc115128602e40ca8b7d208a1ff479f87ff1fee1f0499a868f01960b2c7cd82d1057e0474334833f0462528c11e802d04be45fc96b88d11b5250dc1ef863d06e20d242fb836f0bc5097e7cd86ad04be17dc2798288867f0b44165830306120cfc7e1425f84be411440286f50a4d19a61d78f9b015a148c3728a1f181e0c7c593456389ae2ee2266c4dd099902e64a190450d1e02e46fd8da90a8f2ae44fc45278536149ca15434997ee13442ec425f97f213445dc40b98196097c153819516fa4cd434782cb05a20d2419f8547060a0c0c130917d0172158c334845d0af1158e35684bb1505097e99a80cb05a23e6c16586e5208a02b43478c0904762ec46d4825f0da22e5c2b14bb181960b4460482cb266a097c3688bb0981309c482e830897633e6c37280ad047637bc5cbcdd5172e15ec60481b506ad097e1688f9b059602b41398279047601346d2825e975f047416844078c82101a4a1c115266a250c0ca9502928706542ba82cb05a21b944a18baf1baa371a5d7cbaf19162e5e2268b96975f135c5d8494389ae2eba2bac19516f9094e2ba8cf28197045406581950152307a065c19516f6032c4a18c1f04a636444e34253832a307c82287ff0f822dec653825319fa1682653c5151961094e0ca8c1f208a1ffc3c78b7b1992094c6538cfd86f232c66c889d6994f104c22e903c983f32e46648c0389ae3f3a4a1c19516f6259c60f89688197300c7cd819509ae032c4a189010f39032e05680cb207a1e2c189845108fa2c9c1d79032983f41143ff83790a2a194c8024c03832a2dea4f1c4e913c5255e26b895696a3455c67e41f5825207d258ccc0905274a642a28862843f087c1494a27994e16021accd3706b1287e925884f2079270e8ec93b1245a270a4e2c6ab16d91cfe3108b1481cf0a3c02d80e703261cfa4e1d35b05d91cd63018f088a4f27e423289c48a070f342bb44c18c6e09e2185c1af01ad0656356819524a201945778b55024e0c2c0569335195646cc1e6868f207a2c643fe8f3f1bf60a2426085290a8e12ea185c19500ca1ab418582a8843f48b410f8d10861752ac165925116aa049c0ff8aef0616180c35484eb226a109c3cd430b824e183c14b8f9d1199060618982dd1e8501960ca8637022a1ab40c08127258a1a0c2c1867f0b160b4418593350a8e41143fe8f3f00ca140c0e082891bf61cd425b4503a08a1ff479f85470d5a140c1448dfb0a4e4a0439ac5290981140e82287ff1fee35dc592823109ae140a12fc305172e097c189884f1fba1bda032d13100ca09e482e83048a071764601861713a90e8680883d686171ab40ca92510302049c2c789390c6e162c14985bd0bc24b1433f8683022a41143fe8f3f06160a246fd84c10a5249ca185c30b06260c9c19486f7109e14a42bc81d501ee0f5a185c30505ea1f446f1935a8303065431b8115061602b465592c507120e141c082d102423694087810b060a2e5c189833f00ca09e48b9818101860fcc82286f721420e843ff85290bb21e8c2bc850309a22d0484f430b822a0b4402a82cb20ca04846d2830b02160c1418983a18d5a1bdc85085291f16158c3208a82861701546d28c1f199906560ca81151f362d5439a85b90742180c056830a874306547cd8b550e6a16ec36886cd01521ab41d089c3075e074481e8c0908fa) (ReplayFast.packedGroup 6 0x3ec75d8edd1502037476d83d11dc21d7413d8e8880e740440398ae301f617e40a28d951a661f4ca274ae380e63dfc02381451b291f4e3dc80dd9a7e3b7476c86eb1db501ce06e807307ca2e3c30286a1202206dc35c86e3298e0b24005407380e6179406e86a1202206dc35c86e10dc6531c005906301821f4c17c94a31eb11f4e03985e501ba1a8435c9011036e1b8437194c70016418c06180c10d9e061c08680471f3619542ed407381ba16fc8088ae30c0a01cc9438075182203e41718c0f028a00046c787d31b0d303e0a28d8a95c703742df90111a9639ec5718ec90fa62bf674f8c0f027e0b8c7004ae3a08230ca3e9c1e30076538a06ec2f901b9183673c8e771a461bac73a40dd8c1a40440db807315fa528402390632082030407d822d01ba307c3e986a30d6a39046078e51027e37f46e98ddd0eba37e23e9c60d00e6404457e804701ba307c83194a10d722c1c16240dda022183457e81b7208201cc83180c101f608b4a508f5d01ba011c16486cf0d6e1acc86c8c0f07aa41ac09f867915c6374c6ee8e0304a207843e94b07897212ec2498fa095fb06dc60891530305183680881b7186e1b84306804907ca3dfc59680bf01f615e47eb82c9182252cc09684a50d462c1c6f883e70367090c0a281b28c1b30dc37081b718a61ae4a2a86a500e604c4608804720c6411c57e80c301f6146c3064c538d6a314c608804718ba0be485482c498a73b941684c43828a361a61bc1b70dd2531a619c1451b4101ce03a8073250e02fc00a812d182304fc0a28d64981f05240a2813f196a3684a508e0098171804a6b4b999f3613aa129c00f04a529ce09f814118f529763148a5c903332ac05646ef8d161bba12acfb90a7e146c12a43fd87fa2e647054679827e05140a48dcd1b0e5284641443b89a626a21fec43b07fa2062098c1310266005405f8f7e8c874ab486c93370cad155e539855702760514629455794e630cc61b42c58d6e132c17e82c5008e411c8e38da5183e11aa162c2c508d7310c60842c58d6e0bf426582c50a46406ca53857b08ea2cf47d38556858b0bf47cd82c90d6e1ad426586070c0a386c3218c0b08ee11ac23e8c5b058a31cc17e84cb08ee117430386050bca2df421c8cb911fa303c26289d30cf2275a607c983132e0c546074c7384e2165411d8a3f0d0a376424e4c0b87ae190c70d8c0a858b0b0489b94e90589316e1ff90129887131426489ce983f148c57e4c1193ba134c4e54c0f93c211cc4f24c0b8b2a3332604c26b058110a6214858097a325ac4cb82ad13c908de160912f020208da265cbd109aa132c4e54b0d8a362c342bc844d20252fe606a908689034ab42404bf798862fd60a3813b18b52f464d484c513552ec678280d120a12e9e09d814718cd08de06a8236973726dc4c98cdd13652e5e3708f4c872700541c94b8186060a547ac44398d121a2c4e84417882e10e45044b75a55a4d625b5c69917a12d7e31a8f4a88bf26dc4c9845f12c92d3e367800b0312068ca4c4b2b801e42820fac2cd00a6081c0fa8ac095db16c41654adf92e20ab45014ad58d4a24123f1c23d0fc52a8e22a8552850b09dc142827890cf219c13c4a9ba45a2c8c18141b39b3e366c00081b31b3907d6341858d03e929568b3802d041a236a0fac6ab03ea00b250fc6370b1e08142dd47c58a3a1f124fcc6ab25e11be650886f9141d1aee35286e10d7517a635285e88e7311dc31a83850e72077a4e1c5891af9259e294927c92bb3b8c316862112e9256661186090a760b0449e494d934a0c3c48a493d8c9e1de476b493b863a24de4e186a91bd9241648282cd0472080c16547498e92273c28489e88e93141c55141098e92042459549138d2a1a5c4f04905918e22ec16783e712032cec7f1921d05e2034409748c785960b3408f811d21822cea45dc643047308e45918db5167508e617882ef0472019a3c0ca5508fd1d7ea0989d28b93192c36385c923b633b2299c6c70bce474c322941319a21efc3e0828b1e7e1fb49a686630cca14cc7f646c58bce19e234dd2a107ed1a4e325908e87c30f8456e433986722f8a33cc6452485173634d86450a5e423a2d3c94d13f224dc2d34117892e045a041c087010609d226ec6a92a0e426408793c50b9a1a1215bc6ab0596080c1668e1b21320adc7f182f2896b088c59d44ad863a0bba1bfc34d0551028e29280a326590d3e29280a326510d3608a8235069a02e41a7837f00c71b9429180630fad0dfe1a680b903f612b434790451eaa1ffc2c387c103f612b42d0837f09ba2e9a1bfc4d106f22dd21a7c34d046a165c2778692869b1ab411a86c521b641143ff87c11bf60a24314837f19020d341a782ab24da07ec1018209010e12d40128f5e86ff436c0538525015a475c0c3808522a619e41c8837f1186368c25d46c5846a02b434986e503a22a62349c0a9046912d68e992ed096919e631c852522620b24155467581f63f6a2a8c0d711d2518a2a3d05b1ace061211ac2a9022a08d2263c3df279d08d611a84c70a8e411440286390f0243946fd4547898e08d486d8546899b08ec06b44c7a08a1334263868f1b5225da266c975098f131c2cb8abf208a1ffc3e083111e3613342c392ed048a275a266c4c70b2e2afc82287ff06223c6c4ea42458d1e0912263d04512221a3c6d48912848b))) (q (q (ReplayFast.packedGroup 6 0x4f5c02080911ba236240b08ee480c33a0c7378a390e0e037a021c0d9017e311c04884431209002637b8e911d2615747498e8d162a349c0048e3301ee010c4978e8e808703dc64480310dee3a4421f890f21f21bdc74880c307f61024049400980f6018437b8e91087e243c06c80c3008600243ca846907f610042048e8f012750f4745404380861bdc748843f0292322407c8e83050209f47448e81033e1e5c3bf870501263a3c1b084010ada2d1a049c6f71d220364060809301be39bc8c482430602287c04a409387f61024049419f921e1bdc74880d9018611a43c383fb08023a542e78e8e81273a2c1b28cee80873a5c0218e8301f203f41248c88808701ec03086f71d2210fc48780d9018602fc141865f08da109c3cc87970f2a38cc37e87050f76010c67580f71472067c7448e21191224bc6e880311d1e044404983fb081204b46428e8b05d21d547ca8c2c968f0c047104a39991242d473745cfa52e33bc94585cf14712c560788e3301de2bf60a48c88943f0594710492f991200c437b8e91087e243c20090f8921f1bdc74883ad1d1924166c48e8f02c20594710810d1941236e0338dd08def03ec64480ff049305247194093812609241808e808a1f1a24314880c88673f9c8f48fe28213161c053843308ba042205ac90f016a090c05440778c0201da0aac69d062a191454840b5921e055472486f70a1e2bf431c890511b602d45d1800f125d241646d8155121e39242878afd0dee02d41a68ba291b71414927850f0dee3924487815502ae35b40e681c70512456c59a93e501ad21861f682b481670a6443080b28f8b193c77f46f78dee143a3a4c2fd0ba51bde72481550f8a1d220aac90f02aa236c4828a1f1f0e4f5461a83130dee14a420f4a1f82aa236c31c8d69121d24be49790011fdd241648781151f0e18e46b448db8152243a461c00f0ded05562878749121e3924282924f0a62029c0aa86a527a60be41018c4907220fb446148ab943e459c303947287f30a9c870406590ae019203bc6350d4a22ac2c5838b0d0a01dc1fc8b468ecb1a9417c90ed1209183635086b8870718846be421d8086439a0f9cc8103e6082c3cd41f383e62c548eb8d6d021a021410e80dd07064a84461421d962a475c6b6810d010a0874a348bcd024e0e0c11e802c843b2c540ab8d6c83e72c548eb8d6d021a021410e88db0d6207ca10ecb1523ae35b4086808501ba3cec35880a70eca087457e81510c1a1b9a10ec67f23062c548eb8d6d021a2bf43cd926d040a418410e912e962b2bf4105906695fb189c57e81f30c0e02b257ec0890176032492580b311860e1424341f3814e18dc10591b303fe189c546879b16aa16ec08f8385070602b4307802d17f241b40f99079202e479a571c62d18c2476c7a84adf82a63d1c6148bae950308f404e48e984163b1a1a7c63911d20d3c83049e391d202ca1d7d03d0f1611441d74351863a47644f186ab28220bdc99a922d192a0d424f1d1d9063a0bdc91682ee875f02b41d7847d13c5292e4fa84c913bd271625f89d0926f1a5c3209422894f3b7c2538eda91770c544be48a589ee5112381c35f080a15b438180908fa713842a6479f82ca3502256c31d138a12b23abc31d05ee24da39dc11521411c3635094348cf318d45e6906f162d183611d823d28d223dc83045f9866e4b249074565841606521e8c8bb05990ace0fd80b884f70a5c6e142158d5244d2106c621022a2c520f1d28f222d06ce3208fe128fd03a656f899c81bb0834102802c807702b417f401da02203742b2827b03c6007401d404b84fe229201dc2d51822310c1718c0f04fe229439d873d0e0a1d5c0748145000100760f1856501ba01247bf8c11017602fc172803b0d06007409181ef060500ee808804b043601247bf856501ba078c60882e5017600ec10a84a502521a1455e85a50366398210ac1e301ba1f4460841e38096086c01d80dd2022078c164860c83c7012c10d803b04f6159416a901103c609fc452873b0e821cf438287850eae03a46a28d491a863d7421e92b3094a34ca074c0e904a243340dd82b283c7012c10d803b04f6159406e901103c608542fc867908120f4233cce9d05c604fc6fe45f99d3204fc1718df687a3037c386879f2055085633c8f5c83c73a6c171813f1bf1012e02580fb00e73dfc831804905a1012e039803b0096292a039c03b04f61594039845d03c630cc025c3d5250d00ee13d856500e635d403783d10076292c0f18c328077012c7bf80bb1aea0f44037856501ba01cc01d8f071e0604fc0078dfd05c6042c74e85c51bbe282a01dc27b0aca01cc2fc803b03c719840078a10807735d41e8827b0aca0b5406e90111cf6352c57e81e3007609fc10a45f98592037213dc56505aa037413d804b1aea01bc1e88f7f074602ec07c85f91d8a3b2476182e505c6051421e906b1d0a363c2e2810b1a6600b425281e1203909ee13d87d2949705146cf47d3a02234d476081451b1e418c07d8ec50dd63b0a33cc2e31a51159613d8565294217e406e80730aca0b2417f81b704f60d5c80886cd04f2528437286791eba094452545f9827e37722b2c1b701ba01cc17f827b06ae404400586e51822454c68c82d100923dfc07d890b028a15946cf427ba08242ec16840dda02206dc0a2813f1b2a37a494387e701f2) (ReplayFast.packedGroup 6 0x14a40a587d90fbe1f743d287710f26128c3f9811913fa060c3c581b718be269201cc0410c9a06547cd91672582535c31b837107120e04466858b141600e402d8627126101865c38a0f14222724851863f072e185202dc08b170e08c45078a11139227640a685150fba1e4c208841307be428c232914f13f900e631b916729ae162c0ca8a0b0cfe3e6c5c384c104ee0a9c1188a0f142227240a6863f0fb63fdc41187ed0cce4d3434a86db08ba1194294831313fa24a41828b170af2068c4df40219f3600848088039050e03e426083810c9a030c1f98389079e06540209157207e016c29d933505a2528485484bb0b6e1b343688287018602fc6cb8fa121aa055c6d2405b8ef234f47698ed10802272201cc021258216e401c858f018201ac1208b5506aa0b4201cd0c71efd00860248f7f004203ec1ea4021804201247bf80bb0702215a010c19d189a012402080210072016c7bf82ff21b2024202dc04900420aa450540398092016c2d98385079e06746268041074640447bf90bb217a00e45058061019e45f414d406194161a3c164820b04aa256c3f78061030645940888fa10975018608a8cf309ae108201cc0491efe436406180c1217a42ec8088029004e067425283f31d4a082c1208038804300840138168807301841648095022a00e406fc4d70bb102563bc8039139202540498e87080215646a8875d1a5900e669280df1e4a36b401c8d588123024400340df9d523ca42e38f20812b27f44e4809308ca2842049ceab0b8a3c8a048d3f71dd101d63228641140d01be15487790a763afa030c2c30599016e0248fd080831a8c0208015092e5084085868505a216ac7ec4041a8aa1a8c86f86cd0082016c8548b07050e16d202dd44f21be1b34020805b00923dfc05f82f90259016e2de85b707120a1c05d8bcc8083515435190df0d9a01041ed8389070a0f74228848501762c1c4668bcd095e3e542db404187b60e0486f86cd289e4d8425d85b705f248c442b403f8242014c165403d88b2035a004c611038a3a52003c007001238cc01f8c89191a051c0d28d8921d6010401e81dd1faa2b3201ec007001238cc01f8c89191a06940a38d89021643ac02d8e21008210c435580611a4e036c01e8e910ade3a4c1658b03223a3e6c7418e710bd635ec74b8e8b05061bc4746405b895a0ffa020c0091c6600fc6448c8d028e3624875803d1d22001c03a84750082016c0428e3c80b701bc74180091c6600fc6448c8d034a00f4748807508ea001c02088891d0209f42b78e930ab2051c6c48431094a43ac0308d2701b6016c7108ff909e63a3c95183f080eb0024719803f191232340d281471b1243ac0858b03001238cc01f8c89028e36240038c8d034a075c0b98e2102fe05840ee843121d61aac0308d270062036c01e8e9106460d1c65e8f131d1e3da474987031d16108c80185b3059501be0048e33223a01060048e33007e322464681471b1210c480490ea807f00f474880091c6601d42b78e9300de3a2c02083d31d2a3a34585877d0eea414c85e8d89007e39ba03ac0091c6601d48298d8880eb00f4748806f1d1600247198007027612846e881a51f0601d436785250a3e05dc71080911d1e17c465e409180c2349c2028b5716b2139465d8e931f221af203ac119001238cc09d8dd11f062c3c0308189095a454a030c0091c6601d40be8d89028e018203ac03d1d22002471980072022322404881d7191a051c6c480ab08ee01d2048d0111912016c01e8e91084a3a2c0048e33031a068c0d481a7034a38847498e891ba201f409c8d89226602ac74183fb083203941408e8f06be1114388856c80c34044644403d807a40440304075815a3812030c03d001238cc0488d891fd205f4055800700ea069470290db03ad00f6030803d00eb3234644403d807a3a2c003828680c3002471980610862362404880091c660694097801500e901860498061001238cc8a98305034a04b40108345149e21aa049c061001238cc88e89f9001238cc0d2875a8123051c6444061807a3a2c69380091c66001c1438c890062024c0b08c8d078e051c6c4843121d602540308e95289e003c04889b8812b12949518e8f25b23a32030c0091c66024c003803d1d160a1c64481471b1205cc7108c8d086243ac35584a502160f1c0b08d270062016c741807b1d1a4b647478061095e124c5768e93059653f40cd83fb19c24b2c74b406181123a34259882900c20feca354093800e00f47458287191232340a38d8900aa3df2048c45d07b900f601e8d268013001c0a48c890012374409b90631b1101d60038f7e808710241bd4009801205146c44041800e01d2004c14919121f9c003c0071912002469380f10491002637b8e9100123a2c01ec6eb1d19002602080bb01860024060803d1c6622b40038c890dee3a4405f8c8d028e3624033810b096212bc835882900c23a32020c0090dee3a441fd840108123a3ca358e8a807b2bf4003ce8d01de349c00486f71d2200f4745800707f61004a358e8e800f1bdc748843d01ee38cc0778d270012243c05f902b0f321e5c80f877f0e0a311c6c48041000e0e6425284ab11b501060778d2701ee38cc6238d8901b202fc048804302c2059427084911c4100f607b8e3301de349c37b8e9101b2102401e902b0f321e5c80f87770e0a)) (q (ReplayFast.packedGroup 6 0x10c0498a8d049e2a7c1ba81c5129a04e450240438012010c24987428087009400a803f0076014c01a86a9009a015401780ad28da1a1430881c50b06010c11880b7011e130a05bc1c50c2214ec4ec8a0513720ddc766408fa08a1ffc7968a9680870c0c006831312ea25dc4bc86410e750096004802502ca0482012c00919c6010c165803b006a47a40124035859600ec16a8034804b010c165803b05aa00246719287005e3e6c6068da505ba4a14012946d0c220714662808f04f21b4431c9448811f00ec16f8da5250e1f94047809f049e272204fc137013e0fac71e408f8bf6430a021c2430012338c2709287005e3e6c164820b040618440e28caf1d7a03940218b4504ca35040188e1b005a33146d29099020a38bc6f98197029e1c9c3848803011e1dcc0ed817e80870b2475e8f9b06060c24759810d04fa00b4219800703ce08cc3a3873d042e16fc03a87c48013002416480430c22065485782908087002401d8043250e02dc8f4946d198a0f2c14840b7801200ec02186a9059202dc0878f9b29022b947fe40b78522002401d80430d524a1c2eb83ca812718e41558b7704f1017e4db846f1325010e004803b05aa0b2401ad287052e00960178025038a183c0568043006a281c5048a7113fd00d6056802f0c1e00940e280431c32193c34886af0ffe1ff47fb8f3f00ea39fc01a9437136900d634886af100a1f3476b8cd51d5a09fc01a8201075630ba021c64f12b21de449e82431cfe3354756804b18ca484a012c60f0b2e065450589b914221de432785ef1dae39fc66a8ead04fe2b62004d287015a0b2c029802500122ca46d2901300be082c5bf4009804a4264165800903de014c0198025059600240f78053250e00bc54d85bf0d520bc418084dd18ba162c2ea81c5168a442c77f8ebd195e35046f98eed1dea0e94717828301ca01ec1ae8197016d0096165800903de3e6c08e8f5f004a024402140339f3600ca048c2cb03de3e6c037809314c639c4355860f038a31241d2864f012226ca049c36f16d901be54d82e705d6298c4214043859607bc0298f9b00662a6c531874280674e0c0918742804b0b2c00481ef1f36014c7af9287015a406c0568b29006600943a140338c1e2b2426c8d6e80130b2c0299287005e3e6c056830329f20c245928033089a0434021874300122ca47ac82a300be214c391806e80bf18440e28ac880130b2c0178f9b05aa39c430881c521823acc75e8d4105ae0022021c2cb005e082c936834a805f3e6c0568b5d0582417c5fc802f059a0b2c029826904ba082c101830306122e0430881c51c7a043412a8d4101b200b477c835b00be024c2488161071a3bb41dd837509ae010a049c2cb059a014c7cd8203021a36dc3278eff15ea501a02fc2cd06120434165820300a6418401f402f815a0b047cd905f17f200ec14d80f3005e48bc30881c501fa0c0c16f805f05922d740a1405f815a2fe47cd905f00760a6c06082c101e6195401782770c720c24168810d245e0714308830305be0b7407e825516ba0e3402f824f057e304c161405f871a0dd4861402f807602b41608f9b04c2097411e82d100be0c14086802f0c2217843078055042a19e4090402f815a0b04130825d05a2017c182810d01262fe47cd905f00760a6c0608655047a03cc07e825504862d7414682a1071a0ba415a802d07e6093c01783751e2a3c0472c8d4d19823c640738f1085d33e6c05682c104c20974168805f060a04341468bf90076095482f829b01e608f4150838d0126030432a8b5d0032386c61a83f50cfa0b0c2c88a9a85870b0ca0386a90bb50b0e1c685d11e310a8616882a10032418470d42a1998a1662146c8e91e762952049c5e5038a398c474405f815a2fe47cd905f00760a6c06082c10caa097413080f301fa036412a8b5d05c20b7416f8301051a017c0e2800f25d6282c3bc880b0b860f24049405f815a0b041218b5d00be17745ae807519aa04f470b428d8c2217842d1860f16a21a1202fcc7b1c62017c68f8e6d1c3e39a471b8dc900f611040cb9213051a353a14dce3d16a509565fc905f020244bc38993f284932fe4a5d41db815a15cc373935908fe3d6c0ed4177862205da115c60129b1079622587c10fda1efc79f86290c8a4c7c115934d10560c6433241dd8cca1d443f541d78c8a17b4a1741a582ea413a0cfc3fb0ae90106303804083371804306418d88ee0e840ef418397e616da0bfce2f0f3e392a0bbc5190c661bb20b4c23f27e505960138f74827331dc5074137a2ea5374036412d84760d3a084c6410a4a18e4084411184760c7c18340f98c6a07cc05484e3143a0aa2078c45d154903be3528b4c819f1a4484885ca812b225c3c1407580ea426a046c52123710186156830d065a090c16582c103f63064571405b887626ba01cc64d032a010401c8a0f142227241508a0b0b1218fc02d85b90d0619fc4ec806113e6123c2fe814b165d018632681950082016c2de86d113b21b342dc858d0d06284401c8f9b0a7a51bc4fe814b216e06544e485150d1625e448a831124760b443988119281d016e020864d032a0a84505803912f227241b889d90d16016c0308915142207941ef914f1b0a27f2030c4930a3e055ca37405b939214541b88a0f142218fc2c4897913e60184851848f080617f4045808d24de) (q (ReplayFast.packedGroup 6 0xdf419a436f86c20dbc0ca81fb016e1ffc3a6830304621fa4079437d855a03ca1bdc56506df27fc50380b70d1e36a4079436186a2267a129c253069a090c2cb933505f63a8c8ec425386fe094c1868ae684a7003c05a86310f39067e0cf81fb2a0608d4317800f06c2094c1888ab884a7540c485819f03f618bc11a851109a223c41294361aa0608d4007862f06c22474347851109a223c46794361846a18bc0cf81fb0a32094c32484d111e10d7e1918db282ff1a640bf4101820211fc31c87808447537401641e78446079a1aec9a5122a31044fe431994e60c621add4f3015108ce1c486030b1608cc545435580ae01241eb41e78d4e005c0f3915703f906a65d48b8703e6506201ec1a900790d2e2748304868f34eca59857a868b181c8dd4339a9464b44139431998ce05246e4401b85fa006a183d1530ff612ea135c4931e7908562d88d7a819709e406582708273404487b827880371b8c36080ad0c0e0c643eb8f0d0ba6193c37190ed042a1b0405686070e1e07ec09c801b060e0c644ef82cd0fae386c7e686450bca3d34a7e8b7d04d60c4c904847284d71b8c8768fd5158e1f5c38785d3184e1ba41a98df503a609ac254856b16650c6638781fb042a1b8c09c801b0d8202b430390ed13be1c3c0fd82150dc604e400d86c1015a181c4e289f4860f1c3c0fd82150dc604e400d86c1015a181c7ea8988842b1b8c36085e50ba60c1c056870f0c0e07ec5d6821525da2ed210ac5d3060e1b8c3608bb70bca1af434687c1042a2ed2183c4c50dc643b42e989e0831b18d40c640bd91c602f45f442eb98323d82174c10d02e600fa173cc75028236fa163cc7d0282372a0d2c1a502ea34da161c68921dd0a86303862685371454323429184164f4a106c6231fbd02f63108115208a1a3c320820d1fbe20146af90a10afa0a0428c86f5017a198a146c62901e50a163e090050cb616820c6c38503190a0e35086011f6909fea558bcc83eb0be456a400b8d9a0a14005414383ea162c56040f381e6050a13ec303060a0b3416581ef245a05740298db684ef142c49541a583460692134c3a3082d097628a8adc84af17cc65f42558f720df20c1c30d0305053e372814e8467164c6dd421d8b16302a10bc509239908563108fea8403188420341e78b2642b20edc0471c0d065e24a84b8830718b412b417f8c422f4a0b8cf9b1449053e05f866881e704e44d1814f13ae03cc4c78dff0bd228420a7c171131e04e40a789a282e30be40874139821e04e44eb410f9bfe2842079c0f3021d059626a805a829f053c4f289d701e7135c50884d501e6016a0a1c14313ad053e26289d68287134c4fd413994b6043e26289e481e742944fd8b8f13ae03cc03a936e81e72e3c50486a31f6a17940208a03062a207c41387c10ee21c044e3852108ee2cb40db91f900ea28344bb8639145d039e5c78061a8aa132a02fc58b0c6e459c0c18a8a80b70a44056899300be26c403081fb136e039c4be88bb0d32132c02d94550bca40c44da40e7936e01840fd805f1362039c14888510d4a0be45a589a91452046408f811d136613ac24580f3118e01744d3851507c226d2079c29105f24bec02d406f85de0bc40f6806f204901864db829127a601844b280f3134e017c4d8897d015a264c07389b528fe190440f8ff724ba14c442240f380c2259402f80e705224f4c4be8699015a264c45d89b10f3608c47f989b480c30a449e9897d015a264c18682ad04b626d202fc0ad13260a4403093d3136e25f407989b3021e259402f8137861a0552087c29101ce018426586a310a22d540f98f6f024d018614880e7015a264c087820b12ca01842f285af0c0226dc52080b5280e119a030c851040e039c09b8f5f015a264c105896513523cec4d3851500c226da09bc20b12ca0a4417c84cb026e515405a89b7015a264c08788bb18c104de14882f901e626cc4be820b12ca02b44c985e5006a26da087c68b1351039e087897d01ce4f4c148410f935202b44c98903021e26bc0df85130d16358c0568993062a0b54481810f135e06fc1878291136e2e6c31480f31361043e4d480ad1206264c0dd82910dc20c3c3458517023613144d58d0f135a043c4be93a71ac61da430f872d0f461b4c0b891cd0a42102c4d3410f950e0a42073c0e7021e206c4d8410f841628ca073c903021e039c4d4410f815a06ec4c940e7815a264c07385e5120636bc3b48291274e03bc4be40e7815a264c48181bb015a264c481830f03f60a44073820b136226d45fd85130a3226bc5cb89a681cf26dc073845e820b188c75740f38c0203cca5286cd21be132a079c97d0d3226dc07380ad0416264c02f8965062a2f52073c641136903967cd8e5f280903663ed87f0817b03b421f821c816f003c8224091956e0c54582408f8b1202f2021c2c7171900ee3129246806b1a743228315067100ce1c09262805f13d4342402580120b3401d82d11f36184430785b10b5e082c103946d1922339400482d10c22081ca5482cd0076183c2d285b1041617941668f9b02461aa416883e5015a51947d780a91b820c9c2f1863d20723bdc1dc81b708bd00260048025023a047c28f802f006a3fec3a1402f801200940ab8c35236e047c08e8f9b015a0b247d782030a620e440368091086600ca012c02f015a009400a8053009a) (ReplayFast.packedGroup 6 0x23d430e80dd02c1029628e84fd02b613ec43880010c7246e404c883f11da0c3c28991810a5e1ccc46a80a509b622c2052c8c50d161b2c314804111e502661f6851d0c7201e4040807f0c42186499386411fee0c4c3f68c0d014a04bc1c38099086e154422e823b2746199a097c871000218e48dc80a506c201ec097843707164f6c71d412f88ba2bdc3b0866706623482036c0a700f2055c7dd8d6d03322b3c0e483eb0999004628f8157236e0afc56f823d00da088c97f92a328610006438836100220002080c31500fa02048cb90431f9502ae18a888a8003000405440a380f601fc47c81831145018630d866d0d950156350933080a31914079404585f2342a005c2b5031100060b180450002014402a8aa30015015603e807b00fe02fc06981511a1235b445f8304801701140b1800100a21494070807d00f601fc0058d091a2635b40c4823b1636401c68a834900aa0cac36b8d0c80ab4f9c956936880170004022807b00fe002c180926d1a5e3c146b38d17027e33e2005d4f30016030406a81708017054c022816300022074070806125c2418405180550015018603c8153069e0144292881d01c210542278b31197a19d43e58101055649b40298b1b180e4da427c934125424f9c09a86a10d621acc4328f330e3101460708079010201ec03f92531a62066411d8151060240e44f18d471aae3d94055400180a2011403d80610002020409792ad028a3472097c04500f602040cc807f1a620c046a3815102c604ba030c163008a020403d807f00a234c40cc830102a2351c030812f80f6020403f8d3120f2154c6ab80ab8dae3552030c0450332020403d816300fe34c40a98151047608f403c80c3056a01ec04080790032018455388650c9e45841148d2a80c3020403d8199089a3474526812f1a0604f48318c3080a3058c1fa839d07ee0dac9a093e7149e0c140b18061015601420b1c0450a3e055c0c392ad00f2055c0cc807d00fe01ec684823d02c606e428f8187145a147c0ab94490d46124c342416390c240da050c2c90721011602280a102c6029c03e808100fe062c46f817511d9062e0408247116a49ec45c416380fa020447788e7232e1ec43d987db104a0c14184831304c63e8c36e8161843a2192050c0450142029c28f8079110a5124111849927ce14c2022c1570142029c040815102a60584294855308b215340b180510316091c47c88c90c4a133c9ec804510ca18149ca424780fa020403d8a8903621e345c588e4831701e45538bcd10ca2df404093d911f223cc232848882c701f445b88ed11de08bc46f416182c201f4040807f02c623b447788df02eb18643ee87b322f6273a0b1c179014e01440b186a302ea23940d888e682eb054c050807900fa020403f91970a5a1ec475b87910fb6098c180823d22e23e8c58b8bcd20d6049a0b1cb4b015505860538b1304c6055c1ce83f507ee03541b593e71eb102ae28881610156229a0b0c08100f62a240d8878d1f7e4b72055c07d11ce224455d88d880c3020403f889f11da23bc30c87db104651fc44681570d4a1a6a028c081117a22e493d81571169011645788a9116206c44db401180fa020403f80451482004413380511c4e05e40ba8d8d028a38e2028c6e11902148c02886e119022904133824700fa01fc442806109ee51ac2a1853f025e36c4712807f00fa388c0558b8f10ca193c71484ab0bb2170446988b311aa128424f833e815701f403f929d028231aa030c6e10a4609bc03081c9201e0b42030c5230dc215ea008c6e11902148c0088acf02ae058c3708050802301840cc8a4104ca1b8429180110af605cc168401180f6020403081991482098469c82430ab205840d783011a8e1d6468e81cf0ade00446a98d570cbe03ca030c52300c2061c0e781c90a461b8411d8299197a15da030c6e11902148c0ab8051967e2c742bb404586c2018429186e106da0114a4f80ab031601445e7418b8a46020403d818b0002073c1438147186102ae37092a906ca4e6c2bb404586c20db40308b4b1482148c03d8045031200048a9807b015604ec68040ab89422162022c07d00fe01141b7817501564be46b9814718d50dbe29194a7237a535415c40ab80fa0204055436d8dc2321c1b740ab98da051c6bc406194821b841b6806101560e1454c841b02e60662030c36d14821b84030838d06df205c1b740618b5a01821b6c36d00b6135442c43858a4605f4214437b8782016a1b6c5230dc21ca4055847707ad02ae3708fd70a461ca408f80ab070a05cc2c0857b144e0dec0d788a509ee0db43a9908c815702ac68d438580fa01ec0c38c2521d6050467b437b810201ec68e814918610dbe040807b00fe21fc45088f511e6060c3a5861886c3006c43842398a26144441941b1810201ec03f8a89233a186201fc36114164f4c5a580530d4a0be41a88f9b04720dbc1018a9b05e60bbc0d8810b005a4a843b286cd0d9e00fc37081f5092a4bfc1c2830902f209d45fc837a870b4bfc1318301030e4ab41bdc553269500fe1b08a0b06de1a949e9820316960be454d82f3021600fa1b7c23906c2282c9e98b4b00a61a941088ea31f4a3ec49c8836f19c612421b7c6a505f2231c97d80a884730d8450593d316961a9417c8f9b040e050c11c436186f625cc1b080b7100e1dc4186836f0626))))) (q (q (q (ReplayFast.packedGroup 6 0x15da09ac4df0a7504be545858b0421045e95e8338820312549a540f9949e451206ec4db13d102ae0de81bb15f102964de83791399028e1ad8b16813f2f945c78bda81332d9c4b640818572075203fc2651d4501f6228830a80f7054c08b40798002079203bc68b221101b6948803a80cb0c7472b4015858e04fc0a48c68800301940368015117200043ff878f01ba2312000c0a500010056032800101320cb400a82a880db01940008099065a0aa400a88f90002026419682a90d5a01ec03f80b70ffe1cb43a68183110218e403688ed0dce46047ad883e80db000404c832d055201f403f80b70ffe01ec3a6818311021eb40408077107e01b405540778002026419682a9016e1ffc03286291b5e2312032c00101320cb4154806511e602dc3ff874d0146159444040658002026419682a900ca1f6440080b680cb000404c832d055201dc032800101320cb4154810110ca01e403e808100fe23d445e81950c4a02dc30d87ff0cee1eb47a488e7088e51b2032c00101320cb4154810110ca01f404088f5016e1ffc3d6946d00ca027c4734065800201e407c849b09320192080c08100fe1872078c6210fc102660008099014b02943578115000102963478000813321343ff8ff7013202947d140dd810201ec31791b4814b1ffc3d680010aca06540fd8207014a239c06e88ef1106000434388f90152412442040dd91060004343807f038222f40d5871b1081029603e8081013f45ec46440998ffe3fdc040807f0c3221a203bc001010201fc98780b6802b02dc8c2918680030d844268001002a01dc187807d00f606ec04c8873274e1da4396816d0a2e21d204cc015000221c417c80990bd221f204cc015000221c417c807703760c3c03c807d0102460439587311f7e1dbc8cb84c9066e21ec43c831304fa4022000c077037601dc187807d00f600040b6851710b10006398876f0002211c9d38076800301dc187801510e200041b0807900fa01ec03f86a501e60ab40c182c10e9e1db419a831305f238ac17882ef04fa4d6a03bc0011059018617c8f0c802b018400a809900ee273c46f8361113e0c3c03e808100f6123c0dd852680ef21c43708099002a01f4040807f00ee1f743d980dd013e0294286917b01e20c3c979930d0c4223d2078c3611129029600a8361010201fc44e88e3061e4c3428285191ef222d204fc015013221c437080770fbe1ccc1b080a5113a027c5af88b4814b005404c80770fba1ecc06e87d506c201f4040850d22f613b4337889511920c3c310880c80ef21c43708015010201fc03b80dd0c3a02940cd886481bb01f404080ab91ca45ec46240a5810201fc0554077810201fc7df8077014a02ae30c8fa2814b00541b088a311ca23cc187850d0a1e23e203bcfbf10e21b8400a836100ee228c47288f9061e14345af88b9118a1a2c63f407790e2020403f861d00ed0266000808100fe02643d887db107e18644204099802a000441c807d010245ec41a4061802a00041b0807d010201844188839232e04043d8882f0fb621c40008291107a461c41f4061802a0d8403e808100c20c3c44e91970f621f6c451887106c2020403f91870c3a228403bc22b10c90186289801506c201f4040807b00c222748cb87b50e6606f40b640618a260054438807d010201fc8c081bf0e561cc47df876f232e018414888e3261a2392030c0ab066d01163448924802b000400a804500ee01844348001010201fc30c87df0fb61ccc411947f013220b404fc07d00f60c3c28c81bb02d9026643888b7150e221a030c239013218840d880611065026641f88b9230245e48b84077808a005447c8077117a21c404c8001010201fc42088ef061e146428d930d25a623d204cc6e111dd01de000823900ee2104030c08100fe0c3c8c0872f0e661f6c03040778c4a22f2022c01506c2228c44988a706c2000441885190c4a21c4040807b00fe186432081b10fba227c3c986e10a36343c20792d31132117445086970aee161c4b3401586c22134438851d000218e48dc80150d06126c24c849301ba02d402288ed11aa14bc34b80a4808b02d4040807f0c3219043ed8823008a0c3c41d8bc3106d0116040807f0c321f54310818f261a2034189868b181a460c460401590e2147431c91b9010201fc04c801501e219ac33986950d322194097804523d202d444791ab1121011604c801501e21a6434a8865025e19cc33588710a3a18e48dc808100fe037405a91ab00ed0056438836100f201f403d8027002a00a40ae8bdf167a471c04f804481e3026429488710a3a18e48dc80b50002020403f80a5108223bc47c907d01ba0c3c0df8733261a1ef447a80f10acd0296040807f014a1bfc30c40a5907e23b418781bf02790266438851d000218e48dc939d09f613f41f6815b01ba029409a8099107e23b418781bf0a2604f68c0872b0e661cc479f87bd0ede1b644078566826b1474438863923724e7427d83ed01ba01fc33586730d2a1a64432812f016a01dc320838280ef21c40008079107e23b4447918100ee1ccc98c88f2814b147400088710c7246e49ce84fb07da037404080a50d2a1a6436a8865025e02d40c7883f11da06fc7e99180825f21c40008079061e20bc5a593d300a613aa06ec871000201e4040807f108223bc47c907d061e144c397930d0fb6) (ReplayFast.packedGroup 6 0x182022c1eb01ba01145c786050e920754055895515622c045f08c15102a1e243b381bd178902ae0e2862903d601143a480dd171e075434480b5121202ac4cc8d63130901160f5801b03d607540e28045034203c45cb82da83ab0714022863903d602347ea82f90d4a4f4c81181fb03aa27343b286e103ca2f8425f82b71789079651489ec83ab06440f541c5811a27aa022c08d008a27aa04fc5bf0e92181404f8afb182a20543c48767178206f62948f3f276e1f3a022c1bd0b4e01140d080f30c521a244f489bd13da119436241bd808a07ac3708fd7003606847c780f18d1203cc4cc8985102227b2077c01904120e54168804707b501160f580dd171e169c4de81eb01ba2e3c30281a1008a1dc4078890913d203bc60a898481e31d244cc40dd80b613544e640bd94d627a204cc09913e1023607981bd041602f40d081c5011a32ac32685e50c0e252c5d08a0b0ef22fc434580f10c42270c3f6823107f21992046c1bd038a18dc0ea808d01ba016a0eac0ad004a24e20e2c1bd038a075402d8025015a08740f2820d139908762f285ef29b227b2106c68b03421f8440f81bd03d608ac1068b6f151e20ac56b420d8d16118c1b9829b24ea0a9c0458a8c83d702f44f941d5817a075402089f283ab07940ea89cc83cb18843158b7083ab06f40e280bd03421a2c37687a503aa181c2628bc683ab18dc8d98f4102320dc462784a2837b02f44f981bd0342181c02081d5284e1ce453380b503ca07ac34589cc83d7276c3f0881f03d62f747068bea83d717344f441e5816a2e7c5e28bef17da096434586970d2507560de804103ca07545cf84c51789079617e870f040e2d6c16641d5837a01040ea8995098a2bc20eac0990342075451e893516ae18b45a1884a83ab02640d089090c56273403b8771109507167f88b570a3225020dec1a1036302b401280f3130a266404c825b13dd06ae3119436817b02f411a80b70d1e06844f78da91236083205ec1a11e3a0e8c0d588e1129e02f45f341ab9e3a15940d58115208a1ff479f87ff1fee0684533895517de3f7ca1b8b73284e2fb20d5c195040e15945ad8ce50342299c7ef81ab05523e3c0e082da83571594a08946d0132075c01f41a1835627ac0d081b113e506e632092ed02871f0c0a141a192120c3c11a81b9059624ec0d08afe837308d405b8909061e0bdc580868f1b522bfa0d8c01b13320c3c48441ab921206c40d58565258a254c5f8830f05fa2bfa0d5c1b90356242418789f3258a0bf44cc41b9921206c6188896c83573e6c363868f032a159408a820f040e1abc3ff87fd1fee3cfca1b81ab025e24241888a49098a295a0d5ca65062225420d0c0b70ffe1f0408a81fb25da06844a7830f0eae2bea0d0c6c7016e1ff479f87ff1fee1594103943719ca51b401f419b8bda1f1a0ccc1090139064642f8024831f29845dd41898c9606220c5cbff0c8230020c4c645180901b60368a7c82b719040a1c7d910424eec2bf40c9a0d610d2062c0c501921552076c19120b1033e0ad8024818f4d8c0d0862d03ae50ac14082af087e031c18d404b8c8a179c2c2862905aa02dc067936303ae40ec595880500961f3437a873d10ee50ac21e80ed0285060e2c485fc82eb08143f1416d8a423bea0b1d4651b85058634387e082b708cc93140c78ec6031a000c0010a65050e0009214826b00043dd40c780021c5a02bc2cb0c0633c402b84530449015e2c58603237e06741ee4029823a2402012c05b000b41dc01282f9000a0ee41e581350052050c61c8025000a0be402b83b9079604d401480c7188a15cc0a28c7482870b44063c2c90bc202b436686d1046e031c64e4029800a0f2c1dc802505f202b401482c90bc21b34368823722c6031e308819525a614ea014c0250052001417c83b5018d00a600283cb00ae009417c852102b600a209ac0050796015c01282f9074e050c16881350a42056e30885af0b4a4c5c5608742826b009400282f9074e050c063c3cb077202b43088249236604d4063414387960ee405682c90052178430882490c6e065429d80c7a2c6327a02bc02505f22b32014ca350c21009600282d303d5001600280570d5200a406382f905c6009495f40c78b161aa4166906b199a3e6c569402980ae1aa401480c70286175c167414380520be430840c78d520852014c0571d9e1aa46ba8005038a2f2c17191bf0bae031c6bd8028818f1a0c063405782860b4402b800502b60b946bd415b859a050e02b860b04d235d45e5800500ae0b942eb40579aea00140a181610012056c168800505ca41ac16f8057040e40920adcd75028600140b0815b1795058617c86bb15ea32640858b4a8287183c2d893d2818f2a841684029a9b2175c168400580520be400482d100520be46ba80c70d520d040a180050cfa0c640568b751e9e15ca0a1c20b0b6600a417c80c70d520d041648d75015a19f40a18a7b1ad211fa0a1c0ad0cfa44e42ab40c79af616ac3428d7b1f3600a417c870b0e8500a601486a9278a3e6c1658221018e1c341c940c78d5208841c981430e8500a66ba80ad02da0bc417686a50596015c1a0921d03da2bd406380c101aa058c860816100523d7c2ff821282db05b435282f31fc64f4a0b6c0090599058e6ba92c5000a2f2a0b0cae50905056e007861280b3315c02c413d8a46)) (q (ReplayFast.packedGroup 6 0x2bc11a80b70ffe3fdc3e0800f0b2e453c72283df0b062afc2ce813502c22484515892282c308d400780f3048a244209ac00d046a02dc3ff8597157e058428b8995100e1dc47fb81bb067a03cc1568a2b14a102be09a8a470c6202ba09ac13512d213144b541358ab203cc1fd823502c603ae78e83a3016e201c3b888050dea003c4ca82a517c63cd462f828f088203ac23481930f2a215409a4163801a165c11a8f0d0c6202dc3ff8f1b046a02dc3478da9009600fc35480b7100e1dc4496816306260a9208fc50915dd02be0068235016e1ffc65c9374801b23f405782cd05a20dfc36381fb207600fc35480b70ffe1f0400785a106e216742c18f9b1e3a02a40068faf28ca05442f1811f277a153a08fc37f0d520602057c11d1f36047c1bf80af02fe00b478e86ad03423f1452f41a18b2e1ab43558a6d20d6003432c417f9f363c742cb802b02d20684182830301520544540817e834305a40158f9b1e3a165c19480a9013a05fe006884f072a02ea057c11f06fe1b1c2cb82cb03f608440f881ed1d4640ec057803f06261aa47a140cd834e21ac43340b9958a2b0c5c28a9280c7018c2918efa80fb2eec5b1818f04bd018e372852300c640440ed91dc80c701f4593878b015a006c18990db249603342f28063017240f422e845108fa0d7c079899102fe283a066c07d164e1e2c0da80ad0036533c92580cd184640f452c884e819b01f4593852303a203342a3831880fb0aec15e924b03a2148c8be826d030e40f403e878a833f0c545b541439f921a7a004c0ad004a00243db40118a3e055c8db8c350a62107c11d80110a82218c3e48e3c826f17942ef412da7e63442091c637040a08f4a2391d9043d045e29280a7011a436c181835b025904261018cfa81bf02b416682e9202503767758ee709ca38b205ec50d0a1224ca05dc3b907ae016a04acff70f82161c10088d080e72e3c4f0406b827636f2010c64f214e1de470b401f85f64cd417b90c1278900663418122801b01ac793800d003212ec1718e0f001e193c06f8f2b00d63c9c006801909760b8c7078493008a14dc327868f0916129405b87fd001e0b5434383a31e4a1cec756828b03d2007c04a839e803f01ac0078f27003212ec171800d1c1e193c75680212022356400f80f3016e1ffc7fb800f05aa1cfc16b814c803f158c0258a0080333c9c006868300d614a425786ab016e1ff479f92e7118618f4189939505ea48b4181400d80d63c9c01086ab001e49cc25c92890a520b8c00688090bb900362c180191efe03ec1ea837106d216540fb8ccf1f564044007800d04e202dc3ff87c1001e0bdc55f859b01d229d453c801f14ed006600b80190b2901ae79386ab0d5a39cc03580730c12448c3418a6d0176431c55340bba1ee02ec55e40738b4a0652035cf27251239cc1e986ab202202f412a8073017601ac07b812301ba02fc25d8b0702121ab40ca81e70c11042624982c90e16080c0f7916519b1037679382df095e15e45ac82f701ba1c2c10180a9033d03761ad824e817b3c9c94484930d564d540618072814b43dc168409f8c522d8204cc01d1c85011604f804500362662022c0a513d6026404f8045045625b418681b08133027c04c83150d320114141858b0c0208ac020842f12da02f44e689bd148a0c34377409982122612022c109130a037419689ed01e620ac32288230dea011404c813712d9011604f804503e6189c15089bd0bca107402d4109813e0be4012810919ea0372084c045013e2d2c08e82f9004a4f4c352890100ae03764f580a593de011404f81170d4a165c052832d004a0be406e8df1139a26f417c8379032217a43278eef09a64d12052c0a5130a011404f8597065a1a949e98b4b05f2047c4638109058202647d290c125f6532405a831305d60c344b640dd8a4a18e405380dd01923db41c84117930a02960d0830d014a0cb404c814302121a2408b93ea834302944b64143814a027402240a581e6029402283150d320b5419689bd13de19045568231170249b2052c0a50a2a2732052c3fb013e03cc0d089db014a050c2f285e713da1a847da89e9097e27320a1c0f30d32165c1b189ef187619040a141a181e618bc1fd89cd014a068414289ef103e51fa0d0c9cd013e1794a2a84d313d1045e72989cc821318c43148a68820b17bc02d40f189b6016a06ec0a70c722b4423b83e8813f27cc06e856513d603c44f789f3013e0aa405b87ff0f82045405288d081e327cc347809f01ba0aa405b87ff1fee1f0408a8045020a27ba06ec9f301e6027c08a80990e7e27ba04fc09f01ba27cc1a6804b016e1ffc3e0800f01e103764f9809f069a02dc3ff87c1001e0374078d33503f64bb45f740dd93e6027c1a68597008a21744f680f1282217dc06e40f193e6027c02289ef069a02dc3ff87c1001e4bb408482b281bb1aa417d93351cae43041898f42813f27ac022809f0157492c1d7409f813e02a4022409f8aca27ca03dcaa70bee01ea037c2f706a20c74354806e800b082c5aa81ff0c6e0b2c0028cab0ed608f4a238297022d017e301805e800b016c05680050d8502360e3936c80c30ddc02d404583d6006c04680dd03d6242403080ab013e1a245c78045130a26644b689e9062a18c4620409f813e2aba055c08d13d601840d08bc901e1018602281eb011a) (q (ReplayFast.packedGroup 6 0x18e456f82bf01c600b48058008804301e41058021007211f403c8637046e04140b680630dca3ef49698569007e07ac04f812726c207a410c834b0296060c0b0409f8c6e3ef41c483cd22e624c48b38d5b119a05d40ac8b34807301e431b8039043200fc04f858903d6042c15e814f04e60c4c11886950c2e1f6c4118f36821701e431b80391f7a041408581d1167a15e2085c1d3039613a47bd410580f2042c10581048217086401f858900f205b4294854504be07a40f584e702c10416010847500f205b431b86e50c9e042c2c6810522f9042e23a863729ae16ec2818381020b116c137824a804308643078105004100e61058078804301e48b380f503d6193c6d680ad24a24b147a2820b05ee233401c810b004101e603c90db184601e4372803f01e6047c110822b102e08d203cc221184605dc0b080f30302090c10c8351022601e41bc80ec82ef308c0fb82190442161434480f300a2058408f8177062e03b20bbc7bf0f821f0c79f87ed02ee4d34331871f03350a961258257253103d600d80f501d9074606b86e5063e51f418140f5803603d408d819a81eb1e2c08c80f4835f3c5c1528f0e81eb074437282c506ae477481e81d10a4606140d786e5144e03d49259032858b477481e80f50dca148c0e88a27249613a215dc64103610ae60b08043025d0ace0bf8f3103a90abe9478a4f090d0aae2f28c231f6a1a94154c98b01e6179c4c44105820a03ca153c5070a16068202dc3ad00b50a961d8805a85430edc02d429b878a016a14cc3b300b50a5e1d4805a851f0f0c02d428b874e016a143c3bf00b50a16267805a850317d402d427d89c2127213dc4e10aa509c627083f484df13841fb404589fa0112136c4ff008909a6280804484cb0fac022426187de011212fc5410089096e2a4804484b3152c02242578a7e01120aec15d0089055e0ab804484ab1264022425389360112127c51f0089092e28d80448493124c022424785f20b1200cc01924e505d604384e8824705d409140059f3600120a7c0c3029d091613d884284731a2452e404387c614d402142379aee0112115c641049506f66d38ba4832b06f40d081950456052c3d5422b860a0c4c11542358336145c0764233891e1182115c1bd034231040ca422986860372112c1eb291d02e60dd9070801b003405c407d801a01f20c7c00d031d08860068a0480430034010421f801a0d720d4c00d03510876006885a843300345054211801a1be2107c00d129908360068baa840b003446b4203801a0ef2100c00d06e907fe0068a3683ef0034390415f801a057a0f9c00d214d07c6006853a83d700343bc41e9801a2b6a0f3c00d283107960068ba883c3003447d41d7801a2e520eac00d17b1071e0068aaa838b003458841c1801a2d8a0dec00d15c106c60068b88834300345bc419b801a24520cac00d127d064e006895e831700345424189801a27f20c0c00d10d905fe0068bfc82c700345624161801a2722097c00d13cd047e0068978822b00344d24113801a2642076c00d13b1031e0068bbc816f0034465409f801a02540b68ba8812b00345c3406f801a02746438a04807f003450740118f520112007c1890315003600882a9001a03cc0ca8207041e15947cd800f00de00fc36380b7100a1bd416a819b03ae0cbc42480c712c501be0978f26801f003484180b70ffa3cfc40286f50ffe3fdc0078f1d01e60654103856512ba3f7c037942700ea00fc5f1943712e901be65c871b008a394c8c7404b84c63dca006c00d1bcd00467dc8011001a15946f34011822a00346f38195041e070400887d703a240f41648af280231a3c5228cb9180633ca006c37f09ae003403789ba801b01bc05b87fd1e7e1ffc7fb87c1001e003404f8f9b00962ee497681ab03f62edc3f18011008a3cbc089811f172500467cd80108097027c0068f9b00960114008d4e70021012e04f80ed03f6142c0068f9b016e201437a87ff001e012c04a8113176a2e4409ac7e3023f29b47b940ed816e1ffc3e0800f25da275204fc00f00de027c05b87ff0f82093c0fd859d0b06474c9768801001a1a1c1048203007e1aa464b80450eae4d5c4a3830f15d503ae820901104f102f67c9804480df01bc1bf800f016e1ffc3e092ed03f6003478e8ff711a20dc40578639200237ea057d3350c72148423b842d098e04b2037c4d713a9008e99a82fb00dd007e0718adf00590036006834d016e1ffc3e0800f003e02bc976401f817a18a4011800d069a02dc3ff87c1001e0b542cb86ad266a504417d82f703f652441088ea323fa168400381e103e203b475986090d52007c72b832501d61d043c2811f0c7a4e14033411f816e201437a82570e4a3ac2075c0b70ffe1f048fe82d5043102f6011800d069a02dc3ff87c1001e02bc9768a7e815f07ec99a402384a600341a680b70ffa3cfc2cb8f1d266a0bec05783e704220c4c19283230046213c8d382f72506541a057c6e5266a0bdc1a9949107ce0bb483a875a801b0dfc0078597001a02bc55f879c815f02d400685970d0e02bc7939097008a0aa404e80b716f6200408f9357137502be0578045046a02dc3ff800d0b2e1a1c07580bd12ae1f82075c0af008a08d405b87ff001a03ac28682c326f2135c52940eb87f602bc2ac8045046a00345748aef023e245c075891a815f) (ReplayFast.packedGroup 6 0x51fc089401180da00440b1842b03a9004649b801080db071449b89968077001405484e300da00ea019c033276200ec03681a901da1a2c001850900660c14189803b001600147cd93b100de07c47b0406f838a18b440693811e7e265c98f80cf043100ce00180ed0a121a2c002800b0076052c03e806f166e00941c08033004616ec10c81f103f6020c1868ae301e5020e0e2824d132d01f60a98f9b04fe002a037c153000603b47cd800b007e06a40128857168231c43d387a101b20862005c06f001501c605f81c902a249e2037c06f000a0274110406f800a01bc31d800280df058400284ef007e0f8c2858221007603cc3208c9300db0c3408a40638d9a0014037404b967a44fa01dc005023d00e61568309060a08c4189941c8007055c7cd800500061a0c33f8b2e8007002c12780050006042c134830506123ebc0028e0904620c4c34085290352138c01d804b0072177a01dc5290352138c00285b7007317940f882108007002c01c824f0da600140018045183a15c40c3830925ee3eec44483048007002c01c824f000a09541848faf280a0fcc11f8a811f76218c1108187000616ea01cc4e3000a034c12f810b07be115c18291c7007e06a4a028313202a00369d98218801702a4002c03f00160034031803b0602055c0a8814b000a088401c8a4f065647d481a829f24da09c403685870c46090c0b0864107c608bc9118ed11d723a9c29c8537132a02dc15888dc80db002c006806300760c040a8803923ea49b4195829f149e40d400282210c460c4c0a9815702963e6c0d8806d07c64ecc10c82bf03f900e600282210b0e188c005803b001a0c040ab815102963e6c19380390d5601c403e81b1018e0f8c119922303f604d40f540718a46018c31c80a724da03245d98bf900e101f600282210b0e188c01d83130016054c0ab814b0c8205841f185fd2766122c10c82bf173100e600282210b0e00ec189800b02ae052c0068f9b007207a403686410bfa0582036c1d5244206c201dc00b02ae052c0068f9b000a0884181803f03ca08c42c3806d007200ec3ee87b31e920582036c48f01d9002e0058304802351fc0e3400b801a002c0088f4d0ae235b2008c00b000a088401f858703ca14a4008806d09160c24118803b0fba01f43d9827702c101b6006800b0106148c56f806c8107148c2b086f3089215bc05d406d801a0014031800b036a14a41898221238e00fc5cc8309046207ac2ad400b801a3e6c01c800b06260044002822103ee01b41018085010600fa042c00504420de40b0408383820f8c02193b303ae4d9c10c406d801a018c03681b7000a07dc189801104420c24118803f0b0e00ec3ec87df0fba1f0c3d287710f2623442cf865b042e07044ca80c70a160f8c2068661067501b60068523030e061408c806d011600140fb801104420c2401f82310b0e00ec3ec87dd0f4a1e4c10b81c10a162e7201dc61700760aea036c00d00da3e6c002820101060c9c48f4083801a01b403191c680db00340e48329001a148c0c3800d00c60c2413186c280170c4c00286810d060c24118823b047a002c834832927be012a005c03f061208c434186810626004400680631f36001411091c700da020c005849506ce012c042863d0576063c2f1837904510216110803f010a0ae410140858462037451882dd026d012e01f8221043207ac34a8aac801700347cd8309047a012c291800a81070dac137406d861208ec2918639014e0d2447b844903bd00460068f9b0a460c1415f8adf0612088c11d825504d2011413081b510c61f24437400d801a055c0088639014e2074373832101060232008c00d049e055c0368111039a02cc008810b04d203140a74011810a0c4c0068157049e01b408881cd2762001411081ff007e0f7c044907b276613a410c826108aa041c00886810d06088c95c85e2810b003403dc157060901b6006824f02ae1b9c3698305000a08840ff800d049e055c189806d04ce061c80981a700f6042c95690d480f700fc1ef93b304321aa49508e1080db055c184400d800a088401f801f03fe0a9c042800d03c205fc0d8852d07c64f6410c806d02c60c24118823d22fe1f743d982bf056601ec545406d83620f8c29680050442161c344869900da19ec93883050f660c4c4128fca810b007c0068005044200fc320808503420f8c92e87d90f861e9410689cf204e196c10b4085807e190400282210a5a0c2411891a30ab50036006818880db06c41f187af091e031a006c0850296007c296803f001a01b440f87ad28f205640e0406d800a08842c3852d29123f2c0d88313060608c403680c6810b14b40a58085007e08bc26980c6810b054c0a58085000a08840b6881d0dce00fc18e8117050a031c140819882db14b40e094790f621ecc3ed8825007e06c415d857f23b61b7a0acc3e3232e51d44e7414f84aa094c15f8222820f093c08881cd016609a40838044816709240a78044811b1494053808d02ae35b408881cd0166035c132810a829f096412d8bbe8217055c127826c820b083c1cd40e38312027e26980ec80f30434a5f400181e6267c4ce88491336000411c401f9f3618e429280a719020afc7a380e3003e4184064807908e211e40b8809f01ae222414a926c813f0544a7c88bf1ad901e605686e70d4614aa01cc0a70a4a)))) (q (q (ReplayFast.packedGroup 6 0x94056803b0012132ca2a8f9b0592047415a822306b605440b9817923ea032a02fc0030012132ca2a80a880b7189c054404f8006132c351906b009d0136004907700be332c026805b19a5018e0e1898680bf0a6483b804d0536331a027c38d226a0e3ca54404d8006132c004945508fe007e00f80a8807f0dec143828b199500ee83b8025015a2ca400480df159200ec6f58297051e32a201dc0030596132c3518f9b20d62b4c6bd4011897612e459e8044801705cc0ec4009815a00945948003015a009438a8f9b20ee00ec26586b70d6a065c00880090c1642a425c800b1ee6321ca2388ab047e02a427888630067193c03a8014801709241688a3f015a009467d800b008a3334068812704810026001801105a200ec26586b5032e1adc83b80ad004a1c5430090a90bae1fe4004803f0242013402280d3167a00cc82f80931ab61dec0ec94c70ba20b9a019c0030076132c85487f90022002412480ad004a1c5435a8197007e33ec019404584d6471a019c033280900fe0018f9b1ee607e411f823d015213c432a93868023000c01d86b520ee085400880bb00061b4401d84cb0d6a1adc0568025007e011429082af060e0c12022c47f29723dac8e3826b096d00fe0018a411eb611fa008c00300760b2426586b5032e1adc2f280ad004a3e6c369861f0b5e182c85487f90d0a092401f804500be13c4008804f102e03a4079899d131206cc500404fa1a2013a008c2490ff2004202fc0ad004a0abc23f8ce9060a0384a5f4045800600ec35a821520ee02ea01fc209198500ee83b8213004a037a015c0030c0a3c2a010cb290425003616482788013000c16586b50d0900166cc80671959000e0768003001a0022001c00301da0084110800509a60622010c045007e044c34c802b02c203b4079800306f2027c0c480f5004202f401d8216808b000c097805f0442011407a828880bf03b40018005097e0622022c0ed091a00fc089869900560584079825d00771e9401d403f8046000a01dc15b007d00ae31c800321ca038a002c8190041000e07980ed0006066c08a8003046a046c002802b0d16318408f402b86260c140a58003046a00ac345816a805703cc310803e8027073c04d4009898a04ba002c0130056079401f8009007600ac1108689000a08d43fb87db0b0e2e9411883030626087a01dc005041d00260048013005608840028235041e0b0a004c03b132a002426289968077001401d830f033500ee01582210d12079400282350fee1f6c40f8013007e161c0de8697001204ba009c02b03ca00fc1108689000a08d40c981c5061e1fdc40686ed0d961f6c79f87a50e6601140d58219007e00940028193061e1a2411a80c7023600ec0bf805f06e2080c00980af0116098c9fd816e80bf031c10b80bd1505011601581e5000a08d41108689038a064c1878163062a02e2015d2c505fe3e6c105803f0c6e0014012812d195608c410c864f03d600ac189804527d20532022c193038a0c3c0dd85f88057082c31b812d047646cc96280eb000a386c0128cab02460464182810d1b4a23343b5871d0cfe2a34897824520be3dc45fc8009297e166410e809507e6305c72d8e6b18fa06540878e6508ca0ff2004c00d000a3e6c004802b008a018c8d986370416017c075812d03d6193c11d884f06b2035c03283051daa3694a5f809704ae3eda032c065019a0052031c00d00560014084806300ca01b416e8b23285a541a036c009001a00ac002810900c601940368f9b008a0c9c42783591c7a01bc8549157270901be006802b000a088411a806f061208c401f81eb020901be56594be80db092412b91ae80cb0b7c84c4063808a1aac1828063025252fc1248257017a1a145eb859480c71aac17a8a9b017a5084a5f4045967a04ac25d402b800a0bfc59482cb059a08246d291c72026411c109400d801a000e0018008802f055c022400d802e047c11a80ed001a1a2c10c803f03ce07ac91291db1385005e00b858b0ff21c8c124800b1c1231340044017846a059c0af8017040a1f840798769023e066c08a81bb18bd005e7cd802b002e018a015c4970492004401540638d4e2aa47d28b2f0056057200bc6a700ca005c1839404807731049f687aa80233ebc0088033969252fa015c2d119f650147788078804f1a640ad4011804e3ec40f794f9297d003608f83110335002ea7c94bf0611000e002800300c6002c0548071007e1b4430f8f9b295600cc50c81f105820044a32802b02ae0c140818faf06260c9c1708bcd109e00ec06b825f02160f7c83d85e3001900ee366861f0186073c8ab8cdb0e6a14a410c81eb1d0e0842015c00b000600147cd8033143207c416080112956018c05480710da21b3401d83050206501419382e1179a00ac427868504fa0a4c2c0403b8066002ca558f9b000a000c03180a900e21b44366815300762e0c0b48b188077000c01f8063057203ca019c005015202ac00594ab000a000c03180a900e207c416086c3238e16cc2d48b09040e055c06a80e504e22c7c09982ff03e6376a008c0570449000e00180ed0a121a2c00280a909c606a401d87f70dea20343ea8f3f007e00cc005801100da07140c586410d32472c18994370432162c35383031c12177c2f281f10cc901b600180ed0a1200cc01f81a900761a2c4068f3f01e6) (ReplayFast.packedGroup 6 0xa040c6a1000501fe01d899c80fb00ec4cb407980762652039c03b03b101be01d89a080db1814001406980760b02033c03b1335019601d899e80bf181c001405d8076078a026c2c90001011e001945500e5008e01d80228063005c4a4402f802e241a00dc017124d006600c801b007600c400f855916520c14005802f20c6411c02380c31b4a055c296827b1c2604fc733402f8076156401883050016007c594802f028205246e2402f8076156401883050016007c5948c3f18c5002e01d800a804f0c141818f9b047a165415a802e8037006401d82d10062014c181801f16523e6c004801b06aa016a00dc03b0062013400f8b290ab200ec00d8027062a2fda02dc00303de1a8c0208197005616545b4404d80760b4485e801f1652016c0268dc4806300ec2ac801f251e015c594805d0062371202ec03b00b7070c59040578076451a029c03b003e1c52027c03b003e4a3c62d404d8276341a00cc03b0012007c594801906264a3c018804d1b8a05240a28c6320c635aa026c03b003e484480983ff00a635ac0a38c62806300ec00f813b028204fc01881a720260ffc0298c4a806331e48318d82803300ec00f8715060a0134018813b027e006471a8d8305b200fc4c34019828204ec00f81a300a6323c62582d902e604344c08987297e131400c8982806300ec0268305003e1c540008dd7009e068c0d28d0500a6318c0a380db006235ac03482c907fe1bec6e780fd0e6e3784128921280a700ec7c080f7217a0202027c03b1b8a05240a28c631ad6410401f8de10662266a026cdfd0276050409f8d9f1966414c727404b8006529c2bc804b049500b60b280f1139d00a601d897a802f00ec4ca8017003e00a44e78815130100a600f89810076000c0148689132a0c5400b84a5061e132c0dd828d18b241c42948ad1197100a6001803b002e12944ca830f13a203cc1418025113605544e94025800618dc37084cb04160d12011c5ff20a1005e00b80b50a1a00644e5401f80060be400040179396000c00f801713a201040128980803f005c4e880f3139600ec001899503760c3c18a93a719ba1d9c4e98f3f0c024dbca2a863d139e40fc07840178076000c4ca8689002e273c00f82f9130206ec1468d628033000c01d86a30dc2092c124825718a9005e01d8003132a06fc344859700020be400b8a9d0032358a00bc03b132a06fc3448629002d00669848bb8802f358c4c0400792d218c44e84005849e005a000c003000e0094002944f0c0a4f4c000802901e607ec02084d3001f1d7c4e840058006001c00c93d3059a014c08e811900460094352801f120212d459d80570c0a3f040ce8c2b014201742758c4904aa0f643e9800f14de23ac00240198006001c0c880190006001c01192c50eca1b3481182b703e900660018007004a1a9400c8f0d19ea0f42014c003000e03cc00f802913ea00049e981fb282606444fb40298006007c0038023133603cc0008291058225bca4980b518323182013c995132e12fc4cd4021a5da1f0c013401b9306261c25f8980800f0064003801f13ee134c4e9401980061fd40044007800600642df822d000e000400d8a5b00423f1c8e293a88043000c00d8a5b0d46006408080210ca23e6c19582cd1f1606b41658fb100a62da2010c5bf0c9e0064116800700024ea200dc0030b7e006400080290036008432b8a4f08b2129a010c0290006006c00c85bf045a001c000801f2752194407c8020805316fc01480030032000400f801b0cae27748af8a4f08b200b2014c029000600642df822d000e000400f801b01f24ea2016ca231dbd00a600c85bf045a001c000801f1de627749d48003000e006c2af832b034e391c2e38e4c8043001c77984a90161006601d801f21e2030416590f700410006001801b000600040c8800300020c4c35282f105de000c9168029003e07d4876812902564f4c36686cf2a0e48ac0f6921d1eda2d2c06a80531f820ad400c8275254605e486a402980060094352805719ea0b2c5a580292131000600182cb059a014c189830303de0c1408680091f3600044668607179a51443604001800600247cd82cd06260c1408682cb060607bc029802d03f6007c5a28fc100fe090c02686cf009e181435880c91c92016c18a800080b7000c004804f0c0a17941898303059607ec1188075131a33b44c4404f80060c4c165830303f6528c182801f289e1afc8ef868d009e5384079898d0372292a027c003289e3e1400f80f31496179c4f084c9012101361898303059a0b2c0f7805300fe3e6c182810d005a1b4c0bd8e1a803f000c165801f062600247d48607060a0c0c1668f9b021a07bc029802d00fe290470d401f803e00ee00d8002803f000c01d82cb25f6007ca2d928f059a43dc62d8212807f000c01d86e1161a160200fc01f00772a1c001401f859a000c97d9467194a414c04c401180061b840ed400f8a6a14b44ee40098996000c00480ad004a1a8c59480108013000c00480ad004a2ca483b84cb28aa00fc026801f009e003c24090c305424ba200fc0030012132ca2a801e801f000c02680ad0012009459490770996515401f86a30e2a013c02d803b1672125425e8b3d238e055c13d8459255a06bc86180f30502003a01dc4cb004a02b45948f9b00be0afc01d8cc3092e422201dc003057e)) (q (ReplayFast.packedGroup 6 0xc00a800901620a8c0368656802b001400a8ab3007a0c0a00ac0030012418c03690d8800b41340024013800a07ec00180b3001201b402f80750c9e001c168801f010a003c18283030002065c11e80270b2a0ad467384b7002a068c022400f803e0274027906300290036701813f028239548298cb6800b001400683150d3203cc00185e5001201b402f80130006002402f843901e60014006831500da003c01f85e5006a4c7ca09882712e21dc400b8337038606ec4fa890d0a463d348c58f5701ad005e0798005001a0c5498f88230dea207c7fb80030bca00d4004805f282625c4028806d05aa00fc04286c7061e07744868333190227046f8864f1402023c4a181570176396a009c9ff2062281a006c00501e6000c2f2800900be01fc010806e800b03cc00680050d92004c28b801f0052258447f82ad0071004e00f8980801b000c01f80050a0a007c4c085151ef225fa002c0f30006007c4c080051312017c0b24005803e1794002800900da26342e4898a800b26042f282391f32262c036806080070014001804d013e010a002c005000f007c0574005800e001408c8557000e0014001811b003e046480891230012004c006831500a60b44182830311fe021c05e8049029614245b2805b1305004e00f809d014900360038005003a01aa003c005023247ac00980f3000e0ab4006801f000a04645d3865d0cc2006407f801b002e0c544b091b30551006e7cd801f023202c401b8147016d005e0098bf50009004e00f8012800f001c00b90bd000a007c009802c802f194c00240138116024469d400780d2007c0028119018e008c04f8d3b00260b42001c0050232000c8d98079003e03cc4c083150012014c16880af03f6003c04a802b000d004e08c80990a46004c06290f70059000e00f8005023201a406c8025013e000c017802d2022005c8f59164802f01e47e7801b0062055400b402f8112007c1a38523005d00b608c804a804b03640348079003e001408c89cf0386009404182d1005a011c69d804b828e30f2023c01f000a04640578556805b04c485e813b1b71009601780050232009480880b90119009603c89cf03860364034801f000a04640a38c3d011a022c6374005808e001402b8f7f01f6030c7c0802d003e02bc0128303047a08ec0538055009611aa02bc209218d01568088a8d1f36020c04881970d9a165409c809716d1011e0238025005a193c00f8005015e3e6c00a80550106027c0cb8073057e028a02ac005004a0c1400f80af005a193c023801503460c0c11d8f9b001211ec2354047805a01d2012c02d00ea007c012805700ba0274016864f000a02bc0238091002a1b3409c404788d6009600f809d062600b43278005015e0024079809f004a02fc48980ef16fa3dfc1ee807508ba00543a2804f0556011c0928d70805b002404a801f00a602bc015846a800f273c26489ca800b03cc002802d003e01a4003809f012a015403182ab008e0494262806900ce026c6b0406780f202541558069003e519c033805920c611f401d4067809e0c546ee4047813e011c2f389de80c7364ca338de5027e050471f905319450156003809f00aa0362003c00700f201362698066800f02d400f8005000e1a2c026862900e20ab4186941b27d6018a038c00709a625ba026c68b019225c405a862d061a4fac056941a800f02d400f8005139e070c0034005800a00b6265809f005901061568c1b18c100160028041008701f42628078800b010400f80f30086013431682ad000a01c479c8155008e02d49f5868b172101c60208982800b03cc0268043003e00142628980800b0ab418a8155259a050c29485350ce2318405a80a1031a034434080051025013602080f3009a032c02ac4c5019d01360218041003e03cc0268a1702aa50944f0863d00a6162c02a404d803e013418a84c51429013602080f3003e01a4021869701360cd454887710c8201c402688cf1ac101c63268a4514a201dc52140398d162b8c01c850902ad010e00f80f30082010c186830f1f9e131448c4043861a0104054818d00e20c4c18a807b142e284c0218a1a80e3022429186d3061a25ac36480710156024a05ec157049e061a056c1c31569021e0798641131900f6043800d21b20a7485f80bd007a457c0568089027902de628813b18d1000605b800081371f440004085810a0002006c00d010301b4004400d8002036c040808d01121b3403980c7013605f4006409b803e02040468089019a036c54a8227013619542ee408b811201cc367808a800f25a44c08007087228ea06dc081011a0224054807281b301e41be896881af02240cf40d592e60df403240ab829628840ab408ba1d602aa02bc09d00ad00fe0458000802f005c4a2403b807600fa069c03b18b5011601d80448007039c00140d18506000a02ac0550005033e01d8bd0819b00ec87840cb8076226a020c0410005032601d80e8818f00ec5d840c58076302205fcb97000502f601d8642817700ec80940b980762d3a05bc247000502ce01d8c20816300ec52740af80762ca2056c03b1a6d02ae01d8cfe814f00ec78f40a19f6a000a04fd4550005027601d928e813700ec95640999482000a04acb8f0005024e01d91c68123437c001408d8d72000a045c6b7000502263708002810b1ad400140838d46) (q (ReplayFast.packedGroup 2 0x4086800f0022034c0d1817300160304a5f82a48023000c004806d0065003e00080850436414c831803b160d00360018081002a0014007800d00a2004c03480f300ca03544e989731bba134c020814113ee14140088c9a801f00140098069003e000c004809d009e003c036906300b2014406a4015803e) (ReplayFast.packedGroup 0 0x7003e000c01f8005001a0c4c0048f9b060a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32697 : (runProg 6 (evenMask 217) (s32697,get4 s32697 0) p32697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h90 h93 h94 h99 h106 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32697 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1928,(R Z5854 u120 120),Z1928,Z1928⟩,⟨Z2694,Z7263,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,Z6795,Z2078,Z2078⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4908 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1487 93),(R Z5629 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2346 u125 125),Z6909,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,Z7774,Z3359,Z3359⟩⟩,⟨⟨Z696,(R (R (R Z5092 u20 20) u84 84) u106 106),Z696,Z696⟩,⟨Z1741,(R Z5743 u117 117),Z1741,Z1741⟩,⟨(R Z2506 u108 108),Z7076,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,Z5238,Z956,Z956⟩,⟨Z1961,Z6713,Z1961,Z1961⟩,⟨(R u62 Z2774 62),(R Z7322 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z290,Z4447,Z290,Z290⟩,⟨(R u71 Z1174 71),Z5473,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2151 44),Z6836,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3046 121),(R Z7612 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4933 u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u93 Z1582 93),(R Z5666 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2388 126),Z6945,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z7825 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5766 u106 106),Z1791,Z1791⟩,⟨Z2586,Z7143,Z2586,Z2586⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4111 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),Z5262,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2827 63),Z7443,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4567 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5496 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2244 44),Z6861,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7697,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R Z5013 u106 106),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1638,(R Z5690 u120 120),Z1638,Z1638⟩,⟨Z2429,(R Z6999 u28 28),Z2429,Z2429⟩,Z3506⟩,⟨⟨(R u12 Z775 12),(R (R Z5142 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u44 Z1833 44),Z5790,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2619,(R Z7195 u99 99),Z2619,Z2619⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4166 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,Z5285,Z1106,Z1106⟩,⟨Z2041,Z6758,Z2041,Z2041⟩,⟨Z2897,(R Z7473 u99 99),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z338 7),Z4625,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1374,Z5606,Z1374,Z1374⟩,⟨Z2295,Z6889,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z7739 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,(R (R Z5058 u20 20) u84 84),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5714 u106 106) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z7042,Z2463,Z2463⟩,Z3610⟩,⟨⟨Z811,(R (R Z5160 u20 20) u84 84),Z811,Z811⟩,⟨Z1874,(R Z5820 u120 120),Z1874,Z1874⟩,⟨(R Z2664 u99 99),Z7243,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z907 90),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1937,(R Z5860 u120 120),Z1937,Z1937⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7273 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5445,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),(R Z6808 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4913 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5636,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z6920,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R Z7798 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5096 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1754,(R Z5750 u120 120),Z1754,Z1754⟩,⟨(R u57 Z2518 57),(R Z7097 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3903 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z5245,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,Z6719,Z1966,Z1966⟩,⟨(R u62 Z2783 62),Z7342,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z294,Z4471,Z294,Z294⟩,⟨Z1184,(R Z5478 u120 120),Z1184,Z1184⟩,⟨(R u44 Z2196 44),(R (R Z6841 u28 28) u99 99),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3059 121),Z7625,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R Z4981 u106 106),Z535,Z535⟩,⟨(R u93 Z1591 93),(R Z5670 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2401,Z6962,Z2401,Z2401⟩,⟨Z3449,Z7848,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R (R Z5771 u106 106) u120 120),Z1821,Z1821⟩,⟨Z2593,(R Z7157 u99 99),Z2593,Z2593⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4137 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5269 u106 106),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2834 63),(R Z7450 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4579 u106 106) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1328 90),Z5589,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6866 u99 99),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u62 Z3193 62),Z7703,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R (R Z5018 u106 106) u120 120),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1649,Z5696,Z1649,Z1649⟩,⟨Z2438,Z7004,Z2438,Z2438⟩,Z3524⟩,⟨⟨Z788,(R (R Z5146 u20 20) u84 84),Z788,Z788⟩,⟨Z1837,(R Z5798 u117 117),Z1837,Z1837⟩,⟨Z2634,Z7200,Z2634,Z2634⟩,Z3783⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,(R Z5289 u120 120),Z1114,Z1114⟩,⟨Z2052,Z6763,Z2052,Z2052⟩,⟨(R Z2904 u64 64),Z7481,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4642,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R Z5612 u106 106),Z1386,Z1386⟩,⟨(R Z2318 u61 61),Z6893,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3318,(R Z7743 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z663,(R (R (R Z5063 u20 20) u84 84) u106 106),Z663,Z663⟩,⟨(R u65 Z1695 65),Z5719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z7047,Z2482,Z2482⟩,Z3615⟩,⟨⟨(R u1 Z825 1),(R (R Z5165 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,(R Z5825 u120 120),Z1898,Z1898⟩,⟨Z2668,(R Z7248 u28 28),Z2668,Z2668⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,(R (R Z5869 u117 117) u120 120),Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),Z7281,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R Z4359 u120 120),Z269,Z269⟩,⟨(R u71 Z1158 71),Z5457,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7592 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),(R Z5650 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),Z6926,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5100 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,(R (R Z5757 u106 106) u117 117),Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R Z7121 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨Z1973,Z6725,Z1973,Z1973⟩,⟨(R u62 Z2790 62),Z7409,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4499 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1202,(R Z5485 u120 120),Z1202,Z1202⟩,⟨Z2234,(R Z6847 u28 28),Z2234,Z2234⟩,⟨Z3102,(R (R Z7645 u28 28) u99 99),Z3102,Z3102⟩⟩,⟨⟨(R Z543 u76 76),Z5000,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1614,(R Z5676 u117 117),Z1614,Z1614⟩,⟨Z2408,Z6976,Z2408,Z2408⟩,Z3456⟩,⟨⟨(R u71 Z748 71),(R (R Z5132 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R (R Z5776 u106 106) u120 120),Z1825,Z1825⟩,⟨Z2602,Z7176,Z2602,Z2602⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4144 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5273 u106 106) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6747,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7458,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4594,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5595 u120 120),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 Z2254 44),Z6875,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3207 126),Z7722,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z628 93),Z5031,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1653 u94 94),(R (R Z5702 u117 117) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2450 u127 127),(R Z7021 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3534⟩,⟨⟨Z800,(R (R (R Z5151 u20 20) u84 84) u106 106),Z800,Z800⟩,⟨Z1860,(R Z5804 u120 120),Z1860,Z1860⟩,⟨Z2646,(R Z7217 u28 28),Z2646,Z2646⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4183 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),(R Z5295 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2057,(R Z6783 u28 28),Z2057,Z2057⟩,⟨(R u57 Z2937 57),Z7510,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1390 u89 89),Z5617,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2323,Z6898,Z2323,Z2323⟩,⟨Z3326,(R (R Z7749 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z678,(R (R Z5067 u20 20) u84 84),Z678,Z678⟩,⟨Z1712,(R Z5728 u117 117),Z1712,Z1712⟩,⟨Z2490,Z7052,Z2490,Z2490⟩,Z3619⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,(R Z5833 u117 117),Z1919,Z1919⟩,⟨Z2674,(R Z7254 u28 28),Z2674,Z2674⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z5215,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1954,(R Z6493 u28 28),Z1954,Z1954⟩,⟨(R Z2743 u61 61),(R Z7297 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z286,Z4435,Z286,Z286⟩,⟨(R u71 Z1167 71),(R Z5467 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7597,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,Z4928,Z440,Z440⟩,⟨(R u63 Z1571 63),Z5661,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2368 62),Z6937,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,Z7817,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5762 u106 106),Z1787,Z1787⟩,⟨Z2576,(R Z7134 u28 28),Z2576,Z2576⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u29 29),(R Z5258 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z7428,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),(R Z5490 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6856 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7677,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z548 12),Z5006,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1630 u64 64),Z5682,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2417 63),Z6986,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3498⟩,⟨⟨(R u12 Z764 12),(R (R Z5136 u20 20) u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u44 Z1829 44),(R (R (R Z5783 u106 106) u117 117) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2610 u122 122),Z7191,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R (R (R Z4151 u20 20) u84 84) u106 106),Z88,Z88⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨(R u71 Z2023 71),(R Z6754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7466,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4611 u120 120),Z334,Z334⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨(R u44 Z2259 44),Z6885,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7733 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),(R Z5038 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1658 u94 94),(R Z5710 u106 106),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2454,Z7036,Z2454,Z2454⟩,Z3548⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1867 u99 99),(R Z5814 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2660 u99 99),Z7225,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3805⟩⟩,⟨⟨⟨Z194,Z4219,Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5300 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2069,Z6788,Z2069,Z2069⟩,⟨(R u57 Z2946 57),Z7534,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4711 u117 117) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),Z5625,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,Z6905,Z2339,Z2339⟩,⟨Z3351,(R Z7761 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z683,(R (R Z5071 u20 20) u84 84),Z683,Z683⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨(R Z2502 u108 108),Z7062,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3641⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1923 u117 117),(R (R Z5847 u117 117) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2683,(R Z7258 u99 99),Z2683,Z2683⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z895 90),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1929,Z5855,Z1929,Z1929⟩,⟨Z2695,Z7264,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5310 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z6797,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2961 121),(R Z7578 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,(R (R Z4909 u20 20) u84 84),Z386,Z386⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5630,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6911,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,(R Z7777 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5093 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,(R Z5744 u120 120),Z1744,Z1744⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z5240,Z958,Z958⟩,⟨Z1962,Z6714,Z1962,Z1962⟩,⟨(R u62 Z2777 62),Z7335,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z291,(R Z4455 u117 117),Z291,Z291⟩,⟨(R u71 Z1175 71),Z5474,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,Z6837,Z2161,Z2161⟩,⟨(R u121 Z3047 121),(R Z7613 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,(R Z4934 u120 120),Z493,Z493⟩,⟨Z1584,(R Z5667 u106 106),Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z6950,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7826 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨Z2589,(R Z7145 u99 99),Z2589,Z2589⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4122 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5264 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,(R Z7444 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4573 u106 106) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5504 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2245 44),Z6862,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 Z3190 62),(R Z7698 u99 99),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5015 u106 106),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1639,Z5691,Z1639,Z1639⟩,⟨Z2431,Z7001,Z2431,Z2431⟩,Z3517⟩,⟨⟨(R u12 Z777 12),(R (R Z5143 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1834,(R Z5792 u117 117),Z1834,Z1834⟩,⟨Z2620,Z7196,Z2620,Z2620⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4170 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨Z2042,Z6759,Z2042,Z2042⟩,⟨(R Z2899 u64 64),Z7477,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4627,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,(R Z5608 u106 106),Z1375,Z1375⟩,⟨Z2297,Z6890,Z2297,Z2297⟩,⟨(R u126 Z3303 126),(R Z7740 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z653,(R (R Z5060 u20 20) u84 84),Z653,Z653⟩,⟨(R u1 Z1675 1),(R Z5715 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2469,(R Z7043 u28 28),Z2469,Z2469⟩,Z3611⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨(R Z2665 u99 99),Z7245,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z908 90),(R (R Z5185 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1943,(R (R Z5863 u117 117) u120 120),Z1943,Z1943⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7275 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z4339,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5450 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6810,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4914 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5639 u117 117),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u62 Z2356 62),(R Z6922 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R Z7800 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5097 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,(R Z5753 u106 106),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z7098,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3923,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5248 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z6720,Z1969,Z1969⟩,⟨(R u62 Z2786 62),(R Z7343 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z295,Z4478,Z295,Z295⟩,⟨Z1191,Z5479,Z1191,Z1191⟩,⟨(R u44 Z2198 44),(R Z6843 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3060 121),Z7626,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,Z4986,Z538,Z538⟩,⟨(R Z1604 u127 127),Z5672,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,Z6965,Z2402,Z2402⟩,⟨Z3451,Z7852,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5129 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5772 u106 106),Z1822,Z1822⟩,⟨Z2596,Z7158,Z2596,Z2596⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4138 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,(R Z5270 u106 106),Z1081,Z1081⟩,⟨(R u7 Z1996 7),Z6743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2836 63),(R Z7451 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4581 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5590,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6867 u99 99),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7705 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z5019 u106 106),Z599,Z599⟩,⟨Z1650,(R Z5698 u117 117),Z1650,Z1650⟩,⟨Z2440,Z7007,Z2440,Z2440⟩,Z3527⟩,⟨⟨Z794,(R (R (R Z5148 u20 20) u84 84) u106 106),Z794,Z794⟩,⟨(R u44 Z1838 44),(R Z5799 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2635,Z7201,Z2635,Z2635⟩,Z3784⟩⟩,⟨⟨⟨Z180,(R (R (R Z4178 u20 20) u84 84) u120 120),Z180,Z180⟩,⟨Z1115,Z5290,Z1115,Z1115⟩,⟨Z2053,Z6767,Z2053,Z2053⟩,⟨(R u57 Z2933 57),Z7482,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4658 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,(R (R Z5613 u106 106) u117 117),Z1387,Z1387⟩,⟨(R Z2319 u61 61),(R Z6894 u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3319,(R Z7745 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z675,(R (R Z5064 u20 20) u84 84),Z675,Z675⟩,⟨(R u65 Z1703 65),(R Z5721 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z7048,Z2484,Z2484⟩,Z3616⟩,⟨⟨(R u1 Z827 1),(R (R Z5166 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,(R Z5828 u117 117),Z1899,Z1899⟩,⟨Z2669,(R Z7249 u28 28),Z2669,Z2669⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5211,Z917,Z917⟩,⟨Z1950,(R Z6001 u99 99),Z1950,Z1950⟩,⟨Z2735,Z7284,Z2735,Z2735⟩⟩,⟨⟨Z270,Z4427,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5462,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z7594 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5653 u106 106),Z1553,Z1553⟩,⟨(R u62 Z2364 62),Z6929,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z7807,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5115 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1762 u106 106),(R (R Z5758 u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2548 121),Z7126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),(R Z5254 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1974,Z6731,Z1974,Z1974⟩,⟨(R u62 Z2792 62),(R Z7413 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4519,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),Z5486,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6851,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3104,(R Z7650 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z544 u76 76),(R Z5002 u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1620,(R Z5677 u120 120),Z1620,Z1620⟩,⟨(R u63 Z2411 63),Z6980,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3458⟩,⟨⟨(R u71 Z749 71),(R (R Z5133 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1826 44),(R Z5777 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2605,Z7177,Z2605,Z2605⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4146 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1093,(R (R Z5274 u106 106) u120 120),Z1093,Z1093⟩,⟨(R u71 Z2013 71),Z6749,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7459,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4599,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5596,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6876,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7726,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z5032 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1654 u94 94),(R Z5703 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2451 u127 127),Z7022,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3545⟩,⟨⟨Z804,(R (R (R Z5152 u20 20) u84 84) u106 106),Z804,Z804⟩,⟨Z1863,(R Z5808 u120 120),Z1863,Z1863⟩,⟨Z2648,Z7218,Z2648,Z2648⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4195,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z5296,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,Z6784,Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7520,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4679 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1391 u89 89),Z5618,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2325,Z6899,Z2325,Z2325⟩,⟨Z3328,(R (R Z7751 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z679,(R (R Z5068 u20 20) u84 84),Z679,Z679⟩,⟨Z1723,(R Z5729 u120 120),Z1723,Z1723⟩,⟨Z2495,Z7056,Z2495,Z2495⟩,Z3620⟩,⟨⟨(R u65 Z849 65),(R (R Z5170 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),(R Z5835 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2677,(R Z7255 u28 28),Z2677,Z2677⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R Z5218 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1956,Z6497,Z1956,Z1956⟩,⟨(R Z2744 u61 61),Z7298,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z287,Z4438,Z287,Z287⟩,⟨(R u71 Z1169 71),(R (R Z5469 u106 106) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),(R Z7598 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4929,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1574 u29 29),(R Z5663 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2377 126),(R Z6939 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R Z7821 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5120 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5763 u106 106),Z1788,Z1788⟩,⟨Z2581,Z7137,Z2581,Z2581⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4095,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1051 93),Z5259,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1981 7),Z6735,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7437 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z5491 u120 120),Z1210,Z1210⟩,⟨(R (R Z2240 u99 99) u108 108),Z6857,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3119 u122 122),(R Z7688 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5008 u117 117),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5683 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2420 63),Z6990,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3500⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1830,(R (R Z5784 u106 106) u117 117),Z1830,Z1830⟩,⟨(R Z2611 u122 122),(R Z7192 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4154 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R Z5281 u117 117),Z1102,Z1102⟩,⟨(R Z2024 u99 99),Z6755,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2884,Z7467,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z335 7),Z4614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z5602,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6886,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7734 u28 28) u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z5040,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,(R Z5711 u106 106),Z1659,Z1659⟩,⟨Z2456,Z7037,Z2456,Z2456⟩,Z3550⟩,⟨⟨Z808,(R (R Z5157 u20 20) u84 84),Z808,Z808⟩,⟨(R (R Z1868 u99 99) u108 108),Z5817,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2661,(R Z7238 u28 28),Z2661,Z2661⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨Z2071,Z6791,Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z7537,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4724 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z5626,Z1427,Z1427⟩,⟨(R Z2342 u125 125),Z6906,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,(R Z7762 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z685,(R (R Z5089 u20 20) u84 84),Z685,Z685⟩,⟨Z1734,(R Z5739 u117 117),Z1734,Z1734⟩,⟨(R Z2503 u108 108),Z7071,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3642⟩,⟨⟨Z864,(R (R (R Z5175 u20 20) u84 84) u120 120),Z864,Z864⟩,⟨Z1924,(R Z5848 u117 117),Z1924,Z1924⟩,⟨(R Z2689 u20 20),Z7259,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5181 u20 20) u84 84),Z897,Z897⟩,⟨Z1931,(R (R Z5857 u117 117) u120 120),Z1931,Z1931⟩,⟨Z2700,(R Z7265 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5441,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z6798,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7579,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4910 u20 20) u84 84),Z387,Z387⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5633,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2348,Z6912,Z2348,Z2348⟩,⟨Z3373,Z7788,Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5094 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1750,(R (R Z5747 u117 117) u120 120),Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z7080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,Z5242,Z961,Z961⟩,⟨Z1963,Z6715,Z1963,Z1963⟩,⟨(R u62 Z2780 62),(R Z7336 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,(R Z4458 u120 120),Z292,Z292⟩,⟨Z1177,Z5475,Z1177,Z1177⟩,⟨Z2189,(R Z6839 u28 28),Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z7621,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4935,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1585,(R (R Z5668 u106 106) u117 117),Z1585,Z1585⟩,⟨(R u126 Z2394 126),Z6957,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z7832 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5125 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,(R Z5769 u106 106),Z1819,Z1819⟩,⟨Z2590,(R Z7152 u99 99),Z2590,Z2590⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4130 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5265 u120 120),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2830 63),(R Z7445 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4575 u106 106) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5506 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6863 u99 99),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u62 Z3191 62),Z7700,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z5016 u106 106),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1640,Z5693,Z1640,Z1640⟩,⟨Z2432,(R Z7002 u99 99),Z2432,Z2432⟩,Z3519⟩,⟨⟨Z782,(R (R (R Z5144 u20 20) u84 84) u117 117),Z782,Z782⟩,⟨(R u44 Z1835 44),(R Z5793 u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2623,Z7197,Z2623,Z2623⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5287,Z1109,Z1109⟩,⟨Z2044,Z6761,Z2044,Z2044⟩,⟨(R Z2900 u64 64),Z7478,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4635 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R Z5609 u106 106),Z1377,Z1377⟩,⟨Z2310,(R Z6891 u28 28),Z2310,Z2310⟩,⟨(R u126 Z3306 126),(R (R Z7741 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z654,(R (R Z5061 u20 20) u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u44 Z2472 44),Z7044,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3613⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨Z2666,Z7246,Z2666,Z2666⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z909,Z909⟩,⟨Z1945,(R Z5864 u117 117),Z1945,Z1945⟩,⟨(R Z2716 u84 84),(R Z7276 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z267,Z4343,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5452,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z6811 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R (R Z7590 u28 28) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4915 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),(R Z5640 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),Z6923,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,(R Z7801 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R (R Z5098 u20 20) u84 84) u117 117),Z705,Z705⟩,⟨(R Z1759 u106 106),(R Z5754 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4051 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),Z5249,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,Z6723,Z1971,Z1971⟩,⟨(R u62 Z2787 62),(R Z7354 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z296,Z4486,Z296,Z296⟩,⟨Z1197,Z5481,Z1197,Z1197⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,⟨Z3071,Z7632,Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),(R Z4987 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,Z5673,Z1606,Z1606⟩,⟨(R u63 Z2404 63),Z6970,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3452⟩,⟨⟨(R u71 Z745 71),(R (R Z5130 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1823 44),(R Z5774 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2598,Z7172,Z2598,Z2598⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4139 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5271 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,(R Z7452 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),(R Z4582 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5591,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6868 u99 99),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u126 Z3201 126),Z7710,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z621,Z5029,Z621,Z621⟩,⟨Z1651,(R Z5699 u120 120),Z1651,Z1651⟩,⟨(R Z2448 u127 127),Z7014,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3528⟩,⟨⟨Z798,(R (R (R Z5149 u20 20) u84 84) u106 106),Z798,Z798⟩,⟨Z1856,Z5800,Z1856,Z1856⟩,⟨Z2643,Z7206,Z2643,Z2643⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4181 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,Z5293,Z1118,Z1118⟩,⟨Z2055,Z6773,Z2055,Z2055⟩,⟨(R u57 Z2935 57),Z7488,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4659 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1388 u89 89),(R (R Z5614 u106 106) u120 120),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2320 u61 61),Z6895,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,(R Z7746 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z676,(R (R Z5065 u20 20) u84 84),Z676,Z676⟩,⟨(R u65 Z1704 65),Z5725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z7050,Z2488,Z2488⟩,Z3617⟩,⟨⟨(R u65 Z840 65),(R (R Z5167 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R Z5829 u120 120),Z1902,Z1902⟩,⟨Z2671,(R (R Z7250 u28 28) u99 99),Z2671,Z2671⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z5212 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,Z6029,Z1951,Z1951⟩,⟨(R Z2740 u61 61),Z7285,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z271,(R Z4431 u106 106),Z271,Z271⟩,⟨(R u71 Z1163 71),(R Z5464 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7595 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4919 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),Z5656,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2365 62),Z6931,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,Z7810,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1763 u106 106),(R Z5759 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2556 u117 117),(R Z7128 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4083 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5255 u120 120),Z1046,Z1046⟩,⟨Z1975,Z6732,Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z7418,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4523,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),Z5488,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6854,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3106,(R Z7660 u99 99),Z3106,Z3106⟩⟩,⟨⟨Z545,Z5004,Z545,Z545⟩,⟨(R (R Z1628 u28 28) u64 64),Z5678,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2413 63),Z6983,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3472⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1827 44),(R (R Z5779 u106 106) u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2607 u122 122),(R Z7178 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4149 u20 20) u84 84) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R Z5275 u106 106),Z1098,Z1098⟩,⟨(R u71 Z2018 71),Z6752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7460,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4607 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5598 u106 106),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6883,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u63 Z3230 63),Z7731,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z632,(R Z5033 u120 120),Z632,Z632⟩,⟨(R Z1655 u94 94),(R Z5705 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2452 u127 127),Z7024,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3546⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5811 u117 117) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2652,(R Z7220 u99 99),Z2652,Z2652⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4215 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5298,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2061,Z6785,Z2061,Z2061⟩,⟨(R u57 Z2940 57),Z7531,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4683 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1393 u89 89),Z5619,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2334,Z6900,Z2334,Z2334⟩,⟨Z3335,(R (R Z7752 u28 28) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z680,(R (R (R Z5069 u20 20) u84 84) u117 117),Z680,Z680⟩,⟨Z1724,(R Z5734 u117 117),Z1724,Z1724⟩,⟨Z2500,Z7059,Z2500,Z2500⟩,Z3633⟩,⟨⟨(R u65 Z853 65),(R (R Z5172 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u117 117),(R Z5843 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2678,(R Z7256 u28 28),Z2678,Z2678⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5220,Z943,Z943⟩,⟨Z1957,Z6661,Z1957,Z1957⟩,⟨(R Z2745 u61 61),(R Z7300 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z288,Z4439,Z288,Z288⟩,⟨(R u71 Z1171 71),(R (R Z5470 u106 106) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u106 106),Z6831,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3033 57),Z7600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4930,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u93 Z1580 93),(R Z5664 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2382 126),Z6940,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7822 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R (R Z5764 u106 106) u117 117),Z1789,Z1789⟩,⟨Z2582,(R Z7138 u99 99),Z2582,Z2582⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1054 93),Z5260,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),Z6736,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7439,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R Z4543 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z5494,Z1222,Z1222⟩,⟨(R Z2241 u99 99),Z6858,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7695 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5009 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5685,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2423,Z6991,Z2423,Z2423⟩,Z3501⟩,⟨⟨(R u12 Z771 12),(R (R Z5140 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1831,(R (R Z5786 u106 106) u120 120),Z1831,Z1831⟩,⟨(R Z2612 u122 122),Z7193,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4160 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5282 u120 120),Z1103,Z1103⟩,⟨Z2030,Z6756,Z2030,Z2030⟩,⟨Z2885,(R Z7468 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z336 7),Z4621,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R Z5604 u117 117),Z1372,Z1372⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6887,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7736 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z5043 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R Z5712 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2459 44),Z7038,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3551⟩,⟨⟨(R Z809 u76 76),(R (R Z5158 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5818,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2662 u99 99),Z7239,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z6792,Z2074,Z2074⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7539 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4904 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1433 90),Z5627,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2344 u125 125),(R Z6907 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,(R Z7767 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z689,(R (R Z5090 u20 20) u84 84),Z689,Z689⟩,⟨Z1736,(R Z5740 u120 120),Z1736,Z1736⟩,⟨Z2504,Z7073,Z2504,Z2504⟩,Z3644⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5176 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1925,(R Z5850 u120 120),Z1925,Z1925⟩,⟨(R Z2690 u20 20),Z7260,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1936,(R Z5858 u117 117),Z1936,Z1936⟩,⟨Z2706,Z7270,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4327,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5444 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),(R Z6799 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7587,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5634 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z6915,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7789,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5095 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1751,(R Z5748 u117 117),Z1751,Z1751⟩,⟨(R u57 Z2512 57),Z7086,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z5243 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,Z6717,Z1965,Z1965⟩,⟨(R u62 Z2781 62),Z7337,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,(R Z4459 u120 120),Z293,Z293⟩,⟨Z1182,(R Z5477 u117 117),Z1182,Z1182⟩,⟨(R u44 Z2194 44),(R Z6840 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3058 121),Z7622,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,(R Z4956 u106 106),Z519,Z519⟩,⟨(R u93 Z1590 93),(R (R Z5669 u106 106) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2396 u106 106),(R Z6961 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3446,Z7842,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5127 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1820 44),(R (R Z5770 u106 106) u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2592,(R Z7155 u99 99),Z2592,Z2592⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4131 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,(R Z5268 u106 106),Z1078,Z1078⟩,⟨(R u7 Z1993 7),(R Z6741 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2833 63),(R (R Z7446 u28 28) u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4576 u106 106) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5588 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2248 44),(R Z6864 u99 99),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 Z3192 62),Z7702,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R (R Z5017 u106 106) u117 117),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1642,(R Z5695 u120 120),Z1642,Z1642⟩,⟨Z2434,Z7003,Z2434,Z2434⟩,Z3521⟩,⟨⟨Z787,(R (R (R Z5145 u20 20) u84 84) u120 120),Z787,Z787⟩,⟨(R u44 Z1836 44),Z5794,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2632,Z7199,Z2632,Z2632⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z5288 u117 117),Z1112,Z1112⟩,⟨Z2047,Z6762,Z2047,Z2047⟩,⟨(R Z2902 u64 64),Z7480,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4639 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5610 u106 106),Z1384,Z1384⟩,⟨(R Z2316 u61 61),Z6892,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7742 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z657,(R (R Z5062 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2478 u64 64),(R Z7046 u99 99),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3614⟩,⟨⟨(R u1 Z823 1),(R (R Z5163 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z5824 u117 117),Z1897,Z1897⟩,⟨Z2667,Z7247,Z2667,Z2667⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1948,(R Z5866 u120 120),Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7277 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4355 u117 117),Z268,Z268⟩,⟨(R u7 Z1149 7),Z5456,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6813,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7591 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4916 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1516 62),(R Z5648 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),(R Z6925 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,(R Z7802 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u106 106),(R Z5755 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2542 121),Z7119,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z4063,Z35,Z35⟩,⟨Z969,Z5250,Z969,Z969⟩,⟨Z1972,(R Z6724 u99 99),Z1972,Z1972⟩,⟨(R u62 Z2789 62),(R Z7360 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4487,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,Z5482,Z1198,Z1198⟩,⟨Z2228,(R Z6846 u28 28),Z2228,Z2228⟩,⟨(R (R Z3093 u28 28) u64 64),Z7641,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4989,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1608,Z5674,Z1608,Z1608⟩,⟨(R u63 Z2407 63),(R Z6972 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3455⟩,⟨⟨(R u71 Z746 71),(R (R Z5131 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R (R Z5775 u106 106) u117 117),Z1824,Z1824⟩,⟨Z2599,Z7173,Z2599,Z2599⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4142 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1087,(R Z5272 u106 106),Z1087,Z1087⟩,⟨(R u71 Z2007 71),Z6746,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7456,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4590,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5594 u117 117),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u44 Z2253 44),Z6872,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3202 126),(R Z7717 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z625 u29 29),Z5030,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1652,Z5700,Z1652,Z1652⟩,⟨Z2449,(R Z7016 u99 99),Z2449,Z2449⟩,Z3531⟩,⟨⟨Z799,(R (R (R Z5150 u20 20) u84 84) u106 106),Z799,Z799⟩,⟨Z1857,(R Z5803 u117 117),Z1857,Z1857⟩,⟨Z2644,Z7210,Z2644,Z2644⟩,Z3795⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4182 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R Z5294 u117 117),Z1121,Z1121⟩,⟨Z2056,Z6782,Z2056,Z2056⟩,⟨(R u57 Z2936 57),(R Z7491 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4663 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1389 u89 89),(R Z5615 u106 106),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2321 u61 61),Z6896,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,(R Z7747 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z677,(R (R Z5066 u20 20) u84 84),Z677,Z677⟩,⟨(R Z1706 u99 99),Z5727,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2489,Z7051,Z2489,Z2489⟩,Z3618⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1908,(R (R Z5832 u117 117) u120 120),Z1908,Z1908⟩,⟨Z2672,(R Z7252 u28 28),Z2672,Z2672⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5213,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1953,Z6345,Z1953,Z1953⟩,⟨(R Z2741 u61 61),Z7292,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z285,Z4434,Z285,Z285⟩,⟨(R u71 Z1165 71),(R Z5466 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z6822 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7596 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4927 u106 106),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u63 Z1563 63),Z5658,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2367 62),Z6934,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,Z7811,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5118 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u106 106),(R Z5761 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,(R Z7132 u28 28),Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1047 u29 29),Z5256,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1976,Z6733,Z1976,Z1976⟩,⟨(R u126 Z2816 126),Z7421,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4527,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),Z5489,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2238 u108 108),Z6855,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,Z7675,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z547 12),Z5005,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5680,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),(R Z6985 u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3489⟩,⟨⟨Z758,(R (R (R Z5135 u20 20) u84 84) u120 120),Z758,Z758⟩,⟨Z1828,(R (R Z5780 u106 106) u120 120),Z1828,Z1828⟩,⟨(R Z2608 u122 122),Z7179,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,Z5277,Z1100,Z1100⟩,⟨(R u71 Z2019 71),Z6753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7461 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4610 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,Z5600,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6884,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3231 63),Z7732,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u93 Z635 93),Z5034,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1656 u94 94),(R Z5709 u106 106),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2453 u127 127),Z7026,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3547⟩,⟨⟨(R Z806 u76 76),(R (R (R (R Z5154 u20 20) u84 84) u106 106) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5812 u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2657,Z7222,Z2657,Z2657⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4218,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5299 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2067,(R Z6786 u99 99),Z2067,Z2067⟩,⟨(R u57 Z2945 57),(R Z7532 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4686,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1421 90),Z5623,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,Z6901,Z2336,Z2336⟩,⟨Z3341,(R (R Z7753 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z682,(R (R (R Z5070 u20 20) u84 84) u120 120),Z682,Z682⟩,⟨Z1726,(R Z5735 u120 120),Z1726,Z1726⟩,⟨(R Z2501 u108 108),(R Z7061 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3635⟩,⟨⟨(R u65 Z856 65),(R (R Z5173 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),(R Z5844 u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2680,Z7257,Z2680,Z2680⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R Z5237 u106 106),Z954,Z954⟩,⟨Z1960,Z6685,Z1960,Z1960⟩,⟨Z2772,Z7305,Z2772,Z2772⟩⟩,⟨⟨Z289,Z4443,Z289,Z289⟩,⟨(R u71 Z1172 71),(R Z5471 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2138 44),(R Z6832 u99 99),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 Z3034 57),Z7603,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4932,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u93 Z1581 93),(R Z5665 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2384 126),Z6944,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7824 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5122 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R (R Z5765 u106 106) u120 120),Z1790,Z1790⟩,⟨Z2585,Z7140,Z2585,Z2585⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4107 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1060 93),Z5261,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z7442,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),(R Z4554 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5495 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2243 44),Z6860,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7696 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5010,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1637,(R Z5689 u117 117),Z1637,Z1637⟩,⟨Z2428,(R Z6992 u28 28),Z2428,Z2428⟩,Z3505⟩,⟨⟨Z774,(R (R Z5141 u20 20) u84 84),Z774,Z774⟩,⟨(R u44 Z1832 44),Z5789,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2613,Z7194,Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5283,Z1105,Z1105⟩,⟨Z2036,(R Z6757 u99 99),Z2036,Z2036⟩,⟨Z2888,(R Z7472 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z5605 u120 120),Z1373,Z1373⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6888,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7738 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z5054 u120 120),Z647,Z647⟩,⟨(R u1 Z1666 1),(R (R Z5713 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u44 Z2461 44),Z7041,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3572⟩,⟨⟨(R Z810 u76 76),(R (R Z5159 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R Z5819 u117 117),Z1871,Z1871⟩,⟨(R Z2663 u99 99),Z7242,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5307 u117 117) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z6794,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2955 121),Z7566,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4906 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5628 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2345 u125 125),Z6908,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,(R Z7768 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z691,(R (R Z5091 u20 20) u84 84),Z691,Z691⟩,⟨Z1739,Z5741,Z1739,Z1739⟩,⟨(R Z2505 u108 108),(R Z7075 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3645⟩,⟨⟨(R Z887 u20 20),(R (R Z5178 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1926,(R Z5853 u117 117),Z1926,Z1926⟩,⟨(R Z2691 u20 20),Z7262,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32697 ok32697)
