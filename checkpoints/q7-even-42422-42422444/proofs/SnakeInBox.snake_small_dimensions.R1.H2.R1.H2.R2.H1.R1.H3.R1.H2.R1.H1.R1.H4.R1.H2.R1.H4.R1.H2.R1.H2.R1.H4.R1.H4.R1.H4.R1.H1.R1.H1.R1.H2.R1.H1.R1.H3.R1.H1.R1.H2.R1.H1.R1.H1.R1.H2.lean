import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27364 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1117002668079775816) (lf 1071957877524906022) (lf 286725)) (node (lf 1507476) (lf 15033172008) (lf 1507476) (lf 1507476)) (node (lf 136904298930391) (lf 1026926274868363328) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754267504860) (lf 1130525565549002822) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 112711552966797) (lf 136348770959466) (lf 8191246189211708604484) (lf 112711552966797)) (node (lf 14161600707) (lf 8265096202707324796972) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 8855392030659290234956) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7305766411889671651336) (lf 3227973) (lf 3227973))) (node (node (lf 118759605059720) (lf 8265006121918684200988) (lf 118759605059720) (lf 118759605059720)) (node (lf 4899512329) (lf 7896161326730020814902) (lf 4899512329) (lf 4899512329)) (node (lf 66527500509225) (lf 8855446079352376918102) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539321) (lf 8560145015501272629268) (lf 3539321) (lf 3539321))) (node (node (lf 26940786663461) (lf 1080958476085461032) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1008922871206674490) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586608) (lf 1130507970007253012) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 94567328858156) (lf 96760244764704) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1597579) (lf 1026937272333533268) (lf 7010555475006696325162) (lf 1597579)) (node (lf 12953526455) (lf 819749694074175532) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961290) (lf 1080969471202246720) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 7969669054559328321544) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 1035913683047612444) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289283) (lf 123156845821996) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132933) (lf 1008918473831350348) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342675) (lf 8781695088973470040072) (lf 3342675) (lf 3342675))) (node (node (lf 51129505521677) (lf 7822338307344378200092) (lf 51129505521677) (lf 51129505521677)) (node (lf 1044953874296258756) (lf 12214550582) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117024664621449416) (lf 131948912394330) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 918820095219302428) (lf 6494019608349008805910) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 1342130966965346338) (lf 7114014760) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 102762974726248130400632900) (lf 123152416636986) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 138001058578458) (lf 1859795) (lf 1859795)) (node (lf 1026920779927552054) (lf 891820483057057824) (lf 1026920779927552054) (lf 1026920779927552054)))) (node (node (node (lf 10000343173) (lf 14362435670) (lf 8781695110963702595632) (lf 10000343173)) (node (lf 4094124061) (lf 1026915279751823404) (lf 4094124061) (lf 4094124061)) (node (lf 15101305037) (lf 954873078205808712) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 1071931485487104008) (lf 3522845) (lf 3522845))) (node (node (lf 14295408787) (lf 8855211860285916020764) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172895966150788) (lf 954863182198292534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726957799) (lf 8412679184486756958292) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440993) (lf 828753600296828940) (lf 3440993) (lf 3440993))) (node (node (lf 221207) (lf 9150539909450900865052) (lf 221207) (lf 221207)) (node (lf 112163810721930) (lf 900825483422728250) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584194605) (lf 8855473108646722584676) (lf 7584194605) (lf 7584194605)) (node (lf 94567060045864) (lf 765696601867157530) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 129754184655018) (lf 1026930672914726952) (lf 129754184655018) (lf 129754184655018)) (node (lf 48934106488855) (lf 8265042170506912530496) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 138001058676774) (lf 16577781975) (lf 16577781975)) (node (lf 131950455947322) (lf 1044928579017981988) (lf 131950455947322) (lf 131950455947322)))) (node (node (node (lf 900799099506311300) (lf 15033491552) (lf 1071965575314260038) (lf 900799099506311300)) (node (lf 1441187618913386528) (lf 9150449846254446313516) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338137) (lf 123158724870216) (lf 6510338137) (lf 6510338137)) (node (lf 3408183) (lf 6494019600652427411464) (lf 3408183) (lf 3408183))) (node (node (lf 118209782145171) (lf 900805692213379100) (lf 118209782145171) (lf 118209782145171)) (node (lf 7896134315035445444742) (lf 7896107283534492270646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 1026937270387376212) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 8191029990041315360788) (lf 3457387) (lf 3457387))) (node (node (lf 12013887651) (lf 8855446047466539712540) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472097415308) (lf 1026930672914726970) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957436235982) (lf 137999045009434) (lf 131957436235982) (lf 131957436235982)) (node (lf 125353654517800) (lf 7453250302382673575962) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 131954281685164) (lf 1080980466318344232) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777753) (lf 7896161332227578953792) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1130531061630828592) (lf 2056315) (lf 2056315)) (node (lf 1116998269764829248) (lf 828755801064947750) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 1161964990027153412) (lf 1008918476045942860) (lf 8781505954281794551846) (lf 1161964990027153412)) (node (lf 34638307581975) (lf 1117018059967332392) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 12885639232) (lf 16711885015) (lf 16711885015)) (node (lf 17248952545) (lf 666607513789169672) (lf 17248952545) (lf 17248952545))) (node (node (lf 7527046286980976582794) (lf 16107233392) (lf 8781695121958818873412) (lf 7527046286980976582794)) (node (lf 55530505150531) (lf 116559775957036) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 8265105227498765598796) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 8191237149027105013768) (lf 3293511) (lf 3293511))) (node (node (lf 6107389979) (lf 8855301932278463594524) (lf 6107389979) (lf 6107389979)) (node (lf 5973286921) (lf 8486457137089800208438) (lf 5973286921) (lf 5973286921)) (node (lf 128108608659657) (lf 125358687682646) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391869) (lf 6125012669280108625942) (lf 3391869) (lf 3391869))) (node (node (lf 57727649128487) (lf 954863182198259752) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 1080980466318344250) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1130496975025029142) (lf 974899) (lf 974899)) (node (lf 1080958477897957420) (lf 891803990382395424) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 7158066364012550996100) (lf 1080980468130512980) (lf 1044936280029069354) (lf 7158066364012550996100)) (node (lf 136902151184567) (lf 7822239236948668891180) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 131954281152576) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7305604282303086018568) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 10469310492) (lf 10134659219) (lf 10134659219)) (node (lf 125907840344261) (lf 125355869110316) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741859012) (lf 1026932872340865100) (lf 129757741859012) (lf 129757741859012)) (node (lf 3473749) (lf 6272586616372495335436) (lf 3473749) (lf 3473749))) (node (node (lf 85837127663781805736230924) (lf 8412634117704157593628) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1044953874296258696) (lf 8855446061760190873654) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030076604459) (lf 8486529217773582450784) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967400476) (lf 855785094336987158) (lf 85770967400476) (lf 85770967400476))) (node (node (lf 1417261) (lf 954868679756480552) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 15301640250) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 1130514567479771162) (lf 991349) (lf 991349)) (node (lf 1116992772475125814) (lf 999917870841004064) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 13221666949) (lf 9329000538) (lf 972881985465417790) (lf 13221666949)) (node (lf 1564735) (lf 1116987273641410604) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 9150539933640156676168) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 891787497707962376) (lf 3195173) (lf 3195173))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 1468220762355195970) (lf 1080963973643714614) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131407143526599) (lf 9150548947436481200212) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 7453250294686092181516) (lf 3391845) (lf 3391845))) (node (node (lf 778263) (lf 8412679153700431380508) (lf 778263) (lf 778263)) (node (lf 5167996941) (lf 105559156588602) (lf 5167996941) (lf 5167996941)) (node (lf 16175177957) (lf 15301689444) (lf 16175177957) (lf 16175177957)) (node (lf 9328607272) (lf 909811792090497050) (lf 9328607272) (lf 9328607272))) (node (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 9150485886046581620800) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 1130525563401519142) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 1138746) (lf 1044931877552914468) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1663115) (lf 1080989263955099748) (lf 1044957171689521246) (lf 1663115)) (node (lf 1153027620231119024) (lf 900814490588217388) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510288929) (lf 126457259802696) (lf 6510288929) (lf 6510288929)) (node (lf 3391803) (lf 8781415865796572561416) (lf 3391803) (lf 3391803))) (node (node (lf 14563860629) (lf 85767947239452) (lf 14563860629) (lf 14563860629)) (node (lf 8486466157489704943750) (lf 900819988146356278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 8855473099850629562452) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 7453178241490100633620) (lf 3457393) (lf 3457393))) (node (node (lf 88255274378863047984037892) (lf 125354795368476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972615) (lf 13422362682) (lf 14966972615) (lf 14966972615)) (node (lf 7584210993) (lf 137997836353544) (lf 7584210993) (lf 7584210993)) (node (lf 131950455947304) (lf 999900282681540634) (lf 131950455947304) (lf 131950455947304))) (node (node (lf 1466419) (lf 1035945568885194792) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 8486457142587358347328) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007725) (lf 138001998348358) (lf 1007725) (lf 1007725)) (node (lf 918844284475113544) (lf 828759099599880230) (lf 918844284475113544) (lf 918844284475113544))))) (node (node (node (node (lf 1335429) (lf 1080976069815566412) (lf 8560181054193896308774) (lf 1335429)) (node (lf 105015777091751) (lf 1117019159478976552) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 9150593972437638709312) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 675614713043927048) (lf 3187075) (lf 3187075))) (node (node (lf 1695889) (lf 774704900767809564) (lf 8560262136579375169606) (lf 1695889)) (node (lf 55531042054213) (lf 8855401020266358947884) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 1008918473160212556) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 8191246156226359771144) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 963870381855916086) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 14362165334) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506557) (lf 8191048005539336503318) (lf 3506557) (lf 3506557))) (node (node (lf 57727112224777) (lf 1035927976698888232) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 117654858416186) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 1130525562327777302) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 864791193341919286) (lf 104465953177632) (lf 864791193341919286) (lf 864791193341919286)))) (node (node (node (lf 4630585349) (lf 1008923973335646294) (lf 8781541985277836836906) (lf 4630585349)) (node (lf 2039993) (lf 8486322023603420708908) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 918844281186779208) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 101164196823048) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 7379472334386467536924) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 1080958476085968940) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 1035940071595622476) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 7453178237092054122508) (lf 3277145) (lf 3277145))) (node (node (lf 120956816408724) (lf 112160655638556) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979607107) (lf 8855464076158700388406) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 1035951066711900256) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 1026906486007955484) (lf 7305766419586253045782) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 24741897609229) (lf 1035933474257109032) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217476) (lf 131948912394298) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 138000118136864) (lf 8121147495) (lf 8121147495)) (node (lf 112159514787898) (lf 855775192826560548) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 1368199) (lf 1138778) (lf 891820490707484740) (lf 1368199)) (node (lf 12886466742) (lf 7822284272944942678060) (lf 12886466742) (lf 12886466742)) (node (lf 6510338135) (lf 963880278534307912) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 6272640657369000624136) (lf 3244331) (lf 3244331))) (node (node (lf 14295408773) (lf 7896026204447548293148) (lf 14295408773) (lf 14295408773)) (node (lf 113812943986883) (lf 7822284278442500816950) (lf 113812943986883) (lf 113812943986883)) (node (lf 8781695141208057757862) (lf 1117009263874228308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 891813890684928012) (lf 3539301) (lf 3539301))) (node (node (lf 1297089473536073756) (lf 1008892084881145884) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 112713566560397) (lf 105560230330426) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1080990361923174502) (lf 15906676909) (lf 15906676909)) (node (lf 109960491499560) (lf 972862187813240858) (lf 109960491499560) (lf 109960491499560))) (node (node (lf 62126769446953) (lf 1080976068271767592) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653068487) (lf 918839883140268096) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 1130507971483648042) (lf 136905775456473) (lf 136905775456473)) (node (lf 963875882433953856) (lf 122058139484196) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 1207006483456303108) (lf 15301959780) (lf 8560181067388035842110) (lf 1207006483456303108)) (node (lf 4765294659) (lf 8265060173910305767468) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 131954818023496) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 8560081958509419560968) (lf 3350935) (lf 3350935))) (node (node (lf 12416360585) (lf 1080949679992553500) (lf 12416360585) (lf 12416360585)) (node (lf 40136939708425) (lf 7822338321638029361206) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 9150666041026793046100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506547) (lf 101165002129428) (lf 3506547) (lf 3506547))) (node (node (lf 1324114368224616482) (lf 131951865233436) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 6510190665) (lf 1008918473160097850) (lf 6510190665) (lf 6510190665)) (node (lf 132507192074417) (lf 138001058430984) (lf 132507192074417) (lf 132507192074417)) (node (lf 1105960) (lf 8191210137324945391642) (lf 1105960) (lf 1105960))) (node (node (lf 1466531) (lf 131948912263208) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 116561118134336) (lf 66526963769429) (lf 66526963769429)) (node (lf 761917) (lf 138004682702958) (lf 761917) (lf 761917)) (node (lf 1008916276754251848) (lf 8560081975002093977638) (lf 1008916276754251848) (lf 1008916276754251848))))) (node (node (node (node (lf 1335431) (lf 963886877818667092) (lf 8560289140584953397286) (lf 1335431)) (node (lf 105015642742935) (lf 868392) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 125357211287616) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 828744803935240200) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 918820090991149084) (lf 8781695123058330501190) (lf 9731940489)) (node (lf 97926681079912863791333380) (lf 8412724198492798189612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1117004865827717196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178833) (lf 8560199052099731406856) (lf 3178833) (lf 3178833))) (node (node (lf 15944730714125) (lf 8412616103305648078876) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595147913) (lf 8855401025763917086774) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465828) (lf 125351439925338) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 819740903416971292) (lf 891795194289356822) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 58827831861283) (lf 12214255656) (lf 58827831861283) (lf 58827831861283)) (node (lf 1744981) (lf 7114276922) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1130494776270176282) (lf 2023603) (lf 2023603)) (node (lf 963870384875814966) (lf 891817184522125344) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 2483200005) (lf 117657073172566) (lf 1044936280431722544) (lf 2483200005)) (node (lf 94905178124558541550665754) (lf 918828887084318764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 8855355999663247949896) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 909801896485847048) (lf 3195157) (lf 3195157))) (node (node (lf 46731190509573) (lf 8264916049926136627228) (lf 46731190509573) (lf 46731190509573)) (node (lf 8412670172896167502018) (lf 136350985551916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214755541699262988326) (lf 9150666036628746534988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 101164465258508) (lf 3473755) (lf 3473755))) (node (node (lf 270363) (lf 8412670146501176623132) (lf 270363) (lf 270363)) (node (lf 1486246157188948034) (lf 1080963973644107830) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 7315742797) (lf 1080987063388291168) (lf 7315742797) (lf 7315742797)) (node (lf 1116978478555529244) (lf 7305793441184017317910) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 90673421238059478307602444) (lf 918844280247222312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573102740) (lf 7527172407557188288576) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 138003608223776) (lf 7986798647) (lf 7986798647)) (node (lf 125353386082362) (lf 1044926379994693668) (lf 125353386082362) (lf 125353386082362)))) (node (node (node (lf 145140366778372) (lf 123154631311456) (lf 909835988728627270) (lf 145140366778372)) (node (lf 1564854) (lf 8412580083304722071596) (lf 1564854) (lf 1564854)) (node (lf 15034212558) (lf 1080973869248626760) (lf 15034212558) (lf 15034212558)) (node (lf 3522861) (lf 7305658325498614562824) (lf 3522861) (lf 3522861))) (node (node (lf 14295408773) (lf 8855256896282189807644) (lf 14295408773) (lf 14295408773)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1008922871877861460) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 8191327223218675843084) (lf 3309929) (lf 3309929))) (node (node (lf 2886000675) (lf 10469720092) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 918844280247222330) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 136354877866086) (lf 62129856929895) (lf 62129856929895)) (node (lf 117656804573224) (lf 8560036932408750424090) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 132504104607917) (lf 1008922871206674472) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 918839884214009920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186360) (lf 1130507971886301232) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 1026926277485690944) (lf 891820483057057828) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 112711552868493) (lf 1117019160485757030) (lf 8560262132181328658494) (lf 112711552868493)) (node (lf 13624713411) (lf 8855355984270085161004) (lf 13624713411) (lf 13624713411)) (node (lf 140752589652184) (lf 8265096220299510841420) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522881) (lf 891813890416492552) (lf 3522881) (lf 3522881))) (node (node (lf 101165137297544) (lf 7527136358968959959068) (lf 101165137297544) (lf 101165137297544)) (node (lf 48933166964745) (lf 8412634131997808754742) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139051561) (lf 14362034262) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424633) (lf 828753600833699860) (lf 3424633) (lf 3424633))) (node (node (lf 100066766635142) (lf 864785690750451752) (lf 100066766635142) (lf 100066766635142)) (node (lf 184724396539976) (lf 1080976068271767610) (lf 184724396539976) (lf 184724396539976)) (node (lf 1153054011731837160) (lf 1130534357481406472) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 900814492534374444) (lf 7969903251635556663322) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 12416606357) (lf 1035951066443415592) (lf 12416606357) (lf 12416606357)) (node (lf 123709622509781) (lf 8486466149786613104704) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056413) (lf 1130525565012131902) (lf 2056413) (lf 2056413)) (node (lf 1035937874786959432) (lf 909828290939273254) (lf 1035937874786959432) (lf 1035937874786959432)))))) (node (node (node (node (node (lf 548869) (lf 13422878792) (lf 7305766428382346068006) (lf 548869)) (node (lf 1499191) (lf 1035953265466703912) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1035933474257322048) (lf 15101272279) (lf 15101272279)) (node (lf 17249018097) (lf 1130534361642156102) (lf 17249018097) (lf 17249018097))) (node (node (lf 6346382602072256233604) (lf 1106026) (lf 8560181070686570725444) (lf 6346382602072256233604)) (node (lf 15235342531) (lf 8412670155297269645356) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 9150539935839179931724) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7969849198544423469064) (lf 3162439) (lf 3162439))) (node (node (lf 118759605043336) (lf 8412580074508629049372) (lf 118759605043336) (lf 118759605043336)) (node (lf 48933166948361) (lf 954863182601158710) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 9150593984532266614870) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 1026937269984591930) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 1130488178931875862) (lf 1007735) (lf 1007735)) (node (lf 1035922481355735084) (lf 108856349065248) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 1335443) (lf 1035944471588290644) (lf 7453277332776530870314) (lf 1335443)) (node (lf 1515703) (lf 7084369473998944649260) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357961242) (lf 1116998268758081600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 8191029983444245594120) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 85769020833820) (lf 1812111379) (lf 1812111379)) (node (lf 125907840311491) (lf 1026915280154820652) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 8855446073854818779212) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375445) (lf 828743704692031500) (lf 3375445) (lf 3375445))) (node (node (lf 33537050976269) (lf 7896125283639350624284) (lf 33537050976269) (lf 33537050976269)) (node (lf 972888033719779464) (lf 8412724203990356328502) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030211084363) (lf 868442) (lf 61030211084363) (lf 61030211084363)) (node (lf 954848891969896476) (lf 828759098526138390) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 11544125578) (lf 131948912001064) (lf 11544125578) (lf 11544125578)) (node (lf 102762974726248130400632852) (lf 1080987063388209210) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 1130507970409906202) (lf 1859763) (lf 1859763)) (node (lf 1035927979182309430) (lf 972886377069330464) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 13221568645) (lf 123154631229530) (lf 882809992917844030) (lf 13221568645)) (node (lf 4362575917) (lf 1035922479140782124) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 8265096218100487585864) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 747672307484622856) (lf 3178785) (lf 3178785))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 8412670172896167501956) (lf 100061598400566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777095) (lf 8486466160781729382484) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 7305658327697637818380) (lf 3490145) (lf 3490145))) (node (node (lf 516123) (lf 116558702215196) (lf 516123) (lf 516123)) (node (lf 113263322349706) (lf 918839882200645690) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693645) (lf 9150621013826612281444) (lf 7315693645) (lf 7315693645)) (node (lf 94567328481320) (lf 101165404782618) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 1062946280693907596) (lf 1035937872303685672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 8412616123096857378880) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1130507971215212582) (lf 16577781943) (lf 16577781943)) (node (lf 131950724382778) (lf 1071950177184858148) (lf 131950724382778) (lf 131950724382778)))) (node (node (node (lf 1155211) (lf 15033524320) (lf 1044946176573243466) (lf 1155211)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 8855464086054305038408) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 828755799051681800) (lf 3424567) (lf 3424567))) (node (node (lf 963870385950048390) (lf 918820090991296540) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486430125394151096454) (lf 900819987072614454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 8855464092651374805076) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 6272586620770541846548) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 123155772080156) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 109958276907066) (lf 13893198023) (lf 13893198023)) (node (lf 16040902862) (lf 138001460928574) (lf 16040902862) (lf 16040902862)) (node (lf 126452897726504) (lf 7969759136447480545306) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 131953275011216) (lf 1117009263874179112) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332287348821) (lf 954868680159297600) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 104465953628222) (lf 1007723) (lf 1007723)) (node (lf 1116998270033264704) (lf 7305676356389798494246) (lf 1116998270033264704) (lf 1116998270033264704))))) (node (node (node (node (lf 1106053) (lf 1035940073541779532) (lf 7453376409769309945894) (lf 1106053)) (node (lf 65425170161703) (lf 15301640232) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 8412724209487914467392) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248952513) (lf 828743704423596040) (lf 17248952513) (lf 17248952513))) (node (node (lf 7527046286980775231620) (lf 16107266160) (lf 8191264204709729747014) (lf 7527046286980775231620)) (node (lf 55531042021443) (lf 8265105209906579554348) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 8412679180088710447180) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 8560172030501967134728) (lf 3342663) (lf 3342663))) (node (node (lf 10470252682) (lf 9150449837458353291292) (lf 10470252682) (lf 10470252682)) (node (lf 7047028745) (lf 8855392018564662329398) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803303) (lf 8855473100950141190230) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 828747003898052630) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 963870381587218472) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839151123) (lf 14227767354) (lf 5839151123) (lf 5839151123)) (node (lf 1007715) (lf 1130500273559961622) (lf 1007715) (lf 1007715)) (node (lf 1116987274916986924) (lf 999890383049900064) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 7969849217236121141290) (lf 872488965)) (node (lf 16711622839) (lf 7896026213243641315372) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 136352327729216) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 74769206870024) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 6715389547731715719196) (lf 10403094675) (lf 10403094675)) (node (lf 125908377215173) (lf 1035922479409578028) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757943210180) (lf 8855464088253328293964) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490133) (lf 828747003226963980) (lf 3490133) (lf 3490133))) (node (node (lf 86322065875085) (lf 918820093004709916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874296242312) (lf 9150593966940080570422) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 109412288176133265261609034) (lf 1026943867457142880) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 85771235835932) (lf 891813891356016662) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 26941055131685) (lf 963875879145439272) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 126450951569466) (lf 119311307530437) (lf 119311307530437)) (node (lf 958565) (lf 1130525562596212762) (lf 958565) (lf 958565)) (node (lf 12214919222) (lf 765703198936973348) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 882786900221427845) (lf 131950724382810) (lf 999903583229689918) (lf 882786900221427845)) (node (lf 35738356244535) (lf 11543199788) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008927826794610844) (lf 116561655005256) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162407) (lf 972852292208590856) (lf 3162407) (lf 3162407))) (node (node (lf 1286293) (lf 7379517370382741323804) (lf 1286293) (lf 1286293)) (node (lf 1468229558448218178) (lf 12214288438) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 135805726941383) (lf 117661971955796) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 8560054939110678544396) (lf 3424613) (lf 3424613))) (node (node (lf 778303) (lf 8486466129995403804700) (lf 778303) (lf 778303)) (node (lf 5167947789) (lf 1008911876090232890) (lf 5167947789) (lf 5167947789)) (node (lf 16175177933) (lf 9150666049822886068324) (lf 16175177933) (lf 16175177933)) (node (lf 105562176487464) (lf 972862187813208090) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 35737416605737) (lf 954875276826345512) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 109964048269376) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583272) (lf 1044926381270302758) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 900825487919087680) (lf 1071953475719790628) (lf 900825487919087680) (lf 900825487919087680)))) (node (node (node (lf 1155085) (lf 1080989264223535204) (lf 1071984267011932264) (lf 1155085)) (node (lf 140750441922744) (lf 109962706092076) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517664) (lf 1117002666804592712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440955) (lf 828759097586614280) (lf 3440955) (lf 3440955))) (node (node (lf 12416376969) (lf 1008892084880883740) (lf 12416376969) (lf 12416376969)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 126458065109076) (lf 66527500754985) (lf 66527500754985)) (node (lf 3482023) (lf 7969687075554907602964) (lf 3482023) (lf 3482023))) (node (node (lf 10773348921001831055364) (lf 8855473069064303984668) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040714439) (lf 954875276826345530) (lf 16040714439) (lf 16040714439)) (node (lf 7584161841) (lf 137997836386312) (lf 7584161841) (lf 7584161841)) (node (lf 131950724382760) (lf 1071957876719599642) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 3959873587) (lf 117654858416168) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 954868681233039424) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007709) (lf 138002266783818) (lf 1007709) (lf 1007709)) (node (lf 954873081225707592) (lf 7010555472807673069606) (lf 954873081225707592) (lf 954873081225707592))))) (node (node (node (node (lf 1597573) (lf 1080976070084001868) (lf 8781541983078813581350) (lf 1597573)) (node (lf 105015777091735) (lf 15435874344) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 123158187999296) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 675614713312362504) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 819740897712603164) (lf 8781623065464292442182) (lf 1695883)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 1026932871938129996) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293515) (lf 8560181037701221892104) (lf 3293515) (lf 3293515))) (node (node (lf 18143888236565) (lf 7896107269240841109532) (lf 18143888236565) (lf 18143888236565)) (node (lf 110514274869385) (lf 8265105215404137693238) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 136353804124246) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539325) (lf 747680004065984534) (lf 3539325) (lf 3539325))) (node (node (lf 57727649128457) (lf 100062672109608) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 1080981565829988410) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 1130534358420930582) (lf 2056439) (lf 2056439)) (node (lf 900819990360948790) (lf 108863999754272) (lf 900819990360948790) (lf 900819990360948790)))) (node (node (node (lf 1409392645) (lf 1008923973604081750) (lf 855785096081817648) (lf 1409392645)) (node (lf 16711688377) (lf 8855256905078282829868) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 8265060189303468556360) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 855758700152094728) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 7527046286976412385308) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 11543593004) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8855473095452583051340) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 7969687071156861091852) (lf 3342681) (lf 3342681))) (node (node (lf 120956816408716) (lf 7896161312436369653788) (lf 120956816408716) (lf 120956816408716)) (node (lf 1486237360156401730) (lf 125356540198966) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1941613) (lf 8855473106447699329120) (lf 1941613) (lf 1941613)) (node (lf 1035913685262712860) (lf 7969849206241004863510) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 59926403964941) (lf 105560230330408) (lf 59926403964941) (lf 59926403964941)) (node (lf 990910679573217428) (lf 868410) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147479) (lf 16845832224) (lf 8121147479) (lf 8121147479)) (node (lf 116557561364538) (lf 891803990382395428) (lf 116557561364538) (lf 116557561364538)))) (node (node (node (lf 1630343) (lf 1026943869403299936) (lf 909834889216999492) (lf 1630343)) (node (lf 12886466742) (lf 7896071249239915102252) (lf 12886466742) (lf 12886466742)) (node (lf 123710025162959) (lf 9150548940839411433544) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 6494001586253917896712) (lf 3309867) (lf 3309867))) (node (node (lf 1745045) (lf 819740900128636956) (lf 1745045) (lf 1745045)) (node (lf 118210990497987) (lf 7896071254737473241142) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 14227816532) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 972878683977744396) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 1026906483659063324) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 1080969471201902650) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 15435907174) (lf 15906480301) (lf 15906480301)) (node (lf 112159246352424) (lf 828753601236353050) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 1369129474381414440) (lf 1117004865827602472) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122609976533143) (lf 8265060184905422045248) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185305) (lf 1130512369530224682) (lf 141303956185305) (lf 141303956185305)) (node (lf 105562445135936) (lf 127555697704996) (lf 105562445135936) (lf 105562445135936)))) (node (node (node (lf 1207006484530044932) (lf 126453166194790) (lf 8781541996272953114686) (lf 1207006484530044932)) (node (lf 5570601027) (lf 8412634126500250615852) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564942040) (lf 136352864600136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 8781442887394336833544) (lf 3375425) (lf 3375425))) (node (node (lf 14563844233) (lf 1116978477548388380) (lf 14563844233) (lf 14563844233)) (node (lf 5973286983) (lf 7896125297933001785398) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 131955623329876) (lf 62129454227497) (lf 62129454227497)) (node (lf 3252619) (lf 855765297221861396) (lf 3252619) (lf 3252619))) (node (node (lf 1324114369164148775) (lf 136349911810076) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 7583932489) (lf 1026932871938015290) (lf 7583932489) (lf 7583932489)) (node (lf 141303419363505) (lf 1130507969201946632) (lf 141303419363505) (lf 141303419363505)) (node (lf 1138728) (lf 8560145018799807512602) (lf 1138728) (lf 1138728))) (node (node (lf 1466515) (lf 136347495645224) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 963875879414054976) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020074998952721350716) (lf 1130512370872401982) (lf 14020074998952721350716) (lf 14020074998952721350716)) (node (lf 1008916277022687304) (lf 855785095410728998) (lf 1008916277022687304) (lf 1008916277022687304))))) (node (node (node (node (lf 1597575) (lf 116557561413716) (lf 8781650069469870669862) (lf 1597575)) (node (lf 135802505322647) (lf 1117024657037197352) (lf 135802505322647) (lf 135802505322647)) (node (lf 9150593986187843240136) (lf 1035933474525855808) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326211) (lf 7010438362724686807048) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 954848888546983964) (lf 8560262138778398425162) (lf 11879456909)) (node (lf 112713432342723) (lf 1008900881645305900) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678058756990325784612) (lf 13690945612) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211601) (lf 8191327221019652587528) (lf 3211601) (lf 3211601))) (node (node (lf 33537051025421) (lf 8855337961075482624028) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107668906181) (lf 117659958689846) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 15301640282) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 85770967138332) (lf 828753600967917590) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 1342104577746755618) (lf 105557411708968) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 51132995625029) (lf 131948912263226) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 765696606900404250) (lf 2056419) (lf 2056419)) (node (lf 963870385144250422) (lf 972881979022753824) (lf 963870385144250422) (lf 963870385144250422)))) (node (node (node (lf 4630683653) (lf 1080981567373705302) (lf 7969849220534656024624) (lf 4630683653)) (node (lf 94905178115550791936065562) (lf 954857684640153644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820701) (lf 9150503904843137646664) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 972852292208558088) (lf 3277077) (lf 3277077))) (node (node (lf 1243008891726479364) (lf 8412490002516081475612) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7822338331541218279556) (lf 864791188308705334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777123) (lf 131955086458956) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490139) (lf 855760899175350284) (lf 3490139) (lf 3490139))) (node (node (lf 270359) (lf 8486457122796149047324) (lf 270359) (lf 270359)) (node (lf 927853687049044106) (lf 12214681654) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 15033253984) (lf 7315742765) (lf 7315742765)) (node (lf 1116978478823964700) (lf 7969885235038023893014) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 97318390292621) (lf 954873077803057192) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 138000520839204) (lf 16712130791) (lf 16712130791)) (node (lf 125353654517818) (lf 1071947978161569828) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 1188989886728839172) (lf 1080987064931844192) (lf 972886383511928902) (lf 1188989886728839172)) (node (lf 1581121) (lf 8486367059599694495788) (lf 1581121) (lf 1581121)) (node (lf 123160269340878) (lf 1117002666804461640) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 118211393151171) (lf 105565330604086) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 8855446078252865290324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 8560262104693537964044) (lf 3359083) (lf 3359083))) (node (node (lf 11476983971) (lf 8412724189696705167388) (lf 11476983971) (lf 11476983971)) (node (lf 1062962225558880396) (lf 954873077803057210) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16108085478) (lf 16107044970) (lf 16108085478) (lf 16108085478)) (node (lf 9328869416) (lf 6494019610548032061466) (lf 9328869416) (lf 9328869416))) (node (node (lf 132503030833297) (lf 1026937269984591912) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 8855355995265201438784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315055288) (lf 1130512369932877872) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 1035933476740448320) (lf 972886377069330468) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 95118293049477) (lf 1117019160754192486) (lf 8781650082664010203198) (lf 95118293049477)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8412670172889455689804) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 972878683709308936) (lf 3547567) (lf 3547567))) (node (node (lf 118757323341960) (lf 7822284264148849655836) (lf 118757323341960) (lf 118757323341960)) (node (lf 57729259986953) (lf 8486421108292781178934) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 8412724221582542372950) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 7305658332095684329492) (lf 3449251) (lf 3449251))) (node (node (lf 126455045701766) (lf 954857684640038952) (lf 126455045701766) (lf 126455045701766)) (node (lf 184725470281800) (lf 13690830906) (lf 184725470281800) (lf 184725470281800)) (node (lf 1085498367919587504) (lf 1130488178260787212) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 918828891312324652) (lf 8191327230915257237530) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 1507506) (lf 123152416636968) (lf 1507506) (lf 1507506)) (node (lf 119311441764553) (lf 8855401031261475225664) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105581) (lf 1130534361105285182) (lf 2105581) (lf 2105581)) (node (lf 109960491778120) (lf 972878685722574886) (lf 109960491778120) (lf 109960491778120)))))) (node (node (node (node (node (lf 286739) (lf 954875280517398604) (lf 7969849215037097885734) (lf 286739)) (node (lf 34638307680295) (lf 125351439925288) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043081) (lf 105560230543424) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018081) (lf 5534653800828964536328) (lf 17249018081) (lf 17249018081))) (node (node (lf 7526974222789667537028) (lf 1138794) (lf 8781541999571487998020) (lf 7526974222789667537028)) (node (lf 8338874188302428700867) (lf 954857686116761644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 116561923440716) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 8560145008904202862600) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 8486367050803601473564) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404901) (lf 123159664394326) (lf 132506789404901) (lf 132506789404901)) (node (lf 3219847) (lf 7969885233938512265236) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 11543085096) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 1035944469373550650) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 137998775877654) (lf 974947) (lf 974947)) (node (lf 94567328989228) (lf 792724797103849504) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1597587) (lf 116557561544788) (lf 8560081977201117233194) (lf 1597587)) (node (lf 16711622839) (lf 7379517379178834346028) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 12885770304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 8559964864919107715080) (lf 3178761) (lf 3178761))) (node (node (lf 3422724115) (lf 1080949679992406044) (lf 3422724115) (lf 3422724115)) (node (lf 125908377182403) (lf 8855464070661142249516) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757943210210) (lf 9150593979034708475980) (lf 129757943210210) (lf 129757943210210)) (node (lf 3391829) (lf 7010429357724455305228) (lf 3391829) (lf 3391829))) (node (node (lf 85837127663781805736280084) (lf 918820091930968092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044945627757707400) (lf 8486511180285328752694) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030211084331) (lf 16107044954) (lf 61030211084331) (lf 61030211084331)) (node (lf 954848892238331932) (lf 7305703369191469744150) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 94569476931722) (lf 475176) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974708232082422267924) (lf 15033172026) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 1130511268944838682) (lf 1728691) (lf 1728691)) (node (lf 100064887128118) (lf 999907975236206624) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 10000375941) (lf 125353654517850) (lf 891817192172601406) (lf 10000375941)) (node (lf 4362575901) (lf 94565114003500) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 8412670170690432434248) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 792708304429416456) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 1630279) (lf 1008906378532044854) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 963886875604074580) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 8560036924712169029644) (lf 3514795) (lf 3514795))) (node (node (lf 778267) (lf 963856088204754972) (lf 778267) (lf 778267)) (node (lf 1679437) (lf 954868679756480570) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 126459138850916) (lf 7315693613) (lf 7315693613)) (node (lf 100064886702120) (lf 855768595756744730) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 129753983303820) (lf 1080973869248479272) (lf 129753983303820) (lf 129753983303820)) (node (lf 103367511432038939215151174) (lf 900825485704495168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 1130512369261789222) (lf 16577650871) (lf 16577650871)) (node (lf 136348770959418) (lf 101166881308708) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 1269899) (lf 1035953267681312868) (lf 1044953873154637912) (lf 1269899)) (node (lf 141300197695665) (lf 7527172396562072010796) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338081) (lf 9150611991234194735176) (lf 6510338081) (lf 6510338081)) (node (lf 3522871) (lf 7305676339897124077576) (lf 3522871) (lf 3522871))) (node (node (lf 10134659209) (lf 954848888547131420) (lf 10134659209) (lf 10134659209)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 9150611997831264501844) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375473) (lf 828747003763834900) (lf 3375473) (lf 3375473))) (node (node (lf 55528357437477) (lf 1026906484061798428) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 1080973869248479290) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1130485978969063432) (lf 1974385) (lf 1974385)) (node (lf 126453166161960) (lf 855785094605422618) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 1080969475564863632) (lf 14227767336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106603593) (lf 8265096213702441074752) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007707) (lf 104465953677374) (lf 1007707) (lf 1007707)) (node (lf 12886007872) (lf 8560054953404329705510) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1138821) (lf 1035940073810214988) (lf 7969885243834116915238) (lf 1138821)) (node (lf 11437512784544503578662) (lf 126450951569448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 8486511185782886891584) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 7231790284410349322248) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187979) (lf 16644104312) (lf 8781560015069509140550) (lf 1187979)) (node (lf 46734412161093) (lf 8412679162496524402732) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930430972003) (lf 8855401037858544992332) (lf 59930430972003) (lf 59930430972003)) (node (lf 3457353) (lf 7453376393276635529224) (lf 3457353) (lf 3457353))) (node (node (lf 85772310036618) (lf 105563585773596) (lf 85772310036618) (lf 85772310036618)) (node (lf 99135754527523827993837576) (lf 9150539923744552026166) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404873) (lf 126458199326806) (lf 132506789404873) (lf 132506789404873)) (node (lf 3441021) (lf 7010456384819777716246) (lf 3441021) (lf 3441021))) (node (node (lf 26940786647049) (lf 1008906378532012072) (lf 26940786647049) (lf 26940786647049)) (node (lf 102157552558725185994768402) (lf 1008923970718318650) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007699) (lf 1130507970141470742) (lf 1007699) (lf 1007699)) (node (lf 11543863340) (lf 101166478606368) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 8191210146121038413866) (lf 1409359877)) (node (lf 1581241) (lf 8264961094718503436332) (lf 1581241) (lf 1581241)) (node (lf 6241869909) (lf 7822338331533634011208) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 747672307484590088) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 774704901707366428) (lf 10403111059) (lf 10403111059)) (node (lf 117111478853765) (lf 8855473077860397006892) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 9150611993433217990732) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7010456379322219577356) (lf 3359063) (lf 3359063))) (node (node (lf 121506572181645) (lf 8855355975473992138780) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 8855464099248444571744) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 1008892087498440732) (lf 999900282413105174) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 26941055131661) (lf 105559156588584) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1080990361923141690) (lf 119311307415701) (lf 119311307415701)) (node (lf 958549) (lf 1130534358689366042) (lf 958549) (lf 958549)) (node (lf 12214951990) (lf 792724797103849508) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1122439) (lf 136348770959450) (lf 1044939579503476798) (lf 1122439)) (node (lf 4362592311) (lf 7379562415175108132908) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1044909887320260616) (lf 3309863) (lf 3309863))) (node (node (lf 14295474325) (lf 7527091322972686172188) (lf 14295474325) (lf 14295474325)) (node (lf 1468229559387750471) (lf 7379562420672666271798) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407143297191) (lf 1008922871206723668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 8560081960708442816524) (lf 3457381) (lf 3457381))) (node (node (lf 4362346525) (lf 8855401011470265925660) (lf 4362346525) (lf 4362346525)) (node (lf 59928551661581) (lf 1026926274868150330) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177901) (lf 131956697071716) (lf 16175177901) (lf 16175177901)) (node (lf 105562444922920) (lf 1071941381091754010) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 62125695672361) (lf 1008918473160097832) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 7822338327135587500096) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583256) (lf 1130500274902138922) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 918839886428602432) (lf 104465953177636) (lf 918839886428602432) (lf 918839886428602432)))) (node (node (node (lf 42334217805837) (lf 1117018060974129252) (lf 7969885257028256448574) (lf 42334217805837)) (node (lf 140750441873584) (lf 7822338316140471222316) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025212121) (lf 13422641224) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506491) (lf 7305703361494888349704) (lf 3506491) (lf 3506491))) (node (node (lf 14563860617) (lf 1026906483658801180) (lf 14563860617) (lf 14563860617)) (node (lf 4899528773) (lf 9150485880549023481910) (lf 4899528773) (lf 4899528773)) (node (lf 57731273269289) (lf 1080980466318524500) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359091) (lf 8781343814799604269076) (lf 3359091) (lf 3359091))) (node (node (lf 56628540153895) (lf 126454307012636) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040845519) (lf 963882476215304250) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992432) (lf 1130494775062216712) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 136348502523944) (lf 7453340374375221149722) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 3691405331) (lf 1080981565829988392) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 8855392024062220468288) (lf 66526426882121) (lf 66526426882121)) (node (lf 893021) (lf 138003206307928) (lf 893021) (lf 893021)) (node (lf 963880280480464968) (lf 7305703377987562766374) (lf 963880280480464968) (lf 963880280480464968))))) (node (node (node (node (lf 1138823) (lf 1117004866834595916) (lf 8781559997477323096102) (lf 1138823)) (node (lf 105015642841255) (lf 131948912394280) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 1026926275271098432) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 6124994647185017716744) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 85765799608348) (lf 8560289158177139441734) (lf 1695879)) (node (lf 55531042021381) (lf 94565114265644) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 112157300310092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391821) (lf 8781541966586139164680) (lf 3391821) (lf 3391821))) (node (node (lf 18143888236557) (lf 900805693421453340) (lf 18143888236557) (lf 18143888236557)) (node (lf 128107668906183) (lf 8412679167994082541622) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 123152416637018) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 101165136347158) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 1080963973643681832) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 14362001466) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 137999044313114) (lf 2023651) (lf 2023651)) (node (lf 918834388870463542) (lf 118759604551712) (lf 918834388870463542) (lf 918834388870463542)))) (node (node (node (lf 2483134469) (lf 1026938371845161046) (lf 891813893100847152) (lf 2483134469)) (node (lf 34638576050203) (lf 100067101294636) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 8412634141893413404744) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 882780298318970888) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 9150666019036560490540) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1080976068272013388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 8781343810401557757964) (lf 3359067) (lf 3359067))) (node (node (lf 990878240020267148) (lf 954848888949997596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1486246156249423938) (lf 8855473083357955145782) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 7584194667) (lf 9150621011627589025888) (lf 7584194667) (lf 7584194667)) (node (lf 85771235967004) (lf 8191210135125922136086) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 26941055082509) (lf 1116998268757737512) (lf 26941055082509) (lf 26941055082509)) (node (lf 972894631594852500) (lf 16107044922) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 138001460477984) (lf 8121147447) (lf 8121147447)) (node (lf 117656804573242) (lf 909818389160312868) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 1122313) (lf 1035951068658057312) (lf 972885284000301124) (lf 1122313)) (node (lf 1573055) (lf 864785692495446060) (lf 1573055) (lf 1573055)) (node (lf 123160269340878) (lf 117661166649416) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 828753600028393480) (lf 3391789) (lf 3391789))) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 127007083520195) (lf 8265006136212335362102) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266164902) (lf 8412724220483030745172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408231) (lf 1044936278015803404) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 85769021243420) (lf 2617548835) (lf 2617548835)) (node (lf 130305886822541) (lf 1116998268757737530) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 9150666050922397696102) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 112159514787880) (lf 7010510430214329516058) (lf 112159514787880) (lf 112159514787880))) (node (node (lf 1369155862660481064) (lf 13690830888) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 9076798002144061571270) (lf 8412634137495366893632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 1130525563669954602) (lf 136904835801273) (lf 136904835801273)) (node (lf 1008911878707740736) (lf 130854232637476) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 86321394720901) (lf 1080990363466727526) (lf 8191264200311683235902) (lf 86321394720901)) (node (lf 5033746499) (lf 8486421102795223040044) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 7896161338824648720460) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 855785093397463048) (lf 3408193) (lf 3408193))) (node (node (lf 14564139157) (lf 10469457948) (lf 14564139157) (lf 14564139157)) (node (lf 7047028807) (lf 918834385582129206) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 136353669906516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 891794094777696276) (lf 3375481) (lf 3375481))) (node (node (lf 1324114369164140578) (lf 819749693805658152) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7584096333) (lf 1035940071326974010) (lf 7584096333) (lf 7584096333)) (node (lf 132507057856689) (lf 1130512367248523272) (lf 132507057856689) (lf 132507057856689)) (node (lf 94567328596012) (lf 8781505947684724785178) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 12282388643) (lf 737320) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 8265105220901695832128) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 1130514569895690302) (lf 2105595) (lf 2105595)) (node (lf 1026930675263766600) (lf 882806693175001126) (lf 1026930675263766600) (lf 1026930675263766600))))) (node (node (node (node (lf 1204363) (lf 1008922873824018516) (lf 8781695105466144456742) (lf 1204363)) (node (lf 9076653869361651925142) (lf 16107044904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278171) (lf 8855473088855513284672) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 7231799291609604079624) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 963856087935942684) (lf 8781695136252470034526) (lf 11879456905)) (node (lf 117111478853827) (lf 8855446056262632734764) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 8412724216084984234060) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 8560262102494514708488) (lf 3244369) (lf 3244369))) (node (node (lf 18143888187405) (lf 9150485866255372320796) (lf 18143888187405) (lf 18143888187405)) (node (lf 119310502109321) (lf 1008906378532306998) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 1080990361923141722) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 85771235573788) (lf 7010510428015306260502) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 1342130966025822242) (lf 116553870164008) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 51133264076869) (lf 737338) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 1130496975293464602) (lf 2056403) (lf 2056403)) (node (lf 100064886997046) (lf 999903577189629984) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 4630814725) (lf 1117010364392734806) (lf 7969885249331675054128) (lf 4630814725)) (node (lf 4362575931) (lf 963864884029112364) (lf 4362575931) (lf 4362575931)) (node (lf 6241755165) (lf 112163608428616) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 999873890375434248) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046450943836164) (lf 8486276978811053899804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8412634141899923931268) (lf 900819985864540214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643271) (lf 136353133035596) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 891789696731185164) (lf 3318163) (lf 3318163))) (node (node (lf 516129) (lf 954848890023739420) (lf 516129) (lf 516129)) (node (lf 927853687049044106) (lf 131953610063926) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 131956428636256) (lf 7584194661) (lf 7584194661)) (node (lf 10470088732) (lf 8191246163922941165590) (lf 10470088732) (lf 10470088732))) (node (node (lf 130304007577741) (lf 109957203165224) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 7896107289032050409536) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 1130500274633703462) (lf 16712130775) (lf 16712130775)) (node (lf 126452897726522) (lf 792726996127137828) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 9731907717) (lf 1117015861950873696) (lf 999907981276201030) (lf 9731907717)) (node (lf 1441187619047702576) (lf 864785693569187884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967029966) (lf 13422510152) (lf 14967029966) (lf 14967029966)) (node (lf 3309873) (lf 8560036922513145774088) (lf 3309873) (lf 3309873))) (node (node (lf 14429642899) (lf 100066027552796) (lf 14429642899) (lf 14429642899)) (node (lf 127008023044291) (lf 7527172402059630149686) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 9150593983432754987092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 7305586274501646270484) (lf 3391851) (lf 3391851))) (node (node (lf 12013854883) (lf 8486511165991677591580) (lf 12013854883) (lf 12013854883)) (node (lf 1062970472097464460) (lf 109957203165242) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235982) (lf 16643981418) (lf 131957436235982) (lf 131957436235982)) (node (lf 123154362794024) (lf 828755800259641370) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 132504104607889) (lf 1035944469373550632) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061472918) (lf 9150503900445091135552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531562716496056) (lf 1130514568956166192) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 105562445267008) (lf 999907975236206628) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 112710479093893) (lf 15436177510) (lf 8781695118660283990078) (lf 112710479093893)) (node (lf 15235326147) (lf 112161729380396) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 8486457149184428113996) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 999900281473581064) (lf 3178821) (lf 3178821))) (node (node (lf 118759605059732) (lf 7896071240443822080028) (lf 118759605059732) (lf 118759605059732)) (node (lf 5973286981) (lf 8855355989767643299894) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 8486511197877514797142) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473785) (lf 891813891221798932) (lf 3473785) (lf 3473785))) (node (node (lf 1035927981061849222) (lf 1035922479140667432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184725470445644) (lf 963886874261880890) (lf 184725470445644) (lf 184725470445644)) (node (lf 1153054011731837104) (lf 137998104789004) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 954857688062918700) (lf 8781623041275036631066) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 12349489300) (lf 1080987063388209192) (lf 12349489300) (lf 12349489300)) (node (lf 14564384981) (lf 117660629778496) (lf 14564384981) (lf 14564384981)) (node (lf 2105565) (lf 1130522266879852612) (lf 2105565) (lf 2105565)) (node (lf 1080973870792310856) (lf 999900283486847014) (lf 1080973870792310856) (lf 1080973870792310856)))))) (node (node (node (node (node (lf 548899) (lf 112159514902604) (lf 8560145025396877279270) (lf 548899)) (node (lf 30239992635415) (lf 1080989262411497512) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 1116998268757950528) (lf 14564384969) (lf 14564384969)) (node (lf 17249018049) (lf 5534689829625983565832) (lf 17249018049) (lf 17249018049))) (node (node (lf 7527046280383705464964) (lf 1117024658312331376) (lf 8560199085085080240196) (lf 7527046280383705464964)) (node (lf 1613893) (lf 8855392013067104190508) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 963882476483821644) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 864776897476165660) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047159881) (lf 8412670160794827784246) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 8855464093750886432854) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375485) (lf 8191246162823429537812) (lf 3375485) (lf 3375485))) (node (node (lf 26940786663433) (lf 100059450884136) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 116555346772026) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 1130494776001740822) (lf 974931) (lf 974931)) (node (lf 1080958477629521964) (lf 101166210138144) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 1597603) (lf 1080980467862077524) (lf 972878685991010346) (lf 1597603)) (node (lf 12953526455) (lf 7527091331768779194412) (lf 12953526455) (lf 12953526455)) (node (lf 104576584816600607743361050) (lf 9150666030031676768320) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 6125012661583527231496) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 1116978477548240924) (lf 5570256915) (lf 5570256915)) (node (lf 117111747322053) (lf 9150611975841031946284) (lf 117111747322053) (lf 117111747322053)) (node (lf 127558718603460) (lf 123158993305676) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424597) (lf 6125012663782550487052) (lf 3424597) (lf 3424597))) (node (node (lf 85837127663780156267462668) (lf 8265060165114212745244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8560262138234951729288) (lf 1008906379203444790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930565173291) (lf 16643981402) (lf 59930565173291) (lf 59930565173291)) (node (lf 963856091224653852) (lf 7969786155846221561878) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 11476942986) (lf 918839882200645672) (lf 11476942986) (lf 11476942986)) (node (lf 102762974726246480931749908) (lf 125351439925306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1126035161941164210) (lf 1130512368456482842) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1080963975456096310) (lf 1044943972181000224) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 13221601413) (lf 126453166162010) (lf 909831590682116158) (lf 13221601413)) (node (lf 4094009373) (lf 1080958476085575724) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 954873079279550536) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 101164196855816) (lf 3178789) (lf 3178789))) (node (node (lf 14295408787) (lf 819740897981153308) (lf 14295408787) (lf 14295408787)) (node (lf 56630687899719) (lf 1026920777309962294) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 8855401042256591503444) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 828755799320117260) (lf 3375461) (lf 3375461))) (node (node (lf 516119) (lf 8265105201110486532124) (lf 516119) (lf 516119)) (node (lf 5167996997) (lf 963875879145439290) (lf 5167996997) (lf 5167996997)) (node (lf 7315497005) (lf 1080989262411546724) (lf 7315497005) (lf 7315497005)) (node (lf 9060171816) (lf 891797393312579610) (lf 9060171816) (lf 9060171816))) (node (node (lf 129754184654988) (lf 1117002666804314152) (lf 129754184654988) (lf 129754184654988)) (node (lf 103367511405016791359471638) (lf 8855337980866691924032) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929)) (node (lf 1105978) (lf 972874282441244708) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1400971) (lf 1035953267949748324) (lf 1071975470918910040) (lf 1400971)) (node (lf 106115624272048) (lf 8412616112101741101100) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332555800609) (lf 125357748158536) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 8560054936911655288840) (lf 3359035) (lf 3359035))) (node (node (lf 12416376981) (lf 963856087936090140) (lf 12416376981) (lf 12416376981)) (node (lf 8486466157489772093574) (lf 8412616117599299239990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 125358553464916) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408241) (lf 7010456383720266088468) (lf 3408241) (lf 3408241))) (node (node (lf 55528088969221) (lf 8855464061865049227292) (lf 55528088969221) (lf 55528088969221)) (node (lf 16040714443) (lf 1117002666804314170) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 1130488177992351752) (lf 62129856913457) (lf 62129856913457)) (node (lf 9329000488) (lf 972878684917268506) (lf 9329000488) (lf 9329000488))) (node (node (lf 131954281685136) (lf 1008923970718318632) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526426882133) (lf 8412670166292385923136) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 138001461477438) (lf 1007675) (lf 1007675)) (node (lf 12886040640) (lf 8781415882289246978086) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1204357) (lf 112159515033676) (lf 8191246172719034187814) (lf 1204357)) (node (lf 11437512784544503578646) (lf 1080990361923141672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 8855446067257749012544) (lf 136903762026697) (lf 136903762026697)) (node (lf 1157561459784024256) (lf 7305577260705321746440) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1187975) (lf 16644137080) (lf 8191327255104513048646) (lf 1187975)) (node (lf 55530505183301) (lf 963864885371519020) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139264581) (lf 9150548943038434689100) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162443) (lf 7969885227341442498568) (lf 3162443) (lf 3162443))) (node (node (lf 10403070090) (lf 7527172387765978988572) (lf 10403070090) (lf 10403070090)) (node (lf 119310502125765) (lf 116560447045686) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 1080981565830152278) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473789) (lf 7305604289999667413014) (lf 3473789) (lf 3473789))) (node (node (lf 57727649128485) (lf 1026920777309929512) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 1026938369496236090) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 1130514567211335702) (lf 811091) (lf 811091)) (node (lf 100064886734902) (lf 891809487940616224) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 2483101701) (lf 14228217940) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 16711688377) (lf 8412535047308448284716) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 7896125307828606435400) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 792708304429383688) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 7084324429206577840156) (lf 12013723795) (lf 12013723795)) (node (lf 125907571875973) (lf 126455380754476) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 125358016593996) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408215) (lf 7305604284502109274124) (lf 3408215) (lf 3408215))) (node (node (lf 86321998758028) (lf 9150503880653881835548) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979623499) (lf 1026920777712959542) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 125359358771296) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 1008892087766876188) (lf 1044936278686892054) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 59926672416811) (lf 1008911876090232872) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330671253) (lf 15435874362) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 137999849668640) (lf 2023543) (lf 2023543)) (node (lf 105562444922938) (lf 101166210138148) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 1237127) (lf 1106010) (lf 1071961177267748926) (lf 1237127)) (node (lf 4228341815) (lf 7527136367765052981292) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034775) (lf 8412679177889687191624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 1071931485487136776) (lf 3162411) (lf 3162411))) (node (node (lf 1220741) (lf 7822239228152575868956) (lf 1220741) (lf 1220741)) (node (lf 1468229559387742274) (lf 7527136373262611120182) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9076870068535266394310) (lf 1080980466318393428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 855785093665898508) (lf 3506533) (lf 3506533))) (node (node (lf 53330676293661) (lf 117658213859356) (lf 53330676293661) (lf 53330676293661)) (node (lf 100344827939107644646129676) (lf 1035933474257109050) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 136354743648356) (lf 15906676941) (lf 15906676941)) (node (lf 109960223064104) (lf 101165404815386) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 62126769446957) (lf 112157300195368) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 7896125303430559924288) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988130267224) (lf 138001058709546) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 954868683447631936) (lf 108863999754276) (lf 954868683447631936) (lf 954868683447631936)))) (node (node (node (lf 1206988891270258692) (lf 1117018061242564708) (lf 8191246185913173721150) (lf 1206988891270258692)) (node (lf 1597507) (lf 7896125292435443646508) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 9150666034429723279432) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522875) (lf 7969786148149640167432) (lf 3522875) (lf 3522875))) (node (node (lf 14564139159) (lf 85769020981276) (lf 14564139159) (lf 14564139159)) (node (lf 48933166964805) (lf 109963377180726) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 14227947604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391859) (lf 747678904554356756) (lf 3391859) (lf 3391859))) (node (node (lf 1324087979945549858) (lf 10469851164) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1071978770998051014) (lf 112156226453562) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419363561) (lf 1130500272620437512) (lf 141303419363561) (lf 141303419363561)) (node (lf 136348770959400) (lf 7969849208440028119066) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 1499315) (lf 14362001448) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 9150539929242110165056) (lf 53332287332425) (lf 53332287332425)) (node (lf 892989) (lf 138003608961118) (lf 892989) (lf 892989)) (node (lf 109960491647048) (lf 7969786164642314584102) (lf 109960491647048) (lf 109960491647048))))) (node (node (node (node (lf 1204359) (lf 963886877550231636) (lf 8560262118987189125158) (lf 1204359)) (node (lf 105015642841239) (lf 136347495776296) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 8855464081656258527296) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 6493929528659879837704) (lf 3293443) (lf 3293443))) (node (node (lf 113259362467974) (lf 864776894657396764) (lf 8781650087062056714310) (lf 113259362467974)) (node (lf 97926090784102505085681668) (lf 11543461932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1080976068271882316) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490125) (lf 7969903241739952013320) (lf 3490125) (lf 3490125))) (node (node (lf 51129505521691) (lf 8265042150715703230492) (lf 51129505521691) (lf 51129505521691)) (node (lf 119310502125705) (lf 8486466144289054965814) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 15033172058) (lf 136905372803273) (lf 136905372803273)) (node (lf 774704907143184412) (lf 891795194289324054) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 58827831877675) (lf 1116992771199516712) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 125351037190202) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 137999044345882) (lf 2023635) (lf 2023635)) (node (lf 954863185889493046) (lf 127555697704992) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 4630618117) (lf 1035945571099918422) (lf 972878686393663536) (lf 4630618117)) (node (lf 94905178124558541550665770) (lf 864785690750566444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 918844282260521032) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 891787497707929608) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 7895981168451274506268) (lf 1220629) (lf 1220629)) (node (lf 125908377182341) (lf 131952938975276) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 13691076684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 747674506507845644) (lf 3391835) (lf 3391835))) (node (node (lf 120956816359564) (lf 8265096193911231774748) (lf 120956816359564) (lf 120956816359564)) (node (lf 1486246157188956235) (lf 126456051843126) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7315742821) (lf 126458870415456) (lf 7315742821) (lf 7315742821)) (node (lf 1080949681804935196) (lf 8560145016600784257046) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 90673421238059478307651620) (lf 12885426216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990909030104334484) (lf 16643981370) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 138002265882656) (lf 7986798679) (lf 7986798679)) (node (lf 9328869434) (lf 972868784883023908) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 145138219294724) (lf 1035951068926492768) (lf 1044942878038360132) (lf 145138219294724)) (node (lf 12886466742) (lf 8265006130714777223212) (lf 12886466742) (lf 12886466742)) (node (lf 15034212566) (lf 1026930672914874440) (lf 15034212566) (lf 15034212566)) (node (lf 3457325) (lf 7010510420318724866056) (lf 3457325) (lf 3457325))) (node (node (lf 14295474325) (lf 8412535038512355262492) (lf 14295474325) (lf 14295474325)) (node (lf 118211393167559) (lf 8412580088802280210486) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 8486511196778003169364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 8560145011103226118156) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 1080949679992815644) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097464516) (lf 12885426234) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 131956831289446) (lf 1957999) (lf 1957999)) (node (lf 116557292929064) (lf 7305658335394219212826) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 1369155863667154984) (lf 963886874261880872) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8191327264458147414166) (lf 8486421113790339317824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 855780694075883568) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 1008911878976176192) (lf 972881979022753828) (lf 1008911878976176192) (lf 1008911878976176192)))) (node (node (node (lf 95118293082253) (lf 1080990363735162982) (lf 8191327250706466537534) (lf 95118293082253)) (node (lf 13356277955) (lf 918828889097732140) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668568) (lf 954875277229064268) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 882806691161735176) (lf 3440961) (lf 3440961))) (node (node (lf 14564139145) (lf 7379562406379015110684) (lf 14564139145) (lf 14564139145)) (node (lf 4899528713) (lf 8265060179407863906358) (lf 4899528713) (lf 4899528713)) (node (lf 66527500738601) (lf 1117010363385856086) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408249) (lf 891794094777729044) (lf 3408249) (lf 3408249))) (node (node (lf 127005875298467) (lf 94561892663336) (lf 127005875298467) (lf 127005875298467)) (node (lf 7584096329) (lf 112157300195386) (lf 7584096329) (lf 7584096329)) (node (lf 141303419314353) (lf 1130525561388253192) (lf 141303419314353) (lf 141303419314353)) (node (lf 864785695783780396) (lf 8191246166121964421146) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 12282388627) (lf 1026943867054456872) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498056) (lf 8412679173491640680512) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056429) (lf 1130522266477199422) (lf 2056429) (lf 2056429)) (node (lf 1035937874518523976) (lf 891813892429758502) (lf 1035937874518523976) (lf 1035937874518523976))))) (node (node (node (node (lf 1335435) (lf 1008922874092453972) (lf 828759099868315690) (lf 1335435)) (node (lf 9076626847213796245654) (lf 16643981352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 126456722931776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 7305586267904576503816) (lf 3482023) (lf 3482023))) (node (node (lf 96766755176584) (lf 1008892084880736284) (lf 96766755176584) (lf 96766755176584)) (node (lf 125907571876035) (lf 9150593961442522431532) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 8486511192379956658252) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 8560289124092278980616) (lf 3342673) (lf 3342673))) (node (node (lf 33537319477261) (lf 109961632350236) (lf 33537319477261) (lf 33537319477261)) (node (lf 128106595131529) (lf 1026920777310224438) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 15435874394) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 864776899690758172) (lf 7305658333195195957270) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1342130966965354539) (lf 117653516009512) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 48933972254741) (lf 1026943867054456890) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 1130500273828397082) (lf 2056371) (lf 2056371)) (node (lf 1008906381418037302) (lf 1044939574134423584) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 8560262124484747264048) (lf 9463472261)) (node (lf 4094124077) (lf 1008900880973905964) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 7896161336625625464904) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 1044909887320227848) (lf 3490077) (lf 3490077))) (node (node (lf 1220755) (lf 774704904928591900) (lf 1220755) (lf 1220755)) (node (lf 8412670170696942895236) (lf 918834384642457654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608643239) (lf 8265105231896812109908) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 1044912086343516172) (lf 3408225) (lf 3408225))) (node (node (lf 778273) (lf 8855392004271011168284) (lf 778273) (lf 778273)) (node (lf 113263389532298) (lf 136351656640566) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584194637) (lf 136354475212896) (lf 7584194637) (lf 7584194637)) (node (lf 10470121500) (lf 8560181045397803286550) (lf 10470121500) (lf 10470121500))) (node (node (lf 96768634470540) (lf 1008916274136809512) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232775720983) (lf 900825484630753344) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 101166210834470) (lf 16712130743) (lf 16712130743)) (node (lf 9329000506) (lf 101166478606372) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 13490004101) (lf 1117015862219309152) (lf 1044943977549987910) (lf 13490004101)) (node (lf 1441187619047702560) (lf 8855301941074556616748) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1843297) (lf 9150593976835685220424) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 8781397851398063046664) (lf 3359031) (lf 3359031))) (node (node (lf 14429905047) (lf 864776894657544220) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 7822320307239519846454) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 123159530176596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 7969669061156398088212) (lf 3441003) (lf 3441003))) (node (node (lf 15235080355) (lf 1008892085552283676) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 1008916274136809530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108085454) (lf 136355548954736) (lf 16108085454) (lf 16108085454)) (node (lf 125353386082344) (lf 7010528444612839030810) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 105564995944592) (lf 116555346772008) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798001593970114710) (lf 112163071557696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058409375531192) (lf 1130525564072607792) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 1080969473014235200) (lf 1071984262045827108) (lf 1080969473014235200) (lf 1080969473014235200)))) (node (node (node (lf 112711552835717) (lf 131950724382826) (lf 7969885260326791331908) (lf 112711552835717)) (node (lf 13624729795) (lf 7896161321232462676012) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 954875278302806092) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 1044936277747367944) (lf 3195205) (lf 3195205))) (node (node (lf 972878684649324680) (lf 864776896402423836) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7047028805) (lf 112162400469046) (lf 7047028805) (lf 7047028805)) (node (lf 62129453998121) (lf 1008923971389489238) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506553) (lf 972878684514615316) (lf 3506553) (lf 3506553))) (node (node (lf 126456052375686) (lf 94565113888808) (lf 126456052375686) (lf 126456052375686)) (node (lf 184725470445640) (lf 116554273030202) (lf 184725470445640) (lf 184725470445640)) (node (lf 1153054011731804336) (lf 1130507969470382092) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 963864887317676076) (lf 91262015537184) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 1458324) (lf 1117015860944044072) (lf 1458324) (lf 1458324)) (node (lf 123709622509769) (lf 1008911876090445888) (lf 123709622509769) (lf 123709622509769)) (node (lf 1941725) (lf 1130514570432561222) (lf 1941725) (lf 1941725)) (node (lf 1080973871060746312) (lf 1044936279760633894) (lf 1080973871060746312) (lf 1080973871060746312)))))))
set_option maxRecDepth 524288 in
private def p27364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c2c984d70212436c8d48d7d22ea454a6bec1391af946a62fc85f700d60d241ae8b7aa33f014404b4dfd8b36164c8cf42f985f20bc46fe51a786020de28d2c069068609e400d833f0bee025c04d90c4a34715941be51a186d20db470144c58abe158c2628580a33f157c2b1857109a546762fc85f506d211748cb8458a33717d42fb855f0ac6130c2c0519988ba11642fc859b0b2617d42af85630ae2134c8cbc3c908f146562fa85f70ad215f45da51938122079a8c8cdf304aa098c6f4518d9b86463412a518f84f2026c1b04db1a272374412c82191b1204ec6d8518d84c637026fdcdf11bf5462e0158072a1b744f45d7465b8abe158c2b284ad06f60f7432d41d7830e075c86d911e9bdf09d432dc2f70595084e0a281431bf2084c89f464ba23e192c30c8703095a196c2ad856503ad084e1098deea31318a402d4dcfa26e373a8c3c02f00b1461633391571b590ce62948338a30718a434e51818a522eca8bfc2a3095137866f084c31bb505ce0b990db03ad1bbe38586ef0b2145f6590824b1739015e0c1802f00ad45ee07a8478a2f312b42b1517780620162266c4cd0ac5194e35e86528d031bcc340468b8ce21a2a8bac0630376068a31cc02d0226016405dc639017537366e682351bb144e60339138a2e7457c13051718136077a8b7c06f00b245b63148634a2cf10ac1c4844f0845042e03285f903be026c0859117015604da8aac24303960982333c66722ce0154111911d22aa03e2334c70b0cd145ae34f86710c6d459e33382231b41457e37c86768c2f1af430b515d8b96456e2f986f70e161c22333c6670b3e07fa333d1550cce456c8ae822d1b414566073826a8c43188435550e7a1ce11aa333c6671765358e2cf91588d6f08b40fd46738e161ada333c667184a08b42cf915e8ccf28642f0825b047a094c6b18de7167607ac11c86670cd61c5437d86730dea198c8b382311ab945a60e8825ca2cf16d42e5820d03120972889c6670e2a444a37cc6fb0df145966d1911d1b19458e88e8da08d4b1c2c3525161819607f28afc1fd22aa36828adc25b22b62eca8aecb5122b72cec1258c249b030194015802d1afe3604055812b021918e631c87050c4d45668aa81fca2af36742948da8a23345340e485f52231084e1098258975b02645d651558156445a8a7cdb70276363a6c1d14f1b0604e46c251539b6204e409d8d9d223a3622327c7030c9d4536111912682eb056425a81748c531bcc3144daf830e45326c3d13b1b0e44746cc81391b5d361e89d8d87027636ba8a8c7150ccd453e09d81411b2945360168056a27b371c25a8dfe8c671c1431951239b3236a425a90e11b4d42de2c885f3216e1bb2363c4990b22448c3634d1d86d245025d6c063007e020a308c02b0c32016c0b88625000e184434182ca8c33192c32686110c321894344913d00b51a1e379868683ab15a46a88d1d175a065c0ea865b0c22192c8a481091b31452e1b2845ca29305640b85147896a09d41675145a22e008c0d3514382de447c0a981a71b9945061e9845c8cbb186432e513f828205146c8513d80060b2a6c5cd9f0282362a89dc59f04b208440fd513982b6069a89bc2630422094a89ac20304b644ca894d1290c9544ce0e990db02dd44c6381864aa25f17dc0e3512d8e061a0a895c065021544a63818624a24f08b412951258e0a18e26f8d125045a37c2892c253044637c2891c7150dd9448603381a28dbb1c2c36e511d80ca447288fc15902dd4476056810ea23708942ec46e98ada187e30f86e8a23309b412a511780ca043a332c2a7088a0ec2311c6230cc944560ae815f0b4d188631086fea22719cc12f511181be087a887c107024943c68788666a21b16dc16383c4a21707bc0fe5109844a176a877c60321dd441e06f83daa20b0e3c87b510384be083c880c6730cbf1c5432f50ff846207f287ec5170af143ee0668130a1f30e3c1fe90f7888e03341d945cd8b52173287ac5bd0812181c879c22f0bb51a9e37d86a68cdb1aec362866c8d6b1c5435a50f18e2a1bd2877c50b0bad43b628b85d68c3b1874331820ea1d70f14874c6a30d5b1c5435641dd83ba025a873c6f90df61b02872c5ad07ca0e0c1d050e3801e009415d433b84fe0cea870c06906c609fc1a150df860e0bd474750dd8c0a177a86dc64b0e06196a86cc09108b1435e1e98454860f0c1c1798e92897b0b8c25e84c70b4d435604980950051434e2f986cb0df61c32868c05306c60b82867c579219b0db404b50cb8b2a16841ec50c98c0e177a863c5bb0bb9431622083608b2f013418f806087bb1a0c3818698867701a41b1833a87af0f742cb83d6a18717d42fc8478a18316940fd50bf8be60974384870b0ce942f62248600a17710bc2f2832f0a72108485cc5f30d6a42de38a87068a5f179429c832f0a5d42d62d485cb093242ce37b86c98e161b22858c1b70be6195c375870ea15f110430050ad8bca10bc1978426a15718141158d01882e176a663ccc719b60f9c6804cc787d60fc466350a98b5216d42e648f1a15208f412288f0a15324241208b52a14f09141238a5e9183242412188c087270e441c98028a14b179c0f5824b047a08da851c42b0bca113c1c48420a14342841f583ed178142865de83f517e9427e84f8ae107ea2c4a84fc3eb07da2b922e4c5a90b91) (q (ReplayFast.packedGroup 6 0x61c6c6805a82b30564166820482b305640ea8667099a44e4199911d066113360ac810b059a0b142c9859b09ae07546d68d99096a07545d58d9e84170bdc30c415982b21a44085820b059b447414c420b83aa466c6d341598d22082c0ac4299828e04f46c2420ba23a0b142c9859d1b6e11746bd845882b31a4408581d51b52131408581d51b3e07546cc818704ea0b140ea86670b36164c2b1855f09a6143417b865b065e26f2085c1d50cce042c0ac8da322ca37ec032810f004a082c2948df506860d940a48df88417361c0acc10b0bf217dc1668159227213341998069067e0d0c8c7919e82b3056416684cd040b075468e8da682eb156450e415982160b340ea8db708ba0eec308832d00d20cfc1a18345004e00941378279222e36946d68d99224600c417882cf0d061a1434487030e0a1af433e86130c9a0a6414b81a703aa199c29b847d1ac217846ce8159229205d4004818b0306082c10283870d8d18461668db708ba0eec22c82c50216164c2ce8611223a35ee20183da8c2307546d68d991b5212d413a82cf1b2e1a240aa81830d7a19340b844cd8bf236ea199c1d523090b360ea82cd0432024c0ea8667234246741b283330a5237fa166c10b059a024c0878023034e44740ea86671b6e0d94198c1471b26363c2948d88859b07543338dad059a44e48ab836504310b360ea8dad05ee199c6cc84b5059a455c1b28db6859b07548ba8d971af6060c308410b83aa17e40858da300ca44ac0878017015636cc0ea91651b4636041b3836d06d637d46fc8df304ea36aa085c691066207546be82cd1b06157c0ea8051099a467c0ee8da703b6042a6bec5f90bee019403180691af60d746be8da89b6f075410c433183aa17e46db8da300ca44ac0878017015636cc0ea91651b463604333836706da0dac6fa8df9066237ca6ddc0652256043c00b80ab1b6736cc04b4db78d2207542fc8db71b0613346d380652256043c8cf80ab1b6536de34882cd83aa0b3410c4db3813604da198c3311b570bdc1e180591b1b0b246c5d12d0c49361e0ea8da31ba201948a24d8383aa1a446fe8d1da33a0862348c1d506da0862199c1d51b4e45146e94219828e052c6c8911d1b55084e8be8c088347061c0d141d5866607542fa85f7043215f43488df1042615a44f881871b0d084e109833304321a4489d8df11b8a04140a28d8b1a3a377a348cdb30d220ccc2fa85f7043215f410981d51b06050c0a08d8d1b9d36ce34883330bea17dc10c857d042607546c183691b9d360e6c18e028d230ccc0a18dd88433084c199821904b236cc26282110d2136ce199817306da0dac0a28e008433084c10c81430282373c6f98d8da282363210cc36d1b9d084e19981d50b36164c2fa85f7058a08642be8db3227637c426b8d83042636f26d9c3330bea17dc10c857d03aa050c6fd8d831bb1086610c82f7066607542fa85f70abe158c2c0850d18b9192e1dd845f1b6d086619981d50bea17dc3259139043244ec2be8db30286373c6fd8dd106ca15a46fa85291a4136ce6e68b9c9b0715a469242198c960db46e78219227d192e17b833303aa17d42fb864b0afa050c6fd8d250ad237646de8dbb1b0612d40c186188c970bdc199836d028a373c6e48ddf04aa09640c3825b0406068c3258dd48347024c0d381a302a606a48994d8384b2080c0498dbd1b76060c8a143338666050c6c142cd85ee117422c83bb08be0b326bec349100d1a461b58de886670ccc12a8263027236ca199c1431b86373c0ea8333233237ec6e3859b0b260b146be433383aa0da41b683651be637ec6fa84b504ea37bc19986850e0a1a426bfc069067d0ce60ed809686670ce41998dd1069245d46bf4dcf828605146fc4d7d89ae084e25a8d1e83ab050c6c18d7d0426075422c845d028617e42fa8ddd1bf6373c6f091971b8b17d42fb857d1b8a376c0c385691439378622c845d0bf2167c2c985f504aa096423c82630796087a6eec21303aa46646be8dcf02e717d42fb825504b2157c2b1825b040615942c084ad09b2130c6f08dc5030e05ca6e7cd7d0426050c6e3cdf31a3a05046c644c58bea17dc2624d7d9afa084c0ea845908be11741dd814305ee371c1668dfb2276376408491949b8f35f410981d508b2117c22e83bb028636dc6fd81090b260b142cd84d71b9d36de17b82cc9b07041409c8d831b6a086610c82589afb084c0ea8459234a35f409c8db6859b157c2b18565095a0b326d8c06906850b3616683dd06fd35f617b81d50426116422f845d077609d416486830e061a641bc832f1b6107560a182130bea17dc1b4836d1bf607546f98d7d1bb615f489d85691b8a061c50e4d7d8286084c1b481d523212eae0c38a1283ab050c109836d1bf60d942fa85f71afa2eac2be81d5227637d46ec85290ad2356a0eac21306da17d42fb8bab0afa050c6fd8d7d06ca0da4082859b0b26135c0ea85291b6304245d941d59bba371c89e818703a92eae0a1821306ca2eac6d88df5226e37aa6d8c1090286084c1b68dfb230235f25d5c143042635f41b28109175637d412a82631bd52eae109836d0b260da42cd84d7028637ec2948bab096a46326bec1431b62084c1b68d7d028637ec1b4859b0b26135c0848dcf975e12d48ca8dbc9afb050c6be91391b9e37426bec14304260db46fd836506d2) (ReplayFast.packedGroup 6 0x16a46f5d0a90486456a6f4c243039e42fa36fc6df0a59187e2b6861f0df91a7e1fb869f0c5d378602983d6834300ac1a48070800f14a41a480710c62193c33d8335066e001c08481a09bbf01648c1837a9bbb16b485f40b38166445a6edc4a90a9e154404540ad815a038a6ecc36905cd36ce1b18db29bab3b7c77083c91db9374e2248081026d374620b90dc9b9f10fc23c4dcd91ca09145a24dc98d62371e23d84989b8b0e0c1f183a29b8710fc3004d6f887e35ba6dec43f076136ee2df85111b73180c2ec40ab815604326dbc5930c0136d6124826a9b6709fc17142c38c06180215cc5490b01004e15c8013058536b6023835104f20aea6d5c5a3095136a635586829b4f16f48794da5885611aa6d1c6a50d92125c2c783a09b43144c2514d9f845a08026cec5c5043936661558d97871e0ed26cac2ab0771364e30484789b230e3c1d94d8f856212a26c6c6090c01362e31f86829b1312140144d878d4e0e8a360c6bf0d821a946c2c6f90746161c2e64d83890a120c0144d818d42199a6bec3f107420a1c1b04427885a109a6bdd15f04bd35e606b81fe9aef03d40984d75a2b6172236fc6f90dbd35ce37c85cc9ae311f42984d6f8c1a1802213c385084d0c3e13b830f05c135b602380849ad735b40a08d6a9adb35b478681491ee135b60a3814302963c426b5c14502863cd2182c03103260c1402d42f1888604da165c03105e20b2c6c580589ad300fc0424d67815a04326b2c55306bd11de20a847188ee17f42384d63816604322cbc09d0086165a371c27707a61b8a6b0c037069601ca0d1c1a302e1132626484cb0b4d347603181349757111c300428185060a042d3426584ca18024dec15500ae44a40b748c183de07ea38ac31105c51c4e015830106961c4602c916d00e11c3e317869106fd1c362bb86008e17440412e470983ce1c1e2a681c48e0b0fec1c786648e0711a41bc46fb84e20b22379c0a901c51bc613e82be8ddb0db42b046eb86d20f4c17346e386d20b82370c34b00e11b6e8a886668db3009c15e46d78a7a1b2a369d0d309391b3613b82be8d9717cc33c825e84fb09f413d85a68c73180c2ef44bd80a612f2051c0a30c711b1e26c90de860f0c2418345318bc614c2296c5e30a5914ae2f1852a884b179421244218bca108224dc5ab093512762d5849c874b16b41d243a98b5a0ea21d3c5ad074d0e8e2d683a28b9716a42e542378bce08da213c5e5084d108e2f284228477179c11d42398bce08e22e7c5a90b9d0e862d683a08d8b429c460449f8b56127a24bc5ab092d12662d584988cc71bec33146958df61b2a33ec70b0cf91a3e38586948cab1c2c32a463d8e1618f230ac6f30c2919ee381868e8cf319ec33c466f8cf619ba32cc67b0cb1190633d86408d871b1436146bb8d8a1aea355c6c50d551a5e36286968c7f1b1431f46bd8dd61b82359c6eb0dad1a36375868c8d631bac366461b8e2a186a350c7150db519c638a86d2871b19c41c6469f8ce21aca348c6710d3d1a2635e86d88d0b1b8c35846458dc6191233fc7050cfd192638286488be71c4c2f946838e2217ca33ec7090be5199e38385f28cb71c3c2f946578e1a17ca2c8c6f10b21186e3768590871b1a841c640098c36002230ac615001119362f291668c97180c876408b80c6022a043c063010d05e60288178867b01a419e434180d20d020bec05102f905ee028817a82ff01440bf41a580ce0692171c05305c5038e02780e2810b018c042408380c6020a044c063011101860268060821b019408642e580a60b92173c05305cd0b8602982e0834f019c0d3463b8b7643ba30cc27f21a1185e0858d788c27042c6bb4611821635d22f0c10b1add13360858d6c86cf042c6b54343821635a219fc10b1ac90cce0858d668663042c6b942e98a9e180205dc02d017636ba166c6eb0cad0a6630690ae84df154c0e042198b7a175a108c05305d10816102820b84b20562102c20b0b26167c102821f0b3e03940fe420b83ae08160ac826304a9068e00486170c9905660d1810502b20b340d141d7821635c20eac2d907b5068e0d18da3027a36520d1c143027236d20b9c36909ad054e20a8478821f08d43e4410b8216043c12c82111ac6042c10c810f82a601a40b9810f004a0d0c1b2826e82e7054c0348205021607546cc8d9f02e6367412a8259034e096c101802703460d0a0b9c20503aa367c6cc818702a643846d3832d021605cc6f89123041645220b9c10b06ce095412c855f04b6080c2b281d682a7054c032810f0046069c0a9911d021605cc14c8df085f31b8c31d429983aa199c8a98529229d05ce085820504de0db422c845d0c9605ca137d11d04de04ec0a48db884df361409f8d9082a7081408581d51b32367c0c3826f00ce44840d381a904aa09640a9913484df061c0ea8da902160ccc6ce825504b2096c10181d7223e1594326855f0ab61af41b584ad0d1237bc6d3421984b208440ea8da0840b042c0ea859f0b26095412c826322c6087a085c1d5021605668b2813b1b69042e08581d502b201a48708205066208641b2845d1b620cfc14c83bb04de09e41a2911d0796367c6d38dad05f20b2434187030d320bdc262c56906f50cc61b384c4840b0564870810b03aa08641b2845d1b620a641dd826f04f244741e58da51b3e369c6cc82f90062))) (q (q (ReplayFast.packedGroup 6 0x16a421b823f0bce093c2a286670d6a17cc33781eb0222117c407882510921cd4326823910720ff43eb83f50ff5209611f854503d6065c77386ba901f08fc2a28825032e1aec083881a849f16d421b845f047e16a42f38dff0cfa1bdc2e683f507d61fec0f58437049e19aa3fdc3e10222018c03290d110721fec1c787350cca203c7554dff80d2018c29985470a761ba44388825088a0ac41af4863886e1e3411f85a90bce08b41f88ef110c616d42e686f70cfa1514438486387e210dc2d4806300ca11cc3d0867d10c61bdc05b85cd0b9e37fc2d984f50f36101c3c94ef180ce0fc421b8111047e16a42f3806300ca3bc47798f4121521bdc33e853b0e6a3d740d98eaa9e83019c3d28197205213f427587a70f463c462a48f0d89021292779c7ad003e05e411f85a90bce019485486f70cfa14ec38c850510e61cd40b68f529de310dc1f8823f0b52179c778867d0dee42a43a24ef18a761d9a772c10704713a8e7788ee5022a3a8a776c54b1bf11b06360846a8f0b14e43c24eeb887a10c44034ee980c6019c771c5510389198e031806703b2198a75dc5ff03853ad603180651d63111c06b81349d5b17040ea4e01887e0fe46c8480f80da203a6b9cd730cad37e6034806306b9366e2d48d9a9b4f11f424c4d9ba2b6361627e85ca8e6b3aec39a4863886616a41f886830cae1aac6c246e98a76203a36dc32f084110961c283a281b7109436d80db1dfe1f2400e80e304a2218c37482310e7512ee25d85a690c7223c04984091dc2181430184590abe3bac034806700ca3d7c7b68f6f1ee23d147ba84630a522162374c0e71c011b6e3e48523084b036c00e80e30db61094204888e8db7181c4474425803a038c06d84248d77179c03380650476366c36d46638a9a070a292c6e90cb510966d3888e824b196c358849681b710943e48eff024a036c39f82490a4a198c773878d0d76065c44246bb80c6019c0328ea91e82047477145258f92148c06d442581b604943e484251bf2148e75687ac884b049403387c91dfe1cfc12084290b52179c049806900ca157c7798851110a3ac475a85231ec2149434186bb084a109c417843f08c2218a75ac0651d6a3bb40738f6a9d6b01940318ee91d693ac6120806300ca3ac47868f7d1d6a03a47768ee9823a3d32758c06900c601947bc8eb101d23ba408e8f489e1b16a4291c5e70a4614a42f9866f047607ac3d64ef38f923bfc775c73f1dcf041c4284ecf8386360604681e68a5b065c6c0852c81b73bfc06d873e9bf317fc031806703b2070a335c5e7047e37e206dc0db024a09643354ebb820e2122701c5a303fd1c6638c887f0a821e1238cc5350a761e22335ce010cc717f48ac466189ee13bc3b5461d8bce37e206dceff04a2036c38c806300ca38040738ecf1ec9036e09284290bfe16a477f87c90bce036c031806703d616d430e871f047a083c33086630cd219f433b90a504ba07240d781c30e2d187612887c90c3a19aa700c06300ca36d67018db48cd743b4335461d848216d40f580db0c39049677f873f0f92049407480ef1c022142092c12510a13a962da90f29c07380c77981191d7519ae3e48eff0e5609043ce85b503d6036c03182510fa6092c786820f1c0608e43348660824b007407181251b223bfc3e4866b04a21eb47528ead84961f9a752c0db1d4a041c03180651dce3ab408e8f0d0fcd3a962da81eb0b52179c392871f070a10b411e824b041e198433486ef0cfa429429387348cd719ac30684789b6b3a947a247d784923c42335c01d01c604946c88eff0f921f5c335873f020e43bc43147d78e32429c08387d68cd700740718d9101b608b433547d780c601943eb8eea8cd736d43354e01820e018c0328f431d560474772466b8b6a07ac700866b0e5d38060f58e010b6a1c941f890f3841e17347a5c6230e0138062da81eb0cd7090430ec1070472187433547d79e960474759412584b204923cfc6ab0dfe42a231fc1070db608e2239c53b0f4904963eb815901ce1804135853301a643b407380b70b523bfc3e485e71c021c643cb8791048210c408383850d0618fc35d81250846053c22684730f3d38062d485e701b607ac2da8e010e4a1c7c216823d0496187432b4e019c021f9a876c0e71dfe1e74879872a8faf1f5c87650f39c021f4a876c0e71dfe1eb439f8e010fce183443147d781ce3bfc3e4806501a61f5c38c87970f3a041c1f88f4b029e43bc3c847d790a2117c876873f020e43bc3eb8f10a1df024c034806700ca182c417855f07e23df47bc8f630a522212876ce010e4a0fc478850df8056437602c916d2315436e40d83f11085434641283f110b13c3611e8f0ca14f1e5c1f8879e8faf1f3c1f887d6a04f018c032844302653c4603380651ece409c11a90489e1b16d40f5824b22053bfe0318065019604ba770c5bd0bb53b7e04681e29b0f361c32b4da99b520e82769c6c90cfa162c24c4ea59dce04747564e03822604547524e0180c6380c7008ecf9d9e04547c84e0380ca3d94700c24b0f9137fe77f8f6702323b4a0adc15b02f537f60238086878b16142c783c49bf7037c1c783b107b20f6c1b487149bf314ec0cb866722a208da13dc27b071e0b0428482ba8e2b09dc38a4df5819e08026f9c36b05cd0f4685985ca85070e541e882830b4d37860278de09be3) (ReplayFast.packedGroup 6 0x79c0e88e6b05ee40d23f6c855057e0b1c84a8e788fd7014c027804d1c4a0bd470f477f80a6013471f82f51c6d1df63ab8e9f20c60254204845a8eaf200c20c9062878b08bc83184130c0e418c1e285d90b763f9474f87571ef201448348ffc8eaf10643fb43c5a0c6106440183c50a22141c86880b720c610243ab877d103a0ddc413477da0c60f8441d837721d11d5e18090a2878b418c20c88750036002c15f809500a6013420483c50a161ff441388690522115474482f721011d3e2a28862878b418c20490d1016e106443a87f107c20f143fa8865106a435441043c5a1a2418c20480b70c0e106443a87f109b20f841e287eb0ffa1fb43fb843310a60e0c1d1874f0ef21aa42a281651b910f168689063081202dc303841910ea1fc400d800b057e1364029804d078a208c40b8827058e214c3ab877d02ca3f641808e48878b181c83183e1107610cc14883a90d521a8c35886ad10a60f1423d84970a8a1dfc41bc38322190f1641b87830a8a0f12429c1d904d90f1683183e1052202540268497078a0bdc22a8e888fe3418c1f087f1103a214c42d84090522142c874c83110aa0e0c88690e9074921d600d800b20c6434420c82bf016e13641f0804d10ea1fc440e885308120a4429e883107060e9435486a30d621ab424b83c505ee39da43ac41906ee200a41dc85b10ea20ec86ac433070644348748dc4a1a3013402780f8a14f025422d50a380a601341768e789c1b014c70682f706023c0a706c053009a383c1768e0ca12b0bdc1809050a0d312cc83442298b7e08a43dd4e9f80a6013474f909506163a4274fc2f705ea3a7a847c5510c013a6e029804d1d360bdc847509d8a2a14443a783770ed1425e1c183a0a0c7013c02682310201414e2df82251ec5406e0e88260859709c416547d18fa2074441d501980a6014402682f306123962737c181030639ba7f2c0950b7a116a7e2c55f09a93e3604a84589efb3df480c900f095e406a7becf7d212a12c484b4f7d896612d484e4f7980a64172738c1811ce13dd6223844905753dc672381811cd53dbe0c381831f893db62a88f6b9b5607ea7b1c051009e07bc10f4f618902134a7afc053009a39e40c18fce9ebb014c0268e79030e40d20a1c1410286440a7acc27105de0b227a8c94907d6256a7a7c3791e9b462434e4f49a1aa0b8a7a2c0910ac53c8e13c833c8aff44540bc457b8af617ec2bf4f098132018235cc6bd0d713ace1c785c50b4d1e8e2a187a290e70e4415e4841852220e623e84968f63110c23a47a58446442a3d1c28f09ea125a3cbc2911b451e562408eb2818f07cc06381fe8f27156423f852a881f154c04081c284d30a7c1578028837315141218165039606e2045c047011508d63b9822d024e3bcc4398f230c0e08d43d187b10f4209a423d853d00c6019c24b81c50aa607ec3ca8599051e0a4c2ed8793081e1e5a134c1271de621cc79182350f621e8429e87a30f4a181c36486e7045a096413481c90ad91ec67748126846b21f40938ee902da08b409388731e8a049c33180930aba08b43d88ef310e63c8c00f817901b6008403385bd042209647a485d11072221411a85591fcd20e678e9009200640142ac83c1107108d603282351ff6210478483c11ead3d2603380651fca3d6411a90069e8b198c30387bb0bb6106428d4f238cc6222a439c1270cc621cc774851890e73bcc00f8179024e198c11688730f4e1dac791887690e73bcc0938663045a21cc3b280930ece15742ac906a90e73bcc0938663045a024c03480671e8a40a4831855d10e614a48354f459de6049c331822d0126157400f81791e4641ac3d2c5590f493c8e0b68ffe9e1721ec273876e9de73bcc26c81270cc608b4791876b10ee13ac27688871e161ffa791cef31e463d0627e84e30ec93c8e779877309b208b427f84e710f61fe4785c41921913bce09386631de616ec445888f09fa1dca779c4d9024e198c11687bb1de6221c3b584f71dd221aa779c1271de613bc27e8ee90ec13bce11684d90f76049c3b784f31dd221ba778c5bb0f77181c2ec47b1824e08b46cf80d31dd21eec3d9806900c600840068067038a154c3d882c10f7e1edc149832f20a53bb614383b49dcf3c8c7f482092065049e09387c89d6714242514127905e049c4474dff8f3612926b7c1b51d8d218e0b2849e90b31014770482f845a181c3fd48258b76176239fc01f02f11aee03480630a9e0d72105c4011dc1049e09387ac83671104776412781b6082c116878d024e3bfc412873f0d7606cc6b78842836716a40318067003e0194218810703d608fc2f38f5d1d563c2c0d985f30cde08e410481791ea51aee3c6822d1dfe1cfc0f5823f00c60194299882f0862041c35d8eab03623d3a417c127104a210c2ff85fb081a11e2412c78d045a3bfc39f8825105e065c29d81eb047e018c033843b0d763b1c08a8f8c904b049c42c860d101f08b43fdc25904d51f5e2c78201016e0e9a3cdc5a303f516462c887358d560e82374c4391ae511ce2a48600824f049c2394665865e428a239ceff0e7d093e2a386e8824f1e3411f85a90bce08b406d843710c6093c23987970be6199c32086b50f3a041c326879b071e049c031806700ca0ff47598f6303623d42093c43707c20fd43c986650f2a01b409380b701f9093e116878d10c6)) (q (ReplayFast.packedGroup 6 0x38e43bf82cf04ea09941638e2b1c5e00e40aa818103450b3e0508095009a38e413a8e2b00720554004868b228e0b3c8bc8e4085f3052417c41d39c1221820dec01b012a36c20b7d14d02b1051e05d813b0e1903fe175846e817b042c05b87f081770bdc00240a5809e03fa037c1b500dd015e0e7824304c100b6180830b210500166fd810b00a601440028f931f1202947c7802d00ae06f405d830b1f4e3e0c0c1808f00160214029804d0c2209943a9844306e21d7205dc057037a014c026861106163e9c13283530179015e029804d0c22023c0058083010e11241858fa704ca15d40f1402d80a600b475e80bb00ae18d403781a9011e383a02bc05300a2015c7c440bd86023e8205dc0530222208c00b810c80af18a402b8f82814b042c02980051bf6005c05281110176043441140bb821637ec0028053014a04440278f1700a23e246d781471f3218b432e8187011e002c04181a903a6096c02880531f1226f47c140a580a6013c78b80a100a202ec7c44005821637ec01682eb00a601440278e0d0e5204ec09e8f2b1e3e3c941808309061638246d781871e723cec79f86250c4e18ac31785d52262449432486450d22054470c8399017a0014052816f1d4a103442e4e19809e014c0288f1f0036002c15d82bf1e320d14245815506fa073c0b447299c1637ec185830906021ca4175813b1c31382622f8e089c33014c0268611009e006c0058f391e763cfc2ea8f7508dd1cb622382ba8e53383408580b7009e013407d83e11bf60c04185872d081a100c20b87230e4e1ce41c185b30b921bdc35283a1085a1ca2707c22d03bd383600b8111021604340898053009e04ec787472d9c121cb2705c3c50215382623282f89c0f047403848558036002c21f88549bf701340298e37009a014c027813b1c3d37862d083b69bab14ec6b9470d80a6013471a82ed1c6d05ae1768e8a821705ac0858053009a1c3473c82ed1ced1d5e027804d05da3872386c10b0eae03d4706416b860205aa26ac1b500e505ae17b810b0eae014c82880f51e05042e0b5875701ea042a237c4d504cb0994386846e8217042c6ea82f7009a013c0a48e069bab3754029804f1dba04ec77a4dd582d603d43ab4863832e429242dc6210b9d20fe227883e82d71d5c029804d02d60eb470582f71df905ae085816b009a1d5c02782f71c320f0c718846510c2100c41f416b809a014c0b58e78907716cc2e6475782161134029847110c61d5c42d83091f46119441d4863889a11c44314dc98786061c3ac47d18fa21d62431c2f705e611346f0804f009a38ec7108465078620c23abc44d1bc2014c027804d1c6e3a3c2348e1f077e20c2085cdc905ee1d5c17c810b1b923754184805305d60c04431907e8ed317146fd474b8ed2073c3a54dd58c1a18246ea82f700a611bc184903c9bab0bdc42d81870ee126f612b82031379372608582f90eae0bac029804d1baa3a3c42d82fd1d0e3924431860d0c1211bc6e48e6c9bab0bcc026804f1c4204ec71d4dc983021dc2431c4790036002c1d7885588820aea174c54d0c01042e0858757009a0ba407a8e7c88df023c0f342e98eae0be4085885505d60134236846f05da03d420681d705d239da42ac10b10aa1d5a212c42d0849042e08582f90eae0bac029886308da11bc07a840d05d242520b5c01b00160bac15f848b00a6014417b816b1fed21d600d800b057e153c15d486380a60bdc07a905c85d3006c00582bf05d20aea42ac053009a03d473c483b90aa20ea42dc05300a24064806483b86123f6a413c309061642423abc82710761d5c029804d1c1e014477d88551ded1d5e41d8053009a383c1848f051c1a014477d82eb0036002c20682bf0eae3bda42ac1830eb920ee17b883a8eaf122c3ab483b809a013c703813b1c1120d631085c8904f117c17c482188fa14dc24c47f78b4216541ed47f59ce239723f0c739029e1f823f6c5210a3e120425444d5811e15d4290855103c5134626a859509a11f562228d908eaf00bc3fb42f985d6014c028804d0036002c3ab82f91cf23fdc184909520b61f5477e83ad057e122c0b5cf5f1f9e00bc02b815502d51f5617c83c5809e013405b80f885f31d5c029804f05f2209c79e42f98fea1d5c3f6809500a60be422d8f0685f31fd417583c50eae1f54410841b0732014c00b80a1104e3e9417c8111022604347bb42f980a2014c807802d017a0be431580571fb9209e3fa90a69047208c7a381191d79208e08e81131d5d2086184809508b63a6a3fac7d506021d5c1758053009e006c00587ed10461fd415f88209047013c02683fd01f5208679c813b1f411fd6184805300a2013c3fa8f1f02763e223fec3530c011fd62458053009e1fd46ea8f19005a1fde0aa818300ae05ae313864902d51fd6029814702763e647c18183137a080c89347f1809e013407d47ed8faa0c243ab805301ea3e8c027805302763cea3eac757009a014c7c68e908efb154c04083608eaf0bdc027804d1f1a388c09d8e3c878b418c1e2877d0baa1d5c3ea841305d6023c0298051009a006c00587ed1cf23fdc84a82bf0a2242740f38f5c8fdb0bac0478051009a006c00582f705da395473b82bf0a2242740f38f708fab0bac2ea8053009a006c0058413081220c43ea850b0a221fb23eac75d0faa023c029804d10b6) (ReplayFast.packedGroup 6 0x151c29c8a84a20331fc29d8a6ca1e70e1485650ef8022009c15d4ccd999a31de21a842b18ed333663c842f199943b66168435188540362f1900c9b8b371429c853b14e13716650854715351b7e36f85ca924b16d42d88b0880fb11242a7807d1249340e66f83f51895337659583ef15d9216e42d83a4989b31345f24cbf83960972626c3f5177530fe58283f315c921566268855187e43b262fc4331b89313665f8c4d18bd32fe65f8cdd07da310a626c3e707e6313262fcc5f07ca340a876ccc907d23122874c5b50b622cda873c5a91ae5434606b90d0a1ab026c0f150d1888e42e61db90b78b4a07fa853c5a10951428e04884549f3b11842348f9ca13b3e6c23290769a3b019468e5095826e026407d50918b6a16cc56950838122078a83fc5e50bc63012834c43508562bd2831c2b11e452ade55b8539196b14ec53e4ab79566151c65b4ab1996a14ec29a8ab694f32ac429c853b0a6a29e282ec53b0a6a28ca828c447019a10441dc503d8a920b0a81ac36b05c138262a78e08a0332c742178af6a01b17946914fe58832431a7d3c67d0cea098265acd5b0a822aca558cfa7196a151c5584fdb886e10d44954fd984f20d027d3c53f0a8229da7d2cfa50a8214f45514fa59a8e15145584fa3886a10ac64a4fa1886e10ac4aa4f8f92ca151445f44898b8612242d34f83808a3de604d80829eef23fc21589009aeb16a46ba4f75a1ce17327b8c28707a13d7e27b88a89ebb42cc2e44f3f8a92120428284a29e7b14dc29d88ba9d3f14dc74f4f2b9e5610d421b89289e773cec5e9843d12013cee21a843711f13ce621e889e9e57327421e895a9e4b3c94653843d12c53c9621a843712613c7e0e590be9d1315247444f1999a610bc6424f0f8a7214dc63d41718a9a05c2784cf09085610c449b4f09999a10dc49a43d18a6e0f4441c4f078a8a19f239ac8390d9f1cd43674cf7870633da781c43b1e053c1624284a8891f123c85b4f03885a10cc4a84efd885a10e464d4efb8d2a19da77bc2931b453bd60b290b4992310b421c843319213b7621684331a2d3af630185170bbd3abe1f88b229d3f14ec52c4e9d8a2e10642ef4e9b83be15ea747c43311a9362625584a5056a362210cc409043136a62d68da89d17171406f83d8825301ac094483189ea20c2744c6030a2215e273bc3e707e233ea738c5371ce132a665485450a8629da654caa30a8e32a2738c53b0a7229ca736c381074d1a5e03686830d2e0d3a72ec4a9094a144c15d4c83990639744908435126d397621b843d18f1320e21c84330876249a4a0c941087a320a724cbcd087a23ea720c14f0d9538fe0e481c09c7b14e471dc53717a938e60c0825c9c6f14e429b8c9c9c6b14e429b89289c4b120428284a49c4717042674e218642010c194494787ce251a24cd0d30931387608389189c33092c6b44803800a200a3b4c5b30ed135f61f88d7d0b9d04ce08281328efb0aa43be4e17a2e617326b8c5371ae1385627b8a189c270a1c3be4e118b6a172a6bec4490dee1a946be4e0f8b820f52702c5e308fe16c43778e049c1b1aac3674427a172109a0b1c1630949382e2d0859507a9382615487949c0f0f9c6b94e058dee172a6fdc67d0dee173a6e6c5bb099d30fe1f583f5187d15d61cb85a6860f15d41834dc78c1211d26e2c3f107511b1e3638100803300640d34daf852243926b4cd7b2151314e15a84a8937b144c154832482e307640b84925856a0d8243ac53d0be5217637b85c890ab0fbc1f883e318a5214e29a853712cd210629a853719c51da61f58d7284cb005c13244d587fa1da21e3c5b3078d074e12081d2806b00d426a48318a6e2102413c6090b01208e015916e903b00cc703477d88921df23f8c60b10a51e4e29a8792897f10cc6e24017802e445c027804d067e05041994151897e0542105c60504151e162a387848fd7032c3d2477f8bce1f223aec03f1e111d661b483c9061d0f5e20383d68eaf13840b285451b8d1ca629e84968e1b168c26946c78de6040a34cc36d08b11a2e6e6823d048223ea32ec23d048223f2323c42d0c8d1926324865d0a7e14f4654465d8c92351c2a18cb48c9314d429c853719550f1e1f38383078d191e21d84391249191621f83b285f313c417c464385ee00b2308c5c30902133a2bac5750d8d175604e81e6860f15d41838e9c8aeb0bdc413446f85f2319427e89c085f313fc27d8a08859f02646b4427d916622ec14988b483a710c488741bd8b4e09f40d1c489005105c6305857c816b02d488b416f8c0605a611885d882ab110c30482e882a316542cd85a1021744540bd40ff808e020a050c543092d00e601c881d07d6205a01cc3f107ce20c2002c005014200e417b804f009a0bcc7104039809e0134050800500720bdc70840bb889204da01cc03903a501be08e806e8073042c0028e0b014205bc05d87eb0baa0bac42a845f009e013419f801b001610342018e11057e0aec24583451c2600e407f8e168073013402780511c2a05540c08171009a013c0288e150302055401c808f001618c432186470d32381c0b4837d1c0a06a40e78083022205420b8d13102e20b1c3ac416f85ee1d5a0a3c445076d02f621683850741028605d80a1009a014409d8e2c8143042c0028e0b017a02ec0a381bd02de0bac050804d05f2103442a88750276)))) (q (q (q (ReplayFast.packedGroup 6 0x120c15284a2a38f10b421c8806a38b12ac2528483057543b61c283a6961b43b4219843918652b965728b0ca38714e48e0c4350ed146fe24284a4a28f451c61551bd9fe6060c73a51bb890a098a1cac5c5072946e67a2857ca33b069c0e241b7832e06da814d19d07ce0fcc5de4ed59fa63b540d89028a36f018407d51b5858e344a8d9c1ab04b946b615b91b6a33f0a941c883b6a313151c29d8b76a2e3151c29d8bd884c715241314d6fa03e35bc7df5137811a077a274c50109d2284a059c5050b01006600c80cb016504be121823d149502ce09780b303fd44667a281dea07702440ef46e1806e1b8261fc22d17912d7e61f8b5f07e62e0261fc3f120750d061a08483233d098e00880271cb904b62cf913680330064131812d1b3d098e2a4860b0eba18040eb815904c6178488c815895cb30fc1fa8ae4997f090c65f42e386d20b8a3bcc7791571451e5db824b167d33de2d48dfa803300642d1913a8033152400c84a89993332467b8cd095cb2b7c57283f115d938964e389ff06e2274a00cc5491c4a006274dc23f04862d5a2b7c5c320c6169a00cc0190352018c023856f1d3540ae1258bb29d371524871808f012a158c74d4c7798d213ac4e4456f803206a48b8854918ee110c304856f0af9375613b911098ef018c0238803236e337400c8c7717e230ac60f8b57182630942d684330b62179c11f8dd498ef018c0238803236e00648a391b509b215248c48cdd035237f412a8f45205615f42fe91ad19ba173c37b86690486032c3f581ff026231dc0f48105236608ea8dac063008e46dc0d4841b01962f240ff80ef0b4a1664888827705460f7c86c8dfc98ef16a40d48ab717662b2c5d285e318ee37aa8d9c24b032e2cea8a3c019035206940f8913a9edf26644d2824b136d2eae5d58e471ede3eba81dc3f516b540ae81d8fd7035640aa76ed1471db91de66ae8197176d006600c91710ef139e617a830b1cf115d62e28574a1c712942d18483090a07fc06180288ef3006402380630a921de48db90e323130a8c89d911183e207cc01450e39bfa3d142be85fd21c6445c8c44d738b5243a46b9506383ea418a2b7c56f17de1802702c5a91c092eae5d591b2a0c707dc0144019808e018c00c8dad04f2418c04a91b49f2313ac50c416388d23e4200cc0470102058c03b80630a92006415290f917de340c172880308ae0dbc04b4bef84aa056200cc5490032070402380810576009c241817b094a13641028d0301020a1c66e8bee803300640238063222246de15291b5819a45128d8c53917a5451606381ff03e200a2888c04701020aec01381a698ef10cc63b4bab831a060472a472d849608f46b4457381ae08020b1c54902c607042b88573094a166c241872d0c01058e2a481a7004e058c12a8159057615bc5d5484f8a26129241fc861107e213a81cce7f1b1b40e40c38ffe9a07110c6c64cdda36e46d46814c4d8b8a44425f7d1b10dee1a945f780bd189632141b88cde97df345c8a28c9a9793032c1004b0d99ba2c325e0cbc117922fbc1f78c10978331341f983f1178146de6398cf507de34fa8dac3f307e231828d9cfe91ede39aa8d8c5cf235b46b469f51af888e04da8d2d1a51fd2062c7354d65889235928d6ccbd06e231ca8d5c0af07b534d64ff816d1a6946a629f8d74a34b06240c98e548dd316a41f386e89b3714fc6cd51a1810207128cfc27909513c6677e8f18998b1824628c44308f1006e005801b009a014c1608322864f002c00d804d00a60b041934c47988e0fcc1f38c50988f311c1f68cc4a33b2eec1f68be0a3370a448a05133870a10b48995199815a03ea3d1c47d0f45465e2da8b3c8ef300143bc4531832a0cb4298519584ee0b928c8c4f509ee13bc4e24bf3870a0e0c5f9518f882a364a8b5c3ff1b250df68b5837ca31b0e1421681052317108c2268470a313032c0985133a266199a1d2c0b70749461614884f10e694606048845c99930e141c48cc8a2fb111c1d95179850e0c9a8bacc1904862aa28b9c53b155133061f58cc08ed316a43b4516f8c160774136516d885e3282243c5c10b4e068e24381a2a2cf152c15383569deb16d477a516589ee28028b1c2a1076d3bd623e85371de9457e1f583f114fd456614383b8a16714dc85949ef89ee27ba8abc3fb1b213bd627b8ef4a2a713dc4c2514f85b20c826d3c1651b4e173a8a6c5450a6e2a12859c5c91b4f42cc6d3514980d606e276ecedd19bd44868908d3ca28f10cc2158cd2a28b0dc462e464b8b7a10143254fa583a23e928a1c4050bb93e96279856c954b3e9429a853b0a6e2a928a0c5e321a620e2690c5e50bc63482738c47f0b72156425bc16d096d32a615390508d730d9422a452b8d7214aa52ace71195126b652a8165135944fe1408210a27b0744526513b819607fa89bc22d22c135fe1b28d7e872b0e542d351358d4a0e8c05b81fe8a4b073c29251338d6a108a898cbcb048629aa894c0d503fd08ce20c823321912f1e1ba8371178d449e13484a2a24b08ac2ee50f3a1e63022372c2af094d19c633886e4a24710e465151218ab234da872c5e31ab9388e14690e49b4312047114651820a04c230ac5491b41066e16c832882af055c30a86510335447e24084a69c470b64711510f8b66381a666c549095532466488ccca20715247125101a202) (ReplayFast.packedGroup 6 0x8ca000c21d0442070c08784d90e8a16fc00086052235000626c87650b7e024c2ae80010d7617f488d4001803e05ec000887710ae0dd440640018002089c72f42b98f6e065c424400180ce08cc0348a1100c6019425884af00023d5a119c233096212bc7f14233a06212cc7f3422789663a52110c21d03861364110888f0b7e19b2110c08d09b2079c1148744843b070c087808d09b2184410e82272206043a10ec21d04663ba40338dbb11021dbc3e2878b032e39840e587e30442398a119c0930abd087604984d909a2157c3b285c30572182c3f1823304391346881808d044f3ba40f141c3821e13640e18227012600540468751024e198c39f855f09a11d467749136844f070c1138ee9021d1d167858886844f023411a81de8387096408781c30f921eb411385df9dd21e32113c24b110a019c0cb902103961dca0e1c7e700c6019c09385510385043e08782270bbe223a386c5990e19177e046800d09b21d143018061083208c42ef474581260054046873f10ce13643a8874490cf16ec3a24227821e136411387658b7e02340068061083244923a2d20d10f9089e087886f00ce1dbc27084f310f6221c2e18881043a08cc3f18663044e1f143c58165032e3efa119c25b04a908763d2822303de039410e410f821e1d14119886710f61e8443b84f30ec91e862df84d90cd908ce08784d910e2138426d876f0b7e19b4445410f8e8a08cc3d0801f02fa019c0328e511c4e09640878e568f4312cc43e475181263f123a2c74504b2108c12a474580ca223c3a280db1ad613640498459080211723a2c5bb0126136411285d90c06157c3cd8dcc89bf1e2443f81970f8508ce119888f00ca38a40338e6500d23a3404984d90b7608c48f5423389b221f49059209241a1e8427084df003a007c0bd87511cb2192c11580e30e8a387c1048e810466095a3d0d209003e1d840bd8e5902da08943d0520da41a138426d876aa41b21ac2738760a41721bc270876ea11b008400681b306524234192520980ca38a40338e6500d23a3404984d9241247ae2ec86050c06157c22c8e9523d614a442452098126007c2df856302fa3a542588e589b13153c6c452078b3207ea902c54f09450b0e2a682c29bc311141588de11b1d480e2f18539087a19f2900c4f50b6647f2472d20111d610cc4725201886e10ec5c051ff97ca10dc47d51fd9eba20e27a1c4f51e8547ee21b843312712dfe5bf8431085a23925bfc8e908762dfa7bbcf77086e10c45ff516d9f4645b468a51f9813602127d0cfa112be10c468a51f78bc614d487351f5848e10dc33e51f3852620e21c6c663024d00261c68008a3e311ec09251418a6e45026bdc5b51af50e7e3ae80fa807700ec1cf44b78b7212da6ddc2251b751b7e23f855909c61b7a8e5c23d0496429412e8e3f832a38fa883c24b217f179c11e90bea1d705e4809c15d03f506de11f81b69b47368c42e42158b4e135c88a82148db3004436c4215842a05e27f8c5e71ae93fb60f881fa9f7315447864ec38aa21292726c44505620ec22bac575005108360b6820c8feb3b0c3fa8e4c9d873b0c0c381831f913b0e7dc818d1fe100068098fed00023b0a846c2c108160af280ac38f0b8a441a805c40d077100fe01f91ca9e8720c41f98f5c9b0b425c1c190ea8db70e2436d4d558b6a3612507c36d0abd04666aa8119141d3ae62a784aa9d57111c1db4d55823a283a6a5c5b902da1e526a1c445077135062d6843b0cf92846508900b095e4052508c4b309624232507ceb902263aaa08cc1191e8528265078d431412286c26d8a10941f35045078a0709c6280a507c4dd09de283a6a0c4eb09ee13f46a04d439aaa352c2738d429aab13842798d54a3df13e46a5473f8e7e025a8f6c4f7114947ae748841f1d1947a61b28f22a25744ac19951e7805601628f2c5b50b662b82058c0b101c5478600791e0a3c707ac11c51e1804a0af284ec60508f13e767ce909ca287235444f816d12b90d8e2408507094909fe1b1827f042137ee8c9856082a30544254470385e61c0a6dcc5fb0381369606982009b1b113c6d249cf8c4220ea200c60508011a4e2de91428cf7444401480bf03f919b61128db88ca7034c20883b4867b0d9419e43d98b4a16641ec464f81964252318c2410cf9108e11088c0866f16a421e82451bf50cd63368422833f01548d28d8c833b12d4258905e80e714fc4e740078a6a14e44e840018a520d2400381ad0006000419a819d0ca61a4a003c349035a14a400380730c62193c33d819f020e0cda8efd11502f93d661e08f5884eb09d4164439f84e20bbc1cf8296a3bb413c25a9044a3b7041c326420d83d608328ecc2ab0c29434e86980a09eeb10cc1f88f74a3af07a430d479583d6092c106406f8a920aac3ca4033806601ba200c5bd080135960408d64a2cf11148b347b18c1a1ec2784cf031e11314e2a98c52907314dc41c4d8f8a9e363a855c551237d0d6e2df90aa828704e40a1435986b617fc1ac5177860245da783c5ab1e0d475616c840706513b4e2d58ed2a1f7041487d51d3885e195a200c4010bad47460e890be9c4710e471151cf80920aea8e6c40d0c8935ee6bd85caa353138c8d4446b829e10dc2354e8b8ac615e21afc06300d20d7a6cec0e1043d15d6831857481bf037c74585a51b39472e04c8086a393)) (q (ReplayFast.packedGroup 6 0x3f7c0c18ea0846708cc72f81911f751e06305854d03b216023bfc515240e17723bbd11103fd1dd670184a68ee70a4c05041478566051a3b7c58b21691b9624085090dc91dae2da8b210ecf088c460476583de088c626476185b23d823adc2791b611d56122823d11d106b621d8914835706b47668ebf03563b2a3a6c38f1c991d261fe8d90854b0a9415b83af2289030e0f980c303fd1a5e12385470d2d1d161538d428e870aac1da85a10c291cee2a884a88e6f0f9c1c1829308720e82395c2431e0d1c968b28d2e8e3f03640ff41b58bf60d5a0d8c5e50b5a44ca0d6c1ad204a06c47e441ad836a06b47e0471d87d60fc45f0471984ee0b820afc0310602057a02dc2f700b505d60ba8a188e2f108c0bf46fb8d220de2176c2ed0df51c1e026809d012d1aee0488560898315ac1bf44bb898212ea03bc077026d1a860898f668cdb302c1f88be68cc70fc454c466187e228a208cc1191d45187660f8baf04962cda2efcb331832092c5d445c394c6159e51a824b149514be5f88c1307e230aa291cab915420fc454442c1930a13ac557426388920d5a0afcf4d068d009e013815f04c60b021a3c34706f5062e184837f230601620adc15b038906160c28fd31ffe060c73f41858a46062c0c28e468a473ebc0c88e5485f7469481c4233830a062c727421d8fea0bec10e82330fea0bec10e8e4489bf2c3c5c5824b17e113465ca8b1b04962ff217dc7f5031e06440c28e528467062472141e59796091411e88e08367179c5b4419f8b7e446a0b5c243048a22c206fc2f505ee05aa036c04300c100063e4808d0e2e148c0d481df09b2000411981e509a2152403685e5047e067c3ee87db0e9a14ec79f8501050e09540d987cb09be0bec41382ab070a36a411180de833f023438b85230352077c000823303ca134403687730a02072c442806900ce065c811832f22061fe40cf880c8a47177c0f244df8fb61f2c03787ce89a3000427587728843053c0e940df87c2024c22c80df0ea90bee3d785a90f2207ac291866a849f110c8c741b380c60194216842b0e0e1aec75881b309a108ce000823300da3ba42108345049e1cac77f8736849f01b42f280011dd21c64210842f0b520bec33386a1049e13f4046874903c6000427e84df032e1d0a26fc06d065e01a4033852f0ace408a17dcee91dfe0bea210c4df1026170c70484208b8719b400044df89be136400084fb09c6153c75c8f0d05521fe226fc661000110860008f410ed613ac43b42b98e3e1dda127c00110fe13f43b3406d8cc61d6c036800109ee140427588450fde01bc423406d80da3ba40f2c0010ee613dc438406d811a1c5c00087450efe093c0f282fb03be01b20f2c5a90fd6409c3ce85c30f02436c6f587d280db1c5c3f3878d0e8a093c3db806d0efe1c9400085a90cce45440318067057242943ce82231add01b63a280010b5202342108ee90e2e079403680db09be13f43b387490e9a1d0c0338065039e065c7ad81411e41137e41488130fbe1f0c3d3887f0f1210e411e81eb04961872036c08d1dd20794031806704461fac38e88130e6e137c3c4806d1d8d1c76111800100ce13f43a687670e76073c3a48197203d1c5e2118ef285f70bec38e823f0e2d1d163a280008dd316cc37447558eaa0f9c1f888328eab20641f5881e8e8b1d14422819f0fde14043ad4745800213dc3ad473f87060f9c1d1473b9dd21d0a395c78909be1cac409435f8a9e0d7a397d0a921e2429238fc71f0fba1f4c3e687af032e1cae034806300ce01940368ec91d520cbc08387be8e4318246e142fb848a091c12087af05f61dd235dc6bb00d21cac392842f22ce1c82392c725087610f421b8805036706cc40f47258e4a10e4219872103661cba383c42f08561fa40d987f28d7710dc2188eeb0366210a205c40b1b250d7e22282b106bd19b63ff85010ed5198e000884b09fa1d6a330c81309fa1d52308c43f081636522e1c5c3101210ac40345c3885e10d4421452b80c6019c383424f849e1e1453e44d1a38e206c2178804884308cc00042fb8002198c774823384661d8427e886a84671984000422787fa034c3ea4211865e14e42958420833f01a403182a906b1000644780010126008400e800d003e13640cf8f49042208861188692833f0004049802109b216ec11082e10812067a110c41904410896291878e844316ec26c819f8462177202ac553217900b62a08de8802b136417d802c8003000402a8015021f07bc11281fa802b08c400a8093011a1cfc110801d00ca13640cf85d90b7a038c3b9818b021d067e26c808d0c06079c0cf877284431364114822d1de208d210ec18b032606447d6405580021dbc0c580550846024c00a808d00ca1cfc06d822d021f3d4c0a08f1a80ab1dbc000818b0126005404680650fc6015439f87a90f8a036c128824b1eaa050478e40558fd61f1439d876f110200040c881930316007c087817900aa108c774808d00ce077c3c581971f79015600f81790ede2204000819300aa136443785ab09f213cc29b8801110e423442f81c308461f8a0e1c4370482179c0a78fa6821f1cec7d981c3021e019c7d541c380d23ed2087c00100c6019417d810f1d4e041c426410f832e00ac1a490dc8003024c033801f021e070c10e817b00021e84440887b0f8a3ba43c581970ac6) (ReplayFast.packedGroup 6 0x372c762834d0ed11f863f2824d1af50f0e430809500a60144027883d0fc21db40b68f131f120f0c22a8f8a902f0d141cc801a8f3f0fc43cf8c5e8e631f940a787e10e621f762a1886e8037014c02683290a26006a3dac3e7139e1e6621d8ecc8e4708c401c464381a603ea247c48f1b5103e62a1847b21a5029611e8da2807303e43f287b5014a21843cc882b102e00e42d987dd0dfe1b0c6e48723029e190c2354dc9809e013477b482b9dfe200a3ccc7991005029607c882d1006105405247b581f2200c773882b0f331044052c0d3014903e6773888d01f22184401871b809e013420a81008d831f942d7c245047a1c6a1e2c4d9065103e63f28803009e013421983f1078a053c77f80f91df602dc77943c5878a0fc440186c10fd63d8c2d78f750c87014c7c9804f1e2a0f0c6e443c587e21f9440183c51e161b0432187990b9a1c0433c87b5047a3c76125825e9b931f940298051009e01343938f151f263e1c71882451b92385a360c3f10866014c027840707ae029422680b70d813c2e1e287e51006053c77d8eff809e013420381009df7013c02687271def032c07c43c5870610cc1f8883b0dee1a941e283a29de720ec310873e9dcf414c7734eeb9dd63f3a773c8031de6145c04781e70fca0144027825711121eac3b881d11dcd3bce4018693009a10643634eeb896a3f52770c6090af93b361f390969cb7063472d4e939d4e3cca205c43f0815190e2d985b50f31134e2d185990b3e16942bf84d2814b013405240df8c86037c7494ecb9d962d641ba8b649d970dc41bb8b789d93034c6cf4e5d9442091c463485f88f613e472e46718b7e217a2b6c21f0ce215b2763c44707713afe8df817c841b092c1068f4b1c51286e8af8a8b07ce2a02503cf9702763cba32cc04100c111be2018470836f19640db42f985f246442378c630a02281a17cc2f918de47bc50d42f985f211bc27989c69d63072c6144ea987ce342a1cac5c507b61fdc2ce85a5072933960e581d1156915d62d585ad19c903462d980d0876f0e4c1db4395872a15d2753cea707860efc8364ea7a0de0f0483b4be387122f8a0e9c24103a53a8e22181309ce30fc44f04e65924224bc4918647110d279e1f383f113cd398e11682669307286c4c181cf136939861b6845c9cbf15a41bf4e5d8d621a34359849b061a060c25c435386a635b236fc5b10dbd396621a8f389ca714543494e518b5245726cccd9911e939362278c549c8f42248178529210d370e6e190ca94ff0fb41f98a7e9283250421d8439125d265e4c6899707e22622722c5510a2612ac8558268995b0ef41df8f3081ff0d7407f8356954f39146568547154d39162a2854314f5390e72685a11b1d390620887449c5f118485d4d4b8b5614f4318470b84961c2c6a54d878b5645020e9c385020e179c0d88d8708c6074a470c24b2226368a3a4c38f0e920ff447080c104ee0ec2715c3f1084938a62d884eb0b95389e2848f0c9c3f33b429c8c809bd73d7c4b44de9849635ea6eac53f0a7a32ba6e6c53916f1370e17187f69b7b42ac89343358876041c1c2833523c536666cc890c9b770e3c6de4db1886e39026d5cd5f143e0744615423b8cd208ea6d1c24b23c5366612588dc9b2b40cc2b4904e9b1747fc21d8433120135be5b583f116e1313663f85351901307e66a853719b1305e6ad85371a992cde29e85351a912c6e60b8537184129f60a091e2815f02bc07140d18b6a2c6a060c0c101a200a240fc543103d07562e081d4836f14ec0db46db885e1b6a424c4111091284606c90b6909f152442749c183764352474c44522c523861fe901491630fec6cc487d8a9621f2445c5b12351221e2d6910e8b2316b42c848858a9a467243fc53723091cd62a48e5c891314dc39a41538882054a0fac1f5091121f630190fc90f718641ae41b5888206d423c42e58b2a168c2cd82e490ef11042a7887185520d5a117c607045d21be21a829307e2368a435c0d30e91219e2088d9490bf104c88448578cce45448f1484da37e05ea425c4dd0a8a35d2424c0d1055a0ed2423c7571df64552267c481141e133a422c1e90ddd1bce2d68d86816302c437983b2908718346284833853a0ec2414c40d21ed187e30f85ca903f10e477b463f83d618fa40dc24523a12066122865690271824220847489db13b40b69010901b0db474548098a1e3f92403cd591abe15646ae48058b820f6a400c5370a8a29723ffc5ab0b5a31123fcc2a90c29058e0b19048843f139c738410b8216087a3fac6030fbd08be11787f383f616642ed47ef820e478a3f4c24923c51f9e2f381eb0ddd1f8e11587df88123b823eec3eb10751f6e6398c6107d631523e9c53723351f361548eb88f971f2c457823d11591f2e121823f11bd1f26123824514ad1d6e123824114910d961b2875a8f87014c6ea47bf85020b82318c5e70c611ede6d883588f5f092c5e547ad8cae162c24b47a988a611c23d3c5430a7235223d0cd830e75074e1208d8b03a50116022808485cb0a04172479d83d207fa3c8c9c909ee319a152c5ff054a13c66d581fe89cb44440ac85a683ab101c0ea44db89e2136c27289c089e3270c2788a028f1f0fc46ba478d8f1a1e3c71781831f091e3e0c681811c591e367c08e2b030e3dfa3c4c5e70482439a3c2c54b0c1242ba119c233203a))) (q (q (ReplayFast.packedGroup 6 0xb45b4823d1d922f2a31fc60d04d90a661f08842805b31cc17c87690c7e00b414c8b69035a1ffc0d98c6715de31c462e8cdd123e14f4083866722a21fa4126429995de16d43ff829918cd1da631f876396d2090448f463f987e00b214cc1b318e2312c62e85c90a7a10b48ad402d85f200b20cace1d18ad00b63b4875f03ca18fc0d681e50ebe1ffc0d984890dee0a64334867d005a14f40ca8b6518b21fbc48d41ad835a1d8c488419595d62af4465848f1a9500b63af87ff188a318c5e18b6115ce315c01681eb032918fe3ff81b3189231946378aed16ce316c48e81ad0a7a18fa3b4c76907c2032c3b88cdc8ed31d7c12982f90a4241e482680ef0ed112262e585b515dd0a6637c86f70ffe06cc14c867d091231040478c2c8eef3c0408e81131dae3dcc3ae8d6701f51ce639c89108ec710ec2188c408ebf1d7c3b18acc8ee3110c17881310eba1db688e80fa8ed33cdc09d8f9e8ec71d7c3d78b408ebf2da41258aee824b16ac0924005a3c200123abc4371ca11d4e218843d18611d2e217890e8e93034c3d2474781a6442a247c8cb08622b8a14cc299091e30d215ec44707660ee41c882bd008e04da3a0cc65178635ec573473d888e20a406680b502611ce648e83e712251cce2d98e50876f026c0444005800a0eda1cac00507291cc60028748818300140604729800a3912393c0051b791c8e00287768e3700143d041a3800a068a243c005090d0a9600282a489cb0014272456f800a15ba386c0051b0519ee002867a8d9f001487146c1800a4442321c0052359187e00291448b73001483145af800a45ba2c8c0051b1106f600281bc84d300141344339800a0ce2249c0052199077600281dc892300148674097800a025a014c00500510e4e002839280af053c02b448f8a8614f461c448d82d623dc1238a4c891310b421c8c3088b714e4374440f8b660e0c0f5840f083b123c24684930b21103e2d983831aea172437b86a50fce124484b43db9b52161c87343d78196374a050c43905261f742c285870d9e02821e2c81f10b90f0e20b909c835b10b40d6402d8366315c5e18a6715ce10b4125802c836f06dc41043538fce124405e42398aa64682107c23d03d6092c2da8a7d041d08de2da8e50832b08f437b87010cd219e411c823704ba041c0ca81c9081e24621a6c75702ca072c0dbc1b70da10c9e1c18488853314fc2a18c62852f18242bc427184e20a5a132c3830de509462a88dfe849b08b4306826a843b153c14c4005800a1dc204ad05b1ff612d483340538bfa09b2002c005100501460f582411dc9013e2cc86b6809b0e0c3f34005800a08b4026821d009e0254028845b107e3ff40c18fd0809b013c10e8861000a0254026845b045a38c42328e7c809f014c02783d7043a3e320f3c1e703fd087638d822d00090836148847b1b5e383439441e78b4a191201cc4e3007102e683e9009096641ca004c41d0011028e121824b2366429201cc5b10145001601c82230009028e29a85590c3d00160028802811f17948e940859d4e3cd2002c005105a013c02684110c85006e85b91cc802f1044005d0f70b4a35e2002c7ab0016006c00b808500a6013c06581ff04a216942cc800507c20f9c1ed87d0800b16d40e485cd0dee023c24580050146136440f40a38e0219e437b86690fca02e40e881cb0f822044051878681731c0433c86f70cd21f943a587470ea61d04051c5532395023e38086790dee19a43f280a30e961d1c3af808f0e81028e38086790dee19a43f281d103961f044348787011f15448e540858f56005c2da801b0392002c3f2824f10c20fc406581ff04a2168c427800509b21434042875f10ca08343dc40858b6a1f941f885cd0e0219e437b866908661f7404281cb011e1e0c3de854d2395023e2da820d0f8d02162da87e50b9a1c0433c86f70cd21d1c3b187530bce08f42a5884b23961d02002c5b50fca173437b8669000a014c028804d043a1c343a3875f0ec608f412584dd1b4635a474280a31e01006e39187ab001622342da87e50196013c02680fb07c2173438086790036097412587c680371f9411e87c680171eac005801700361cf40268053010a0f843f285b5048a023c13086770df20f142e5408f829a1f92042c7e5048a16d40478051009e42a470b8701029e19e4430825d082a079c7f782091e4d006e00587710fca074444440178e462232005c723111a1eac005801b0172014c027804d010a143400b880a81731f9439e824501710216029804d0651006e3d5873d010a1b0400d80b98fca0f8420a90a910c21c040a78679049a097a00dc39900a6013c026801b002f0c8c14380fb002e02dc3cf878510c1021639e8723001615943d58039000a1f9400b808f00a601440268815137a152c436876d02da021419483230f0a21840a788471c5a1e3486f826506a63ada042c039000a1f94028804d082a03d4430814f1dde38b405c8dde80171f942d78399068a021443085ad0f5600e4027804d00160f0c07d80b7046216e4193887907e20d32193c50d22060c9a2dcc053009a1ce4399879f0a1a45e21e1c3e10832223439e834da1521bdc9018882810b105400d400b8f5600e4118881707c21054203886107861dc43f290a90dee1a942dc800b011e0d14042843900a205b427587e1029e1cc43938513212e) (ReplayFast.packedGroup 6 0x381a61cc99b09ee2d3261bcbd70f062c5e3b387a10e4a1ef40a783f1186a386458b4c35934a13dc5d447078002136438391d4932f264c3b385c709ea25d429d8b3321ce13dc4cb4c319e7a3e3a60ec97709ee29025ebc4e9045a1d9c00084d903f6080426982d51787033c36049878ece261c27b8ac6975f1d9c58b4ba3919a10d446a4a839fb6257a52cd14d150614ec670496d92da2bc421e88ce92db10ec21c88cc928f25b421d89468ec317043b0474ba3f61d2c66a4a2f94b213dc4bc49758ece28bc27b897496cf0a9c190916683ab000426c838f05b221240ea8b6589a603742434b2f87e21ef258bc99909ee2cca4c9c5e31c2a1d4a27ac767165e13dc4c944e989ea13a2574c14f22a92896574853b14492bee2d985b5162d2aae2a38539155529d66588a7515f52d86012867a8a5b155c2964a7594ea2f5c5568b74911316a42e688890ded2d4e21990e694cb306c29d8a5a92af10fc435492d925a299429c8a68925b14ec2a38c3685eb0bd4496842f12ad0bd621e8431192d005600a82f505fe3a1a5a0c43d08622bd254ec953085e24a2539c4311925291e5398435153113ee5cf843516e513d627a84fb18e213f44e445018a0208f41218a468a03297c11f8b5289f713d427d85011439163669c8c0f16522a745568ba287b716341ed4aed887610e4496458d8b1a0e82573c43b0866227a55ec247048a25e2557c43b1d1d13d688184f49123090411f8890955330646a48aa917522ab60cb872e94fb367c35b80cf14cf000426c84d305ba1b024f7c0f504d527a62f385e31489279e1519204937b26f42758ce893bb313429f8e1e93b7090c11e897709fa291a488c91109fa13ac60e400793b613ac27180071429276e4ed8d510a7232ca131c3e719f9020e192827f227e098c1ac80910105276e29a853f1961202e4058c9f0872335a4ebc5e31aa5273e4e78cdb086a32024e7c43322450c868708320937b277427189e0936f133c27189dd07ce27a2267c9e107ce27b223acf0d0bfe17ec88f8479099e11d24b6c9cb087a226a4a3c439113120564d989a7135220544d5491d89d62ab23e5c91d123e138c3e589f8923f39c44fe491d89fa13ac69983f119d1246e00084d9094e1dd448ac4831055244e2758d569223287427189b0921f178c50c48e191c213f42758ce9086634ca470c8e109c627e421989dc91c327f421989e0919708fc4bc488d998e13f43d7c9e70f5d133e3ac84ce87ff22a4275896c83370ffc0cd483f801e20fa444c5e30cfa480c65a48838a9212ac25291c50b4601240ff40c5818a3aaa43cc3f107ce3222437d03b1d1521b676c8f7b022a3ea2434c2ab20a1219669b84eb1401218667584eb13c9212e5be83eb17011c7638e8bf507ce2f92423cdc507e24402421c947126d20fe00084d90956129415b870c907b02a40ff482d89b21e02415c48501811d361fe874c902f120c6e144e989d231da40ac5e30dd1204612182451175022e045803f0655202e219843518f9200e52d823f169d1ffe1f583f119851f2e1f889dc8f071f2c3c187ef8482091c51b47e9887a31ea3f2caaf047e2eba26ec4dd141613ac6a244dd89ba13dc50947e1886610e44e647db885e24d23e8c24511cd1f1e1229202865303c419447c1850e425a3dec9e509ee339a3dcccc119a91ebe4eb83eb13b11eae8a98aa88f53090c51f47a1936e13dc60c479f8b660ec64f78d08854311143c883b307620a840604791888a0e441c980c105660ee23c3c06d01f51e0e12287ca89eb1e4428084f514151dde901808f1269107621d838308391da62f18886872b03841ca4763816e1e923a9c5e31a911d2e8fd843b12b51d0667184fd13b5183e1228d408b5f1d4c3a5891489130a1c868435585260f421a9c02d18e50a661fc8dba805b2bbc0168355071a01545b487631d92247c63385b50b52312c21d829919ba17343c486f70d4a317415ec38506a50a666258c6705320f841f38c55045a1ea42d74299853209241264299923e16d415e86f70532172215ec669057a478a1aac055005a1d7c1aa8aef03ca2da4633891f17961224630814f0c1d122648f85b5036612241f08195187a150c21e82991ca1183e15e88e089132f2c48f85b5215235a437b840d0cd206548f18c3d022e150c3c441958c1206521aacaef00aa07942d481b316d2319c625891f179610ec15e8da30cde17cc29b8c6c857b041c62e4195888211e202ac1951d92015214cc4f713910156016819505322bbc2da81b316d2319c6258cdd18c210cc2e686f7057a29ac0ec860b139213dc0508c3d00aa020489742bd847e3c1a14cc73d032a2bbc2da8b6918ce312c0f582990b5206cc4e48c6d09ee11f42e486f70dde0e1462e41958ebe2bbc0ca8b6917961cf415e90f90fb50af611e844721521bdc33490fb23c506565778b6918ce312c5e5823d0b5206cc6368537032a17cc311866f041d06562168c5c805b31cc17c802d1d922bbc15e8b690ed21d7c0ca83e10c1e0d5437b84888c1f1d7c129802d12321d0406985210eed06563af8aef0b6a0af45b487690b921bdc33491e3032a0d5633491e318e2247c5e58d4b022e35ea15ec2f9005a3b24577802d0ed22da406b84470ebe1e0c1f083b31d8e0af48d7859d06aa1dc430790bc8f0716d422385c90dee19a432891e28ed3)) (q (ReplayFast.packedGroup 6 0x1f6c21d867799c613dc4f04421882a1364116842103361b1a210c05f037a1ada194c06f00ae13a4690876709b20ca4210464189a607ea194c2d9082a0ca2267c0eb03f910863b3806f232e108426790e6884301bc60b405789d21d9c26c87410dca06f402b81fb03fe03c48ea40578ece13a43a086e5037a1adc02b41bd8002136416a405780de13a43a0888d037a13f470484d91f7229e440185a9084219dc32b85e313f6228c4d9805712fd10863b386f9107642a44c541bd89d21d0470484d91f721b940378a7910061d9c2d4800110a617043b08a6702f2008c8df8a7d223e17dc14381bd03fe0e0405b8d210be6195c32086a7074e2e2466d893f17da108466748538ece01bc3f28cc709d21d0470484d91f7229e44018d2121cd1d06401806f0ece114427e84ef13ee28143a0898f07e22192228c80300de1fa42da84bf0bc6247c87384bf00de1144429491f8f62247c1f884f719c51ec63d88d2c897f01bc6a384f714291146274876709b2114416c84070651114603787e9130a34b43a08cc71a0e42a437b86ff0d4a1b0c25f80b708a2367c58d42d589a60b5436044519a5a1144235498580de13dc29b8a148237046c1a74975a356169a419c83309c613f4450496b953a10f453949679a1613ac4f641538c1a054a392c9670e4a2c124b3c3f107d62c024a5c9dd07e234e429c8ca2914b2ca41f88b0a8fb747b44b3440b8c8e102c3ed480380de13a464188a510063824277874a914b200c27188a5086610ec4ae48a599ae10dc49d487190e224f421c892a90e310ec21e8c7e8fb717ac2f886470fb63992195caed065521962da91f6907f2c8c21b88d680e714d40394833914a13ac4b547bd8ece1ef44ca482d8a7232323f4c767166213dc4ca44cf899e13dc3f4482b89ee3532406c80d09ee27f41f589ec901b34b41f58d069007200c49f843719b5200e219843b12c11ffe4db84eb1d5233a23fccb0707ce2c523f4cce307ce341a3f2c5b30b6a2c623dec4eb16691ee65fc824512951ec627b89fc8f5742ac365c1790ec10cae640843d127d01be274832b0d9601ba19ac2ab19990cae27483350ece000426c87ab09a60b5419586c08f57034c0ff432b855a104402f832a883b10441d984111066030219ac4e900de107426e833500de13a43b3800109b244ec0f884d3110a0b5403d86c08f432e5c2278b8e8e8711fc026472587ce2c4a365c4dd083b000419043b18a8631fa19ac06f09d2000419087670e4a034403784e90b52264c416874308ee1b2c2268deb175e1ef41d887a1186a09140f5833507ce107468d474380de20b46f587a1048a2c5a392c06f09d2000439283218e520c8405f81fe8e4b13a43b384dd080e136416c832989a607fc19481fa8c2b200c121823d14850ffe4eb87ab21cd0b06605843317cd098e5eb83fe825b1ffc1318cd6818b39dc3dc407d8b622bea037c06f09b20b0409685490c2a13a4160812d018a01f455b8c91201a01bc3b387251ae61f942758985047e2692062c54900024764155883f0b42031438646158c120a5c4138e8b06da1ec488c43218b4607c40f982690c2901f609682c10a9201bc27484d908920aa43fc807d10e2166c041c5a30b2a4584190840701ee020a160c4d909d201bc1608609231e17fc23b880d052d0ffe3f4893885830ffc274812d0e860f841604743800213642a491d9239220ac3a143ff858201bc39242c180de13a426c84dd07fe219421b87cd058122f644488bd04862412444c245048e296a430cb2507e22c22160c3ff10c2091c1604861956e1d9c8748d7311123e444eb47ab955629d23cfcaa916651c9643283f110c1070e1238a4a825b01bc26e40b1815607f2037c4e90386093c3b384e9038604b487c844709b201bc1f08b6701ae46bc01f80b101f501be0e1812d088e13a403787671442035c8ab80d10f3e173437b866914aa40344ba87250f562ebc3d08c3521ce218c7d14a2f847e2d2a510c1c3025a32a4274412da20613a40e1824f0259265e4cb8af708722c124cbc43508662bc2096c12d0e4a10cc3de412d838604b412784e8930f3a6c531466b965a0fc458744f583f6080406a86c0825b04b4881866a825b1e7c0969103201a295436584f50b6a439c4bac7ab047e30d23cfcc3f038519ae59787248b131624121823d1441162655d823f144504b609684e91c1216243358c39047e28ba335c243047a30722c4c12d09d2382436584f50f421e7c39244f58b5213d44ba89870cd608fc2c489968f3f1ef41f8879e825b152c0e1860b025a42f2557cba3086e10f457b48999132250c21c8930913310ec205c43d19090c96724843b087223e2153caaf160a10dc46741c3838610a42748c3700de0a9c2058898854f13642a582a722ce0d845d690e1064930de88181c31bd610ec3de4b17962e37aa44ccf2b09ee39644e6843711312f5e21d84391251070e88181c29003091412188c48f3f16d480690e721521bdc554872b0a6e2aca383c8011d3e3052365c7670bbe13dc3d08c35049626620e1cdeb09d21c1c2058bd70f06264c3b385a90f421c943d58c350f3e053c36581c30496072c4cc479f8a8a14ec6a447078e0e2f5c3c184d909d2264c58b88270a6617fc3de888722d60ec2383cbd7186e1e0c81d87bd132613a42d484150e0e06543cf83b114aa) (ReplayFast.packedGroup 6 0x16d42d480a50e5e06643f380a70011243e29b88e087b7151c21c828d07b5081e1c185b5040d24061c0885a905b42a437b86a50b6a178c8fb8237212e20b2367cee90aa212942d186ce91db14e457e48e98bc625b433e88e38a7614e451348e188fa47f446bc2870471234e6f88cf7047a28f240ac435046d1376122824311690f1e40a84dc840f11fc70282c70972081c1e346cfa2521b3a466cb41119a023c46948c7848a08f446348cb848a090c45548c994a623f45fa888d8a7647d21afcd8f06be2232451d1891489223648a8de08e3f044c39640c7818e14c439d85a30e3d051e2d28146902f120440b402d8b8e00b2050c3f101411dbe2c1876e8dbf14d436f4591911a1642321c64321a122462848da0866b144c19a47618a121d821e1c4430785223624189e68aeb16a42ba40af842e02ba43cc39111d121962fb919c90a710cc6be47ad8b561eb234bc43d0d2d1e3e219878e8edf17a43b740278022009a108c42f0421210e1f692008e373ba415245319dd21c6a11cc2390a623592401c84307e20fac49947d1848222aa32ec65d0fa2200a41dc83314a208fc5a24833848608f451d482b9192091c51147c98f92240240aca53048e23f23ffc47d0ffd203648082411695200e32e8b468c873ad432147ff8706475c89a47e98916297411f8b508917090c11e8a4484fb1f9413e9091078a0c9e528824711f509f624585f10486091445b827d064e22d23f2c7e511f2091c52747e58486091445947e18fc2297412389068fc3090c12288be8fb71a9c1e2868a8f972e1c11e8bea8d4f1a9c5a1824111f11ef63748b510482241a3cbcb89047a2fb2311c5c90dee1b242f885ef23fa1e5c3d18623047a2f323d8cc190e8308f45d446e9848a08f447746a7848a08f44714677924209145e6465792620f144a1464f800e40346488cf68c7b35d411b909e8c470a441478b6a873716a423e83d10736186a296c52d18aa0f9c62545cd99b210dc49e452d87da0fcc66544fd89fa10ec21688d289fb2c0c21888ce89ef235c2188b1e89df240c2188c0089d72c1c2198b2289d322ac21b8a2c828f07c406081470d81073e0e7902b04b9138e6778d4112dd13765f08d4111f9136633480871a8223d225fcbe317c111462288955085e24aa228c431087a32520decfdb150610f4650418981a2394206ac5a90cae394434a85850b6616d424b8b14800f114406a800709b208b4128406f831240da003c0d5000e01bc0de84dd048e30fc41941bd8ece13a422886e5037a1adc06a44ab91222254123897681ab1144003806f09d212fc2a8800109b23ee448884ab048a0abc06a883289bb1a9c27184fd12f912fe003806f0a0213f44ed88cb133511d649f824517d9114627784ea88430334223813086570cac476824714810cae11f82411175015e02b88ed048a2d32194cbd5048a24a2041c961048a303a039c95b048a302a02bc23d0482240a003c32909d2001c27184fd010601cc3b3805713210ca6311808285eb23b421b8b9e80e701cc041c4ef000d01ce04184e900e61364155911e841f10e443c41d58fc2276421a89ca81071d9c274807300af1b940de80832276015a039c4e909ee001c27e806f09d2138c0398083141a178c2da82f480e714d45068e0900e5021e6778b8b17e2218c544408389d213dc00384fd09c601bc27487670106021c50940d5a156030c134871a810f110c065813105e2136406a84151c1211d47dc8087015a193a041c00709fa138c1078a12800f01bc00387e90ece01bc041800709d21ef40ea8869114a2ca47048afd086a14b20eac0830c46015a003c00703aa020c03784e9097e178c60b87b10b6a108406690f91c820ca48e0832a88431ec448f8b530ced001e0ea85b509d21d9c003801708421b940de913a8843020c03784210bc60bd647087cb21cd07562da808300de13a42d4863d09ba11440698e411a420bd4324867d0dee1d9c2e6880d10d617e40ea44dd89ba18f6041862300ae16a400384210bc601bc41980830c7a10dc33e86f70b6a1f2c2e640838106255c041806f09d21d9c26c85c70e821ba450482d909a644ea374c06f010611d43744741841e01bc374c9131439020e04184eb80de20ac50e40838ece01bc8cb84e9082a136400387410196110c005813105e203540569095010638247dc8086810713a420a806f09b2259c4de84210bc61ba427582a9240a21dc2a78dd32186020a3a0c06f0b52001c311820f0ffe20cc4de84210b9a10ec2f1915a8a5b01bc26c80071f723484873806f1a4213a43b384d90b5216142da87e5167228cc564852d1b41035615780d50ee913ae4e884eb19651a9e48e89808c7b27f42758d328c4713a427bc2ab123510860378a1509d63542003c06f09d2136421087cd000d10867048fb914f10cae4e884f719550ca64f684f71a0d04a62e68e170dee072431e8129038d083e03784e90ece16a426c805706523ee47048a79084211d419584fd121e251c2f9866f102a083c4c489df12f6218c4ce420f8b5217cc3378623110e262c107899e86571d9c274806f00ae0ca423a842109b23ee470491971a420cac53c85a90be6439c33786a688eb13642e084748d4f1a9c1f38ced16162fb4543886317111a9e58c8d0f17f62a444318b9286530ca4277c4fd09de282a194c06f0652))))) (q (q (q (ReplayFast.packedGroup 6 0x172c37e86b30dee1a942f18727123e1a946c587270d8a1f24446821f117a38241ba87e48e4f3ba439381ff0b4607cc4f64727816e033c05f873f0e4d1f366c585b5000e178c19087cd10cf1e0c72847cd8a261f3449043219dd20c82429c7ed076b034c20882ab8556219c1da85ff214d20a62e586f50dee178c2d489e68fdb030c2f185b5000e16a42e586f70f0e362c3f6867d103f14dc60c47ed8cba16d43c38c191b161c742da85cb0dee1bd42f185a90ffe1a2a3c3c5cb0dee19cc2d480d3082239044f081b18f3a06c23a1c8f711fa23ec103890488b7178c33e92031c750ffe44b8909043e24120d8c47d0bc61b24377883907023bb2061c3ff0886178c2da80070b8e030c0d88743019604c4056823b0032116c6e9893f1ca210b4604477d85461b0222dc0070b6a0ffc0d880cb088604c4056823b0b8e006406187430bc624745ef84391ca108ee0658443026e105451380fb007e21dc8a58476836316d4003823b073206c481485c90dee1b240168831183106c61ff80c30476032c2218131020a16d400385cb0dee1b2422d8dd308ee1c1c22681b1183226b4410445b800e16d411d85cb0dea1bdc2f1845b08722f540cc8b428477030c1ff84430b6a001c0658131020a02b43f6877d0f0e40a42e48b4512361bdc0f5823a8f0f110c2068ec7212a1e1a3f6c41503ce2fc23becdd30efa40a47ae84888efb110c09b807b1ba620a420688731d8d12265108be681870ffc22185b5000e17c42e586f70d4a19cc36e84890b1a1d0c3be9029019604dc06189868f27153c3f68eb88187030c03d8531050e2fcc1d0477d8886463c20a80cb026e04c405680fb144e00fc43b8e09065a30a48c6879318051d0e5f8858d88860334206886702623b1c05682b7212a46da244c58d09120f9c5fe44898b6a001c2e586f70dea17c42f185a918321ffc5fe445b800e0ffc3648673091216d42d4845b07ce2fdc8f98bce88b7116c2f187ff1831163600383ff0be216d42e586f70d9219cc2448be70b6a172c37b847d17c2178c2d480cb03fe07a45f186ee8913110c41480cd081a0e040988ec7020a0a1c41c918b1801116e40f8bf687ff304c1ff88e1000e16d4244871d0bc6171c2c6845b08661e3c8fb87430efa00645fd477d8a66171c1c18a0d003224fa3a1c5b50bc61e3c2e38019123916361ff88e1000e16d4244871d0b8e116c3a1854f00321634040885307062ef41bb8bfa8b1b16341bb91308e87001c2da84890e3a23841ff845b0e862ef41b88bce8e87172437b86a50b8e00644ed8e2306ee2f6a22dc5c7177600641bb8bec87ff238400385b509121c742e486f70b520ffc5f28bf50706116c5e98e09181a11fc487445b8e86178c22d4743800e16d42e486f70d4a17c439f80b7144e1ca65178a5687ff238400385b509121c742e486f70bc616a41ff8e090e522fc43c7877d0a7629945298743146d1ca647083ff0efa261a1ffc8e1000e16d424485e307fe032c394878f144e2482394c5e317c2470c5e643ff91c2001c2da84890e3a172437e86b301961ca45138a0b144e001c2f885c90dee1a9484b8383050e001c0ff877503d2142470283fe944f3ba406181ff0b4627b60f882690e751ca641d80c30e4e01ec02f82af00951c9e2a887cf0e1a1ca43938bed1352142410f8be891c3122447089ec94432f343d18bba93db001c2da871d0b921bdc2d48be517ea302c1c1847d121f1f9c5a548e1800e16d4244871d0bc627b4470890f17ce2fdc3c783830a663a7c506c08110a5243e00385c90dee1b742f18537121e1e3c528899512f12386003871d0b921bd437b85e30b5217c4470917510761ffc505cb47047e294a470c5ef0b921bdc36e88e10102154c5f38bf70706214a4f6c4890e3a178c2da800713da282c5f38bd50a721e3a505c5c90dee178c29b881f0f1e47045e649ed800e122438e85f1183216d42e486f70b52178c37a881f13cf1ffc5f8481f979e207c5f044898c86122242ec85d20a20a1c3648673107232a443489e197aa302c5fb8665180112262448c1893b72f1c5dc44898b6a001c24483d093af361c59949bd8b6a178c7284945928a023c1af8922936f14e411b49a7843e2fe24cfc99f150925fe4bf80a3814626824cfccbf04962e1a1d8c3b119c1265629d8da6912726344b0889293271df400c46cb8d8207ea0aec5090ec21b2c0ae913a92f326bc4d48979133608fc3c7458d97da14042c647ab8a121eaa4c8cc0f11e22584484498f96d60dd45c0498b847a1e5c1e28b78911b178c2d48897135e22344bc49858a76183a4c0c47f02da202e16384b887ff185440583fe92ef08f4121897692fb144c00c4335866a00624bdc54d0c02094c2ef8de692db178c7878b83047a08da4b3c187206500262da91fd21521bdc2d485e308fa1bbc13986f50a6e00241e2839b122608da004c5b523fa42cc01e847d0a6e178c41d8237001207540b28a3a92b7256c0b28a51078a293a38fc71f0149258621b8cf692b726a41e289a6807338fc01c495598fe10d466c493f8a7614d452f48198a6a2062490c53b0a72293a2c6c5e3000e297c2c6853b0f1d247e72891f70a76297a48ec5350a722f6a48dcb45032e294248ac00722ea3942489c23d048628e2488ca4f047e2d0a0ccc1eb0735029e1e28f431771002685486f70cd2) (q (ReplayFast.packedGroup 6 0x324411b41c18b6a001c2e586f70b5214ec29c910114de28e41c1812f8e5e149c3f340c3809a04bc045404d819600f415985b50116001c2e587010cf21bdc33485c7144e15440ff91cb0b4612a41438019009a030c58689cf1d960dcc5b840c38bc616d40038e51105a2772026c5cb0dee1a942f88ecb1702425c5c6403d8566022c2f185b5000e00f452a800919061e7413e8e50801329542f185b5000e002406189148013032c2da85cb0dee178c2d4847d03fe07a400486ef070620cc11b81d51dea29b48e08a80807b00f4159808b000e013464185e303821c9c11b41c1848a25a2026c2b3007a320c2da808b000e178c29b8e51048a195a01ec2b30b6a022c00385cb0dee19a42f185a9019600f40e08273014a1cbc0828131085208dc4b685390a4e013464542738bc613ec4db8b72838314dc327403d8b6a022c00385cb0dee19cc11e803d173e2dcc5c78b970f421b6a01ec08b047a0acc2da80070b8e188c1a987e5007a1f244c5403d8b6a022c00385cb0dee1b740d4823d216647f401e80cb03fe07a423e85a90bc61bbc13982b30716055c19681f10b461694143854d110a14ac03d86c1034e070414282d10671055e0ab8d7087170e2c1c38b7c8fdf032c3f6c1ff03e6445c09847e597020f145b847c9847a17c42e586f50dee178c2d4898f06ea1ffc5b642b38566006e069801a8f3b001c52a88111ca1191601f919885670acc1af86448e37092c8b44645811616d400382b30c86108406980c70bc61914728853b0a72371445984111471191615986431e490ade8cf90b9056e187a210c0d30e350bd617a853b1e7a2a645208411829e1cb2159c0070116034c21084111c82191433282b322e6001c04580d30842104472086450cca0acc17ac5e3046e0bd42f185a9155a092c54c8db111751d0e08280a517510ace2a980d310f211146fc82b32171104621080d30116001c20885b5000e178c3328f2b1ca21c9e29c8cae8ccb178c2da853723fa08dc14384292171104612280d30b6a172c37b86730c8a10443628949125201cc33289528d8b16a40d84645848a16d43e489688c7b034c6e944218116001c2da85cb0dee19a431e80a5020a108231ec44701a616d485c828707a22ea225fc5c712660fb439c448d800e178c44c823685570f8404782ab0919023e2da85cb0df21bdc2f185a90a72480c0478237086a2542246c48d07ea0fb4644448d985e0fac61943c78a9e105470482a910ee431413f8bad06450e9629c8336864f31f46168c75064e11fc405432798fa05b44e542b98eba165c0e34123824633ec1fa8c4e82470fb4633411b993a0fac64540c389f62ab4523408b8b6a030c31e811b091a0ae42f180070b961bdc045893f121a2fc43f78d408117022c81485b50b9615440918327090212a41438bf108761ed45fd865d23ed0c9e37e86b30fca1e72091c5511dd240a42da85cb0dea1ab437e86b30dee1a9447e88fb0e8623dc7118383090223e42548c5305460a1c1d28722811716d42e586fd0d661bdc35285e3082a1914393893f078e12fc7048509064a022c728832707ce1cfc0918eda897f24fc2f184bf1a821b1455e821f11111c9e2a88e27097e10ec393879d97f6269c4d5471d9dd23db40fd829f055e1b02322c8fd11f6242444b83ff07ce14247dc88af03c2073481f42b9881a10fc06980c70c8a467c1dc8a1105620ae430f44bf97da2fa410f89a8891b16d438e863d0236077c81480070b921bdc061848d1e7e0a1c5f88bfd0d4a1e64486448d8b6a40a400385c90dee178c48684bf091a294c29d83c6891b16d400385c90dea1ab437e86b30bc61fb421d879d1aea123410388bc8f3b001c29d8a65040e293225fc5b52052172437b86a5097e1f945f08bf908760e8c70280b70f391f9637e86b30dee1a942da87ed08761e643ecc73f050e02dc3e0ce030e75077e2a485130642209c0ef8721a30211da38ec11b0a9218f420684ef81a619142ce8720823730645fe85b50236001c2e586f708fa16a427787e716ad13be1c18bf0897f2fcc25f411b8c7a030c20680d3087e0ecc1dc85b5050e0e441c080d3000e16a42e583d10dee1f6448184ef1802046c159c2b30e45046e339868f17aa116c29c832f023642b231ec71d2142030c2f185b5000e16a42e486f70dfa1bd435986ad0fca18f46c587c111921e0c728853b127e22bc5288a4d0f6a081c1438f3f14c91f063e08bfc903f0a1c29847c18fca030c2da871d000e428431e8d8b0bc6171c40f87c11ca247dc48e890917da1ed414387928f83362c85085c90dee1a9441481ff0b461a2c3e0873a9053362c85085c90dee1a9405b873f0d15207e3f28551018616d438e80072142172437b863d1b161bd435686fd0d661a9488187430fda1ed439f84f1850e02dc27847ed97762fa44c089a88c7b034c7bb87ed0bc6001c38d863c8fdb031c1af89208e371e0c063c71b1dd2031c0ff919f056e1b023f2c0070b6a1c7485087e50b921bdc36487ed177a2fdc4188be08fdb030c3f280070e3a16d48508c191b1620a23f2c5b50e3a030c3e6c0071eee42843e680070bc6207c31e47cd81a6015c3e4c5c90dee1b241e88287217211140f287a30d4d1c763f680c30bc616d400385a90b961bdc37e86b310a61c743e687c917f623242a889ab1c4e269a3e4cd8b0b6a) (ReplayFast.packedGroup 6 0x98e122824309ba0f9c45b416b800e034c308816b04c614ec29c892d07da29ba0b5c245048605ac1f688b684c716d42e586f90dee178c2d482370b5e0fb44a292030862321a107c167007a16d404580070b961bdc33485e304c6286c423824310c608dc107884a84c7046c01e83e1000e034c00584210555046e0b3803d07c216d404580070b961bdc2f185a914aa046c00d827d0512137416882630cae251c9018ef514d90a2636485e30c1e0a2213ec44301960bc432281308237046c06281b194363bd43d7411b87c216d400385cb0dee16a4069827d0362046a13ec3e10015059e01e85b50116001c2e586f70bc616a40b3827d07160f9c19382452406183c29a8c8c864f00f41c583f307ce022c0b383e10b6a001c2e586fd0d6604b4193827d040e15442e3894d0e72227429a8e27043e1ee4246438b811600f40b383e10b6a001c2e586fd0d6604b4193827d040e15444ee848d048a11d425f889b1c4e087c49d432781963a8c1788a27015a0e7a13ec5b5000e172c37e86b3025a081c1f086f70b8e16a41909103198a09f41f383f30e721f1c617427d8b6a172c37e86b30dee16a425f87c7064d04b610385510b8e21541908e27198e1ebc10f812c840f034c0634167807a0f842da808b000e172c37b86c902ce192413e838b08161234122820705130f9c14489228817034c0f3438b84fa00f42da808b000e172c37b866901961cf47518105014a0e265c583e717290ace67383e71a1109f601e83e10b6a022c00385cb0dee0acc214827d09b2046a13ec03d0566083c2f8816707c216d404580070b961c0433c80cb04fa0f441438ec70f5e331c38d884a82cf06a401e83e10116001c2e3854d0716331427781670bda102a0b3c5b50b961bdc33485e302ce08f405282370a6e14e471a81071925059e2da85cb0dee178c2d4816707ce239c12292030c1e14dc6454289a3e625220b3c5b50b961bdc36e86f50bc616a47878e51048a19dc4998939113624d423e83d1216a059c1c4832f051207b430d438b807a0f842da8007056610a41c58f2b09b3320c1e880d322b10e2e01e82b3041e0f842da808b000e172c38086790dee19a4065827d07a20a1c76391cb10950ace01e83e10b6a022c00385cb0dee178c159811b0a6e39441228803066316a406981b0823716a47a882452406046a159c03d07c216d404580070b961bdc36485e3019609f429b847d07a23944143823d1d8e212c3b98d6e84fb048c00b80c4807b0cc42f685f1007a09f415985b50116001c2e586f70bc6021c21d88c5155a1362043c5b5000e172c37b8669010d0cc601e827d056616d404580070b961bdc35286690bc61e0c11b853b010e1b6c525804d15250b46003910109ba3942026c71f0e7d00f613e82b30b6a022c00385cb0e0219e437b8669009a15448e5803d05a20cc421d88f4866316d42e586f70cd21544380867907150b462da80070b961bdc33485510e0219e48e586a50df22e2c2f185a901862e4c40c88e6807b16d404580070b961bdc334804d0aa21c0433c91cb04fa00f415986fd0d661a942b282d10a55013613e82b30b6a022c00385cb0dee16a402683310f0a10ec4a7838312d211f43f388f48f0b154c27dc5b50b961c0433c86f70cd20e2e8e58b8a866309f4159889885a310a430482e916fe094c12583311bcd013613e803d0566022c003804d07160b4427d872f8a6e14d46a644fb8b6a172c37a86f70bc616a4728860f129e1ffc02b438b888218243c2838b0bbe094c4bd83319bee03dc198404d84fa0acc04585b5000e172c37b86690bc60e2c02b82370a7238d40268c93020e0292208c537195d07b60f6815684fb00f4097c0cb08861fb2026c5370a722dca01ec2b30b6a022c00385cb0dee19a401e804d09f609f43c1812f11ca2ab4052872d0822045c21988b8825f16d42e586f70bc6394429d84110db61cbc29d8a8b025e28fa397c14f0e5a292a36dc53b115a22dc097c383025d104651d88b508222a0213ec54f0b6a172c38086790dfa1acc37b86a50cd2472c472827d23ee14ae29580c3172914ae5c48b7d0642440c5ad899d13022e1227dc4fb0a55197608b88b48a57001c29585f10bda1d2c32e8ae7087610cc77a88b88cbb178c32b896113b23bd4540465791363bd445a452b8b6a001c2f1852b102245cc728452b8b6a172c37a86f70bc616a429b872b046e091426e87ff116d13ee003855309f616d42e587010cf21bdc3348527a396239227dc5b5000e172c37b85e30716015c72884fb0a4e2e3c4a4841119f5149e1c18ba9025f16d42d4812e89f72e0c60f841112710e2e2da85cb0dea1bdc2f185a90a6e08dc34587ff0cb90b462f18841046e081e1228942809b00f422480cb1a3a01340e0c54f2276168c0f981f109520a8c15a8028809b013401e83d70f3e001c159803d07ae16d42e586f50dee19a42f1913b03d20e6c043404d800e022c159803d07ae16d42f1804d1ca214dc3cf404d8b6a001c2e586f50dee178c2d485ef107645d43ff88d2807b0acc04585e30b6a001c01e804d1906081c3c181c11ca1081e64185b5000e172c38086790dea1ab437e86b30dee1a9433485e30aa2472c13e8e5123ee14e45b68b6b16f20c848818b59040e2dd213ec68b0cba030e3ec9096809b0acc04580070bc6013406181c104e7))) (q (q (ReplayFast.packedGroup 6 0xf42da800721f201cc02a85cb0dee19a403d808b018a020c538408b9502218c5c0407b8b6a172c37b866907e201ec536808390c635ba02ac04b000e002401e90f900e616d402a407390760fc4394823d0f51012e004803d0bc6001c02580730106320c11b85370a6a14e44a5808b193a31e419083f31865022e29c83f507e230b41908f0e8107001c1f080d3040e21ac6cb8429011e0a1c6c38cae80e7012c004803d0b6a001c04582450b961bdc37e86c90d66029c08d8937124e0fcc8f9891700e6227c19087ab0106087c4ae411b87e21a2a053c00707c2034c1038d97050e0f4402b408b8b8e16d40458bc10b961bdc37e86c90d66029c1f88bd323e626bc33683210f56020c10f8c0c814f16d4345808b87c2034c6cb8287040e0f4460c404b807a00242da800721f2032c04585cb0dee1c0433486790096029c2a88a2723962d7a053c5b50b961c0433c86f50cbe1bdc36485e3014e38dc11b81d5023606c40628c9c823733545c08821049638e43ca40a787e2059a025c08b019600f487c8009047a012c5138b5e8097022c11e85b5000e172c37b86c9007a029c0258b7123e62e7a025c0070b961bdc36490f919aa31e43d1804b1885029e045823d007a43e40048b5f00120fc4045823d0b6a00f487c8ce70097001c87c83d1050e1ecc025408b801200f487c80cb0b8e2f04513866d0b6a001c04583f106aa2f4a045c03d21f216d400387cf07a20a1c025407b8bc614e440a40558bc6172c04586f707e246c40534009807a178c2da800700aa00243c1807b19062adc6ba407b8bc616d400380d310d610a4047816b1aea14ec3bd82a48013015403d803d0bc6001c87c8009023609cc003807b00aa00f487c80090236057429d8a3903d6048a0aec5e30a72031411b843515022ab45c0411b8b8e08f4121891312ee28fc1ba811b0a01048e85486f70cd214ec51c824b014a0504752405580f642a438086790dee19a42f185b5000e01540ae8551040e472c64181231aea14e485486f70cd21544380867923962dea091c24511d61a9c1ba88f10642048a0aec0550bc616d4003815d02d6320c6ba85370e4d05ae0698665011e32ba0aec055007a01ec85486f70b6a001c122815d0fb6015a0aec5f10bde06a4347800707fa034c6cb86c5050e3f64194807312a60cbc84d834f06e2208c48c831f1d2d015601e807b21521c0433c86f70d4a19a42da85c721f2032c02a8551144e07fc8e58c910b461cec143801902ba193c8fb8dcc82bb057405e8b5d17360dcc5b7415d931e1e5a02ac03d21f2178c003805502ba1924139415d80aa00f487c807b0bc616d4003854d02ba32442088d7482cf178c787827282bb42a438086790dee19a42f185b50a72031411b843519aa472c3f24055807a01ec2da80550e8103162f18539087208da03dc5e30b6a001c062892100f63cec3c18d7480f70314490803d0bc616d400390f90b921bdc03d8d75014e2f3421a8be480f7001c2da80c50bc600f487c892100f625e42e486fd0d66171c488811b0a02087c30a815d06e644c208dc0190a92101c0ae85130c2a05b475f9016818b031479d85e30b6a001c08d8d75025b14e45ef411b818a3cec03d8007007a17bc08d86a7101a048e1b881e4823716d42e486fd0d66178c19087ab07fe1e244cd8b4f043e2642062c03d00f616d400390f9019607fc51385a30b921cec37b82870d4a031405e8bd117fe0dc45df40c597ca2f341b88bba814f16a433e878f08722f4a045c5e317ca2f3429c84351ca101ee01e85e30b6a001c03d87070116302c5ea843522ea35d2045c5b5000e029c79d87830115029e2da800721f2256c859407b8b6a001c03d8f3b011601ec01e8007183216d42e486f70fb60ff4198407b807a178c2da800721f201ec05382c117aa14e46ba40a780f614dc01e90f90196178c2da80070b9235d48fe86f708520a1c3648d1d0096029c244407b8b6a00f402a8c188097101c065913b009616942cc85a3018a1c8a02ac0070b921bdc36485ef21f2032c2e3847d092e0a1c89d85a50b32168c3118055080e0314025872300ce018c0468709037d012e03d805f0095031616983d51afe0a12045c5e30b5217246ba86f708b638d201ec5b5000e022c2e586f70e0219a433c803d07c2046c06284410246390c0968167078e14b20b3c0cb05e204c4056823b073d04b61f08e430a9e472c1c44123811600f408d85b5000e172c37b85e3024604b40b3826302d60f9c0d88949130a2a320d8c5e30a6e0f441ce8e5082d7001c045803d0236048c096808682cf001c045803d02360314091812d08820f842da85cb0dea1bdc33485e3019604c40ca8105154a02940b382431ca244ec0f48b8b07362ea20b3ca8907ce2a4a096c12d0a6e0aca096c3d70b6a172c37b85e3025a39443c283e70c1e0e741e88948825b09144a183e7129d048e06280d307c2079a062c3e10b6a001c2e587010cf21bf435986f70cd2178c062812d1c86286c121853b10c61ebc11b915508ce2e041f38b8c818b048c06281b10b6a048c062847d0a6e0f4414385cb0e0219e437b86dd0cd2178c2a982392396200c307884a82470f842da80d30e8a350c7b88122823700f41f0808b02ce046c107827d02d60a2429d853922020f9c5374289811600f40b383e1041e09f408d816b091a) (ReplayFast.packedGroup 6 0x10d402b90f9001216d4003808707e20202043c43500ae00242da8007010e43e42da8007170e1f2c7f84057801200f402b80bd02ae3284219811682af015c21c80bd0b6a001c2e586f70d4a00240ab8cff02bb0f9c0614157887200f4004811787e215442da80070b961c0433c86f70d4a19a406191cb172102f60048cb70b6a001c2e586f70d4a015c00480bd19fe1cdc69540bd8b6a001c043c7dd1a91015e0048057040e33ba02bc5b5000e002402b8cd918fe0ec421a8081970e1f2c2f38e5080f734ac3d6823d1741015e22380cd007a002465b87a721720a1c02b84351a75015e2da80070b961bdc36486f91a921eb411e8bb2807b3094004c5b5000e178c01e800900f6172c37b8081022e1d3405e808700ae14d43078801046e04b6216895880af00f403d80570102045c004874d017a021c2da80070b961bdc2f189711562183a08bc08100ae16d403d80070b961bd437b85e3154a02f408b860f100208dc096819911e9045e004803d00f6015c05e8227000e045a040c0570b6a01ec00385cb0e0219e437b86a50cd2002401e85c70aa602043a68157014e3ba405b80cf017e472c38685910a620a1c15182a90a3e17041298b8b16fe39b427241578102002409ac0cb014d0206004803d00ae01ec00380810e5e16d42e586f5044e055c08b86f70bc63944096839b03d62dfa08bc5b50b961c0433c86f70cd21a2c08b813482af091411e88f4826b178c3458841046d045e5c58943018b029408b80c4825b178c3078968810300242da807b000e020202bc5b500f6001c2e587010cf2002401e80570e9a04b40ab8783009605740b585671af62a842da85cb0dee0fc40a78135115905ae45a8a811476059e0a78f1c82bb16d42e586f70cd2178c29d886311ca08da0abc0090246015a09ac669014a04e4396412d807a002402b874d0a9616d403d80070b961c0433c86f70d4a19a42e38993025a0c840538ee9019e02fc8e5853105461b040fd80f5032a2d7c47280b0825b1d342a584fa818b137c12f408380ce018c0e2405780f6002401e85e30b6a001c02b808300961e0c11380c51ca214dc29d8a590cc60bd2062c5b50b961bdc33486f50bc61d2c47281eb04960294431839b0cba35ea041c0570106032c01e80090096112403d80570b6a001c2e586f70cd2178c062813522ea1e3c09641358a9616d42e586f50dee1b7436485e30b5211f41e88821050e0a5414581ff03d20d5c1cd86ef065a39443958387047a055a096cb9f10c62a62062c03d21f2015c04340838a6e45ca02bc009007a012c003803d001201ec062854b0b6a172c38086790dee19a411385270106015c2f785370bbe35ec4b4814f1a5d015e2da85cb0dee19a438086790a96089c29380568107001c2f1868b025a394202bc5b50b961bdc2f1860f046e08f402b875511d60e141f88082825b14dc67340c58b6a02062e586f70cd21124040807301961d0c09a407b801200f4113807b018a04b449f87830bc616d40038e5117e210ec486412d800e16d401e8009044e01ec062804b1b161e0c2f18e510a76298a062c0c50012048e224811b819634740e040c580f600f40048227017a1e0c38385e30b6a001c2e58e510dea30645f8843b073607ac46f40bd801211243f7407b807a002411385b5000e171c1eb807b1dd2029c05b80cf017e16443868531050e0a8c36081fb055203d405e81950a3e094c2e585c10dee1394352838117e2216c1d383f3035902f62da85c71b162f042e486f70d4a02c45f840a78aa607fc05385a322fd02c605b80cf017e207c1d440a79dd207fc39185a318a5023e21284f10179022e6b180b080f700f4004807b000e30642da85cb0dee1b7436482270aa62fc422081a90bc616a423e83d110420a1c14a828b06ae0cb404586ef0fce07b2045c385181101ee01e800907ae01ea041c5a90b92022c37b407b800e01ec60c85b50b961bdc11385c70b5214bc1138d8b0a6e022c1c28082811711f42f188452269020e47f8631169101ee1138bf080e7384c1e8404b88060652004c03d0012012c01f8073011e29e42f185b5000e219a01fc4030886032c1788131007e1db2039c009007a255c02580730f063c6400385e3156e08da039c60908063142025c5b50096001c2e586f70cd200f403d85510e0219e48e5800900e6255c37c85a90116020c0628b7a8107020c642408b848a23d2041c5390eed01ee2da804b000e172c37b86c9007a00242f1895701061924045808f046e091403d868a811f255c44c408b801200f44ab85b50096001c2e586f70cd21b240658ea3020a02945c5808f01160312047c5b50b961bdc3348105014a2dea045d1f30f61020e0258007007a002420185e3198a020c323808b046e0314208408b8b6a172c37b86c9048a01ee03d8930810700f40048403198a255c00385e31e1e1a2c78c823680ab093c00c404b807a002402a807300960c9404185e3000e04b411b40738806032c03940558106012c003808b00aa0c92045ce3d1379020e02a890d04822d5a03dd1f300ad01ce513877080ab002402580071c22032c75181050dee19cc5ef90f317e1012e00489570079002601e85e3000e002402580550f0601cc4238c83046d01ce003807307ea371411b842910d501ce00380d310d610a411b8a55116224b202ac04b0012)) (q (ReplayFast.packedGroup 6 0x2cca008cacf00222b5a01fc66b19ed00f629b853915f1004656a80a115a243e4569909107d621748fe828f1599002600480a3002200f401f85b5000e172c37b835f0bd617b42f884e2807f028c091803d802201ec05180090b6a001c01e85cb0dee19a42288429019607ac0a18b7708722e1a01ecbd9085e3012008c011001216d4003803d0b961c0433c803f018a1f8455981cf1ab500fe051803f06be16d401e80070b961c0433c807b00220024091804b078e311c058896f03ce01348158cbe809b16d400385cb0dee1a9433489a1009a27aa058c5b5000e172c37b86a50cd222fc5428a45009a2a3a01fc011156e0044004803f0fc202c201fc5b5007a001c2e586f70d4a19a403d80a3002200242e38443019600fc0a1813104fa04141f08415014a006453c8167048637c40d98b8707b62dda0b3ca77150a2a3c7118a68828738042c6407b814600240a1807b037a0d7c0abc5cd086610ec4af407b802200240a187e1014616d4003807b007a172c37b87010cd219e41af8157046e059c5d08a9b049605ac85241678b6a001c2e587010cf2059c0d783f112de053c8aa872d1341059e5228167117d06be49e8a8515d2277a03dc0110012050c3f085b5000e01ec2e586f70e0219a433c8157046e228c6e2824b214a097c12e814f035e22fa0abc5b5000e172c38086790bce27a44778ba1029e45544d0407b802200240a187e10b6a001c52e917100f5050e00480a3018a048c3218156818b004400487e90146031409185b5000e172c37b8669201a08dc0a188a2818b004400487e9014616d40038a5d20fe394409191708147004400485b5000e16a401e85cb0dee1c04334867903721f840518965154603145d3824b214a18c40b5c1af04b903162188d188147004400481b9018a16d401e80070b961c0433c86f70cd21b240b581e50852075405181e9087606c2051c0d3081a0ee4143849f0e9e028a0f2c009002206e43f085b5000e172c37b823703ca3b4a0eac8bf08622a520dcc0c50b6a00f400385cb0dee19a40048443019604c408280a5174e00f42da80070b961bdc33480cb018a110c0988105014a0bc40358655002200240dc40c58b6a00f400385cb0e0219e40088009018a07544b28aa31a56053c8aa8a0483ab1f840f68fa103a907b6003854518622a6c522814f1bd107563f085b5000e172c38086790dee19a47698e5113d205944bf416b8a8a2aca062c5b5007a001c2e587010cf21bdc33480110012032c24580c5174e1d4c551824b014a429412e8105035e39442148130818b0044004803d019616d400385cb0dee19a4062844903aa05ac0f48433174207ae32880a483d316d400385cb0e0219e40f3c99f13bd05ae0048011007a122c2da81e70bd205aa0f3c0070b961bdc7698e5103cb179c4f481651341075606580c50383112468e814790f2051c6bc41b9948a06e44d0416b8b6a001c2e586f70e562aca0abc955087210cc65040c594aa122c8b680b1800e055a03dd07f1ca1015e3b78e50802300242da800700ae01ec2a98011040e029c05b80bf019e14c414382a90162172c37b87010cd21a9433c91cb11de2e1c5b1843b07e60ea2058c207000e241c5f58bc508760fcc41a80b0802301ec02b80090b6a001c0b5803d0b961bdc38086690cf2004437481b1038210ec0628b86838300246a4800900ae00f400386e9201a08dc59b8d5b00f605ac0048057007a004480686e90b52012c6888cef17660f9c20741b1801225ba008c553081a0044277819980ce018c767401181a610348e6819900221e420ccc0d310f21c8a0b5c057001200f4374816b0b6a001c2e586f70cd206640a18ba08333001c0a7902b1af505ae37485b5000e172c37b866911de050e0f581430149045e35282bc80f700242da800700f6172c37b87010cd219e40b5855123962ddc00480570b6a01ec00385cb0dee1a9408b816b0cd215443808679239623bc43881990a7e2e1c5d8832116c62e640d6c3f3011d0666003824502ad05ae0b58009196d05ae3d38009196e01ec003800900ae16d42e586f70df2045c0b5824510e208dc2c586c91a921dcc677416b90e21b244958965127a150c14986e90f59045e08b801b040e05ac3d38cb682d716d400385cb0dee16a40b58ca1086e18c45bb416b848a001c21e8157a01a08da08bc207000e24ac4b2801b0a862a0c47786e90187179c11b407b80ae00242da890717b210f403d8551040e2fac602907f018614fc610832122062f144d98c1b07e638a4310808e8187001c3de8e50817b0f9c043c835018501ee02b8009120e2f6421e8c150a86241c2da80070b5201ec2e540818d921a9424b858f074d01ee37b863116a1015e0658dd300ae002401e85b5000e172c37b80cb0cd23a8c08280a51765015e00485b5000e172c37b86a500ae43e403d8081194231fc1f890f918fe15440478c94810301ec004803d0b6a001c2e586f701961c0433c86690b8e020429f8551144e472c00c8bb0810301ec2a885b5007a001c2e587010cf21bdc33480090102472c5d0408180f6154402b90f9001200f42da80070b961bdc38086790d4a19a421a808107e2472c0478b988103001c040407b801232dc02b90f9001200f42da80070b961bdc36486f9010e34ac66c8543052610e403d40878012021c2a18d48810f) (ReplayFast.packedGroup 6 0x181c4f782491ab6055c4b790f506ee33fc66c8b271a5636bc35191511a2a01445d04039884631b411682010a0e08b40bf80f321ea00e459c8d0f1aa228540b682c71caa3fdc18091951fe900e620b803906ee27ea01cc607045a09b4283817f082e43d4688837706e634c45938ca1058e05b40268ff703c60244173401b928610c46694011834615ba004c01100122cea008c0090036004406384fc80230024025803f003600f42f18007018e01f400880390162417403d40398bc6171c77480a7009a02dc05f80cf03f2028c12985910a6201ec28f828702b214d42438b0b010e2402008c01100fa00f42a780c70012012c2f180071c120aa487490c5017602c401c40bb814e01fc05f8530810f2c2c1f98aea80fb01f4004804b0176031c00d85e3000e028c03d407d8012012c05d80c7007e00f42f180070b5201f40588e51232e43a456d8a351122155c292407d8012012c05d80c7007e00f42f180070f5643a4043407b99ee2c3c1f98aee8097004400d803d0012171c02a84fd0b8e004401e803f00aa006c00480070b5201ec02580b111d21bdc2f185a90b9643a43b58a3515fe237479f832f050e1a5a03dc009007e00442e3803d00aa1524201801b000e0c8488190e9032a178c2e580870dee14e43528af115ea06b456e403f80f6006c00484fd007d01ee03d803f818e006c01e80110bc60024003803f016201f482e818880fb001c0048011007a006c063803f03be01f405e80c50a7628944558a2b14fe1ed42d983830b920a1c37a8f3f0d5a28c4886844d1025031605885e301aa031457040d581621da205ecb011452233c5608adf0b6614ec1f6878880fb02c42f188e301aa221c56988d115e62b841f98336807f178c08d803f014e034405f80cf0146172c2988e510dee0a1c29a86a511b22c2c3cc8b18807f15442f180bb024600fc05e88d115e6091419b8e5107e601f471391e4817b16cc05e403fa12200fa091cb0102ce1cca08dc60902361104053917b0099046e881807d0642178c06a85cb0dee1a94043853902ba2bca043c0a31ca100fe01f808715a503562f18ad116022bc44678adf07da0e92063c12f002103161f98cf6817714d44764073a1f2163201ec009002200f403984fd00f710a43f74073885217b42f880070b5210344ab80d307720a1c39e84f710721a544668e41091e210c588843111a100fe56883e715a500f600d8009000e00f4039803f1666004420185e30012001c2d485371b0e19f432d8e51050e19d4166807b161e237456d90e90fa62bbc4cc914f0a1a06bc8cb407b87ae032c05d8a351332452456d403f800e002400d803f00e701ec0398b0e80f72b6c11e8aca807b002401e8b330bc6001c29b8188807b00f4004803f81460f5c2c4403d8036178c0048007007a00fc67b8e5101aa1fe42d98af305262c0201fc0090286006c004800701a2172c1e886f70d9200fc11e80c705262afa039c9d716660a4c57f403f959e47cc568401b80360046039803f08520044004835f02360a9a039c011001201ec0038009002200fc03980c509d6048c2198a2d132a2632091ca29132a2622062c0070012004401f80730bda17c42f180c5107e13a44ca8892818b034c0e0407380e601ee335822701a6390484f40738852173c03986f701a618f4364883f10720a1c85c40738b9e1bdc36e86c90bda0a9c275847d11ae20e2026c0a71dd23db40fd80cf0ef900fe00880090bc6001c2e3803f06be01342c4807315ca382443085b11ca214ec06240738012001c008803f009a16242f185cf19ee1bfc380853b0d8619e45118a2d024622ac0a7846b0296097a026c35f0a9e178c2e380a7016e032c05f80cf0a62028c14382a915ca173c67b86f70a6a1a941d48ad1160a233c585814f0252440c492403f82d6013400485e3000e01cc03d8537007d06be0e8881b027a0982039c04d0012178c003807282d7013400880090bc6001c11380d31c82427c039ccf70a6e2cca026c0110012001c2c4804d02d6031c0518553141a161c039814395ae08f456340c795a208f4560404d8022089c31e804c8073417472840118012004401c89970c862aba01cc0c7007200243354039800e002400880c70072178c67b85cf0a6614e437b8af10d4a023c57a4039818e004400485c702861c9457281af0162154419087ab114a218401c86de835f16240658a268287001c2e78009028605ae56a823d1589050e00481430145059e5688245119d050e37b86a5018e004400485890aa2050c11e8ac1011e2b0a0a1c0110012162406585c7144e2b3c00c8bc6818f031c00880090bc6001c0a180d3040e238c7288cf70b0e0f840c488b11b2e0a1c0b38add07ea2bda0b3c5e30b52059c46a8a2d163a0cbc34b41678b520fd47178ae28287178c2e3886921f2427c67b85350a720cd457e40c78022002406382070161031e00480cd018e1622008c009002241a480c40c58cc228b2008c5e3001200f4003801119ee19ac00380090022178c01e8cf707c2034c0c48d97050e275a058c8cb1055004600880090147231c56d404d8012231c00390910f0e1f32008c011000e0024065803d0bc633dc3358cf707c243e4763828701a900460038009002208f40268ac1158a2b1c0508abe80f73abc583404d8196111c85c828721f2002400380d107a2)))) (q (q (q (ReplayFast.packedGroup 6 0x366a0f9c7670011015e02b80c38fd62f24116800880af1d9c02b80510a9e002400682a9045a3daa02bc127001101460f98009000e070c52a821d0186015c02841c3843e070c47a40579d922262028c0570bce39442c285b500a2059451a40579596292c2da816500ad030e52a832b12d62ea40618b32843b12ac52a88a913aa26644d2843d0b6a179c0038e5083e7002400686b7045a07c40f98269043a3daa10fc23f0482231210ec5fb0ff508568de8fcc841f3f9c7e181831cd108362898ccc83bf077c4c142098a92144c41341ed87fa365a0f5c2451b61077e6728c2719ca077a05fc0bf019e00a20f4cbdd18460cbc60341e79bfa43420f2ce5d047e1f420efc1cd14c1077611e8245112907662848fb883ab1b9428482d483a7059402841cf9fda05f207cc29301f1070616384ec837f0e4c8e6412d825a29ec29f8ab4832b0654485824116a906e68da8c72836732f421e8972832f16ac3694195848a08f4479412d8a8e150465c405b805e016a00dc01b087604b2062cf451dc101a603480c514c106162d591f0818b01a4062416b847a19f42f986750cde472a0b3c16b02cd05e615a877c82d708fc1218b5482cf292411e8a60828712c425790028177169405d4123974a304c1258b2c818f0bcc1848e94818b091446140bd8f16065c3e2407d88260ecc2fe85da80d3091c121890a80a73a0c17b906c80a316ac24c403999e60fc469e40218a9212a2006c143187e0574126800c802b0fe46e7400d845a075c01c90f508460034305822d04da08b4100800d03b23e0c01080151b66049c028822d03f606e41ac4021845a0804006822d03b200540288f8300720b7416f81d9024e07ec0dc87b6801b0054028822d001a0084100851f1b6601a411681fb0b4606e490280cf00a60312010c051001a01a41168021040101a60338063024e3aec0b5400d845a08040288ec9002a0034010807c801b00340318069024e0d6477486cc80fb147c6d9822d007207ec0bc81f303e206e42c880cf0cf60be40b382db06b227042b08a191c8e0c040634021802a00e416e822d178607ea00ac0150c16203a00acec9002a01f428f8051045a00e410081fb0b4a16640f991df0b2202f41a982f90a3e06143768021143a28641bb91208043426417b8ea0802b00340108127071a3ba429082bf002901f6116812303f600e42e084d30b46182c136826b0ae201f2091c051045a07ec26981230a4103161ab85fb0aa60314136416b824e154c6fc4051884600e487a8050817b074c1ef405180a20704764851f045a07ec0bc82350b4605ac12884a7032a03543e180bc80a308b410081bf1d9208b401c81fb00a2447c0e791ce80a300e411681fb037e3b24067805105ba473c3608f6d024d01460d98039045a07042e081bf03f616942bf80cf23f207c424084d700a212848ce90830abd01460fd85a509023dac2fd805104d506fe0e0822d0a4205ac0bcc1fb030a07c40bc41b3845a06fc1004195990606cc4dd89c7137e0fc40ca41bf838206fc28f822d03f616942cc91df05f605ac6ff85fb04d905ae0b58352837f070411680cf03f607c40ea867b00ce018c0df812683ab07ec2d185a50072170416e8267042a01462e08a0f00a2074e07483d4839f0b7426941c18c1608b40ae826a837b0f640fd41b981aa1f0a0dbc13902760ccc88e833e8363156c11941af83fe168c76141ad88a60772058c0b1142d06564e389c313722714255888a80a3170402883de8313009415f4187854a0ada0b5c16b06e20ddc4e8416b93fa0dcc4e64167805a271a01ccc3f00710576211825880733b2401c414b8a923c12060c5a5072203040ff412f9caa0bdc7fb4015802a0d4a080c1011cde392c0c38fc682033fbc72d8fb6807308b4097822d084607ec0f980e3020208b410084230072182c0ae4129a0963cb41048ffc80f719641004039845a04bc01c822d025100e611684230072052c20d403980f600e20aec25913dd055e26387be80f701ec0a1c22d025d048e1168201019e07ec0f888c1024501ee11688c100f6050c0a5c60d0ff5050e11685c7083604a2097c8c104020104030809d04b2398a094c8c10d8d048e3c9804d0546049c33d411b8b5a074a06fcc5d1c9a318200ac01501bd03560248200818f3a6473385291d4103162aa8f7906b102f673c8e7f05ee417a05dc5a3050902c64e9832f13e5028e0b281b680f7028c05880c718e602c403d80d519e901ee116863f016202ec05e8ded043a250467a89731a26080405b80cf00f6031205eccf5017a03561f28d12818f028c0588c73014602ec1f080b1017a25cc1f080b1045a18fc10080b7019e03cc0eb821d128233d403d80c506e6323a03dd1f9045a3db42a8807a818b0e0c29a85e30eb61bca05eccf512e610ec05e887f1a9d02f61c18d128177357c058c22d0c1a105c3f940a3810e31cc69f83771abd021e211882e80fb430410a404f845a013c3dd407ba1de4672028ca0f0429012e031806906b100fe2d587d2807b418480084b320d500e676490f50c0e08b401c8ef121921eec2cc81fd01e603a41368d5b18da00f412881e301220b9c73c8a06807b08b401c8ef1007a13fc26d403d845a00e486484171de243d401e4039845e00e4636403d82ae0ddc67f8cd91a6208346954039884600e41168201082e) (ReplayFast.packedGroup 6 0xa3477c400381323b040018ff5069600cc7fd8f8708d2010c37086fb0c6d000e0018ff7013a3fa415a80430122370413b831305c60b8412783cf1ffe13242b5857b18e1000e04c8ec100663fec15a80351fea09947c380991d8200cc7fd80430e061a7434d86870c66207477c803b00060b2402dc3c101ca3c6a01dc0991d8204847c340359f0e0264760834b0e061a7434386811eb200ec78d80e51df100ce15a809f1fee016c760811f00663fd41a58f87013a3fa402180352002072426240358696010c34c918108be0eec1bc83dd05d900ce02d8ec1056a099408f831d013a3fa402d8ec100863ebc01a86370d221314019900083931a6c3198294823f016c04f8ff7056a3e1c7608e5507c2010c6df8273057e18d434e811f1fea07241bc8265868a0d240afd1e91ff1048640e82a500e1047e8f386270cfe1894896802b06961c4c6b082ed103a0dec138811f02421504132405b813e3fdc04c809b00b60ad404f8ff702ae3fd402186250c5e1a440af837b06fe0d1415e42bf87960a9a15ec45f225a010c0488f231ff2428c1dd827482bf44b415a809f0132055c7fa809b1fd239547fb8dc10aca15a42b590011ffe0c6c37684ad097637bc1d58dad1ff1055e04d8fe9013239547fb804300620b2c02c84ad0c4a18bc34881570aca15a4376900082af44b417683bb00860d1c1bf8ff908be1ae209cc1391ea5027e15a8043012237043ac83c91fea055c7ff809f1d82026404d8e5505f63fa4182856b0c5a057c3448ff904fe12b428184951f5d027e15a87590792027c7f4809d1caa0af47fa834b056a010c1bc81c988be428a04fc2b500d6370404881571ffe0f2402181c90ad60afc18b809e857f37643df8c71099615ea0abc3c9062a055c6ec42bd8d3a09ce021827280b739545d5805b1f5d0ade021837f1cbe13042b290011ffe130c35d40439f0e0acc0218ffb05e63fdc17e8ff505d63e1c37182a6854b0a3c77c404380860a947ff82ff1fea1d6415acf87056704fc7fe42ab868a0d2419d8ff8854b010c04882a50986158a152c043012240041528ffd05563fd418783cd02923c6a155c2a51ffa0c0472a809d01323fa47608f870ad20d2c14a846506f90a9602187591fea0c041528e5485533e1c153c13b1e35010e152812e806702747f48f8701323b0401986370d22010c1518ffd0d32283c22f91a2854b3e1c09d80ed1e350a8e09f8f86808702441a283491e463fe2019c043052a0d141a48ff904f200cc15d83ad1df10a5640e80f31df100ce0198fae851f044408a828d81563d4a137c2312065081630188248377384c24b41b78b76175a0c0c3e5106d04261848f4e80f3166c76181b7227204d42cf859b0b2616742a8828505520ae4895836700f208140e34079a27213340338079037617840c081090c2e124c0a286128213155c2b4857d13e204244d141b78b36314c09a8551038a376c1378597036e0d0a145c43f20150a266eb90be850b12a42fb85a684fb412c82283bd209107d65d58a1e83df0bac00681ef04a6451c029c053061207d2139c62923cd09b66688c99051a316a042c0851d2509ae006825284971024125407d81a6097c03e42698c0a3402133c2310415098e118874683cb16ec0f242618b7605be285816e84bf169487f42518a9212a42cb857c8487090c78f424f879e12f211cc5370b56361c32d82870d7a08e20ecc1d900190936270847b0971092e2de85dc843b130c6f94211a1f21f546b641f787a602b2042ccad010907d61798e808313003c0c4417386da05ca05ec0bd1101036688585c503de0e3c75980d9222a03820f2c5070bb1045e08b826881c316842cd84830b8a16e40708028822f05ec08b41d38aa23c120aec15d09a9045e2e2811682ef40ec22e41518ec205dc28482d9229e38841ca8268804f15244268151004e05ea0e1c47f042106e61729195094505761c781f50e61045e0fb8d9c81f316ac21c80f8822732f41498cf4821706e46ac40cd8226193203bc447019a01da068c009187e00e2050c54503a500e601c8008810341c425a90068073001c028800d0072161c2da80d10e0a13f458781530cd6173c37b86a502160e8a01ccec9014200e42f785f10b961bdc35285ab010205743188b9d022e2e2a0aec6a51286256408bce2b021702dc6cf40398b961bdc050810b007240340ae40398b5614f46798039167a349408b8bb48217092c050810b0b0a160c2da8a35165a23740f289990a8a10dc0e9410b9d92070c085415d9ca23c0c4a1875719bd042e0508f090b961bdc2e385ab201a39447838a890a4628d45258117152d02860288153001901463b38009000e30fc76480508103258c3188ba480a30144126815d1e4a108c02b8d9f016e08740408aff194e32ec4988b7b0b6a0fc46ea87888103150c08580a1052600e43358a0101021bdc6aa424d82ba3c942118057166625a46a68d2f19ce16d46ea83f10f122ea2028c051049708b43f8421d843a16d4587415d82ba0932124c22d0c7d01462118050821702841e285b5165901460938d9f01960142070c0e10215078e39081e2848f46547ec836e847f142488f423b89a21d7c163861c846f3f347f98181206508d60068008843f053c56d41f3817e07fa02bc05703e60034116871c843b22645c58c851286279467985e70482)) (q (ReplayFast.packedGroup 6 0x540009181092501268c08490802b000400a81ad00bd0056033800100aa182402984530a92440c745911900ae01ac3048015008646ec0d291190092009c50f8779041d01ae2898609013a094403084030082168c267881680cf18242a4857d2206114c2b1405588a61524304833900aa02cc062405588a6025a000cee900aa000400685490c1244dc88180670af900062a48513052e00040cd806680ab024c22e405380a6155c2a486090afa155c04c800d0ea1014e2ab80430a921824054857900a601ac02a850502fe0364013405580aa010c03584530672155c02b80b51d12026400c80530c1215242bc85051ab235fc04783c907a61c5440b84a8811f000c25a8f9320b207a41db8ed106920534497406b8aae18242a485790a0a02646ec805300ae02a47448d5918e6344c1638473087e11b467a83e520b5014e2ab8057015202d474486090a9215e42828d59013211340218d0318e606cc029806b1a26023c2368472811f356463982c708f210fc67a818107ca3614357826d0d4a023a029c609002a18242a485790132014c0788e0304a1014e11182570806141402986eb01ce07bc0ff40538806088c021881701f6033c0fc8735228e0a0c02940b58aae02be04c800c8153155c04c8159001a095204cc5490a260a5a02ac6090aae15242be40439026010c11880988087015440984410a92182488186011b6e16742cd859f00f20a141b28042813f16540b4409b85ce0d041b7824705ca12a2038c0c7212501ae2db8d1280cf024c2b1406580ae31ca02fc2090019016e21f840d1b2501364b38e7480931444200404583063baa021c54b06ba03fc04d91b8807b30ac69f814f12e500ee2d58683024a1aac3eb403782da000a01ac5bf224900ce0e78002805f15640e8856c803f007c106829f00ae088442784850b46223c0f9401f8442015c50f801f0002475200fc02f0442007a017c001005e156c019402f805e00040f090830aba1c5c1194033806600d4750818d1fbd00d60c9818f1c9d00ce8208e7303223f2a017c221000242ac761848102f6015c50f8807036100061108057006600bc03380631dc6000403180671dbe06ac3c5402f805e00d4157829f01e21c8a01ac02f01e21dd2017c02f0f36129a017c22100ae00d43b08d59000600cc189855b005d00d602f8407006a0c4c01b81510c8100de02f80352026045c0be4035894e08fc24280e102f900ce106884f06260abc18e85a30fee00cc41e870c8067083418e884f06261fdc2a480570442019c0318001038a1e2c0758ed4805708b4015402f833a00f2015c025003a008c33d401f80ae201a008c50b0409000e10080031fea004478d80e50065004600881410519000e01a8ff7009a3fec008800305e6007c34e8629006e3fe40158ec123ce00bc72a402b86a2011200fc0351fee010c0268ffb05e6007c22f802f1caa00ac01d83791d823fe41a291e70c561a1402883f7077a0cf47fe4043809a3fec1798011000609e47fc80370d3a00ec72a806d05363e1c6b680e90e0500ee00f845f005603a41bc4037809a3fec1798011003e117c343862904ea016c72a91e700e23b0201ac037006a395201bc0371d820aac0268ffb0612479c3178691003e117c1bc4037809a3fec01a8e550612037c01540358092000c1898060805700440018045009a3fec00f845f061200aa019ce550022007c22f803522ee460c8d340118022010c760402b868a0de2008c11100223fd40178e551f0e00cc7a98065005604bc13b84f4805700ac159403380d6007c2218132805f02f47c3401180223fec07981110e263952008c03b00663c6c08880111fee0bbc1a580370e2200ba008cf8700ca00cc78d80a91b8204fc09e8ffd1fe60f4c1b481f7015e086c064913f050202d4008401f809a3fec04f801e81d30d24760401f9f0e007c05ec0e5054d007e7c382a31ffa02f47fa801f05d6395406580711d820a3c0154071800601141a280df06f100ae01591e70c4e18cc03881a1068a057a06fc69d0c52461c7d740bd856a3e1c143804d003e04ec78d80e506460da486b405986d2115201ac003068a01141a58ec0803f0134069801f19ba3fea00fc05908ae171c7fd801f1fea0eec17e80351caa45dc315868507ee027e2348f8680b3171c0018ffd013e016432c8e5480b33fec7fe83bb003e3fd401883031f0e118c34f8058813f3fec00f8ff5013e395418180de813f007c7fa80e51e360efc17e8c54803f01347fd801f1fee0bcc7c3846918c102662a485111d12180c1b681e51d15013607482a8808704ac01dc1391f0d007e069801f009200ea00fc04904ee0aec366801f00ce007404980011e923f841708fff0a0e00340268765001202f201dc2770d9500d60018658805f039472a4003805e000c0198f1b042e0962019c13b1f0d00be7c3813d1fe5000e04c80351d8200ec7fa804700663fec0018e551f0e11a404d8fe9056a010c6e0802f00b2062c31785650ad215ac34890011ffe0de4376834504f612ea017c0031caa00bc7d74099a3020ad201dc0331ff6000c72a80351d823e1c234809b1fd20ad40ab91770c5e1a4415b40359f0e000c72a802b056a010c02c86270c6600d47fa8265024100d60018e550056010c02c86270c660d2c370881d0549000e04c8ec11f0e000c088811d022a) (ReplayFast.packedGroup 6 0x339c1f885cf0dfe1b0c37b86730d4a01c44b4801b1c5602dc04e87a51a120024203822d001e3e5408686a0807f000401f4037840600dc6ac407381a6011c0df400580460012038c7670469014e129805309a2048c30e844f1ef9019e1b9802c80cb0a44016405f81a63902024c0f30eba0462016c05f005a01243028231082e176c2dd8c6880931d9c0068bcb00ce00b42dd816f00ca012463385ab13922bbc63881d10a7a441c5b4404980ce01241b1802c80d7406c33c80c480cb019476e406798d2017e256876713922bbc0b68767019e00b2024c9c9009200b42fb85ff058631c4006805f03a22f2a02fc0490aa200343b3875f18ce16ac2a9853300be30f45b490bf085e006a02fc00d17950126024800d179629ac63689c900be319c5b4802d069a09846344065805200b2024c00d0091017e00685ff0bee00b481e804983c202a43b3800d005a1d7c033402d80ca31cc3b3802c80330064024404f943e05946a74049a15606bc2528483017d00860108511009d0086288860300921524010807110dd014e0428d0d00a602e2024c5110a92180c2c040218c06006404f8ec3003300642a8802100be07140b08049014e03d40fd404980be1544010814b0a0a00640e3859702b6012409a85130a2201cc00080570ece451c1298cdd1f363f5c7419005030602d202fc0211109012600c8551088a0ac41b040218ece144c3ae801900d6154402485770ffa0082024c50502fe1444039800900320004289804903ea03d405340498012390c66e8101143d00663b38207237600642bb81a71b71006600085110a26006410391bb004201240ed8d6d10ca112c17440498aa200840398511012e141402b8513003200040bf8257228e287c3c6805f1f6201247f5405f9ab2017c0b68ad9029e236a010c0210906074c77480bf0f8101ce00685130f01014e0a180808093063472b403f8162003201accf51a7e25cc0478bb6805737d4365400f801e00aa017c1e50bf60d8a013c6031d39006e0138d27021e27d459080271a4e006c62e823110120322013c0571a36171c066401b804e346c00d80cc804f006c02b8d268037006c2dd816f005e105c013402f803616ec017823104d100be00d863b004f34941bb8d16803700bc01382eb0a36006c01a8b208037346c1148c090036098c6694027805e346c68f89f5004e180c01a8b2106b61f8c3388edd19f2334c2db82c7009236ba01ac9f51a3e05b410180ce805f347c4fa82eb005e349430185490a22067c10c817f164233e40dc81c0805f27d468f83771a2e105c1ad822f164230240178d22804f009c69383f307ea0fb46698d1712ae33e2013c3e1045e30240138d1b0036334c014c2311b49009e0138cd307de0f9468b826719f1009e4fa83e1045e30240148b2100a633e41f48d170c0a000403980271a4a256468f81d1048a1c2c5ce402987c221441ad85bf045600d468b85db07de0fa42fa85fd19a6057467c401b93ea033402a80a112b2091400d85ab0052349c0878b21201a348c130847d0a6e347c33e84e101f21b5401f8c9b096e31742ab887c819f08c4019401b819a0e6400d83c31db9028605080cd8072349a050d00d1a4a27d4279853d0732348c0508959003609146a0803f0dce31747d285590462202468f40a19a4a27d42798d2308fa0744066853d04b602842f88b9d01462a5c0dd86d10cf245a40878212814334944fa84f31a4611f406680cf0472028454b40cf847a2e72066cd2513ea074477e853d0b56043c59091071739032601b8d1e818f34a44fb816d164500ee120803a80f3181420b807880a716f402940c58b5621d2031c1a5008f07c40ff40398ece0342014c7670071007606983fd01060e3c1d98d970bfe1b648ce80d321f20b3c03180830e920e3c70083fd03da031400e86d9008e436401482771c1e0d4c28e8306818b08440f640bd94120612041c38f0ca621ac14e838f109217fc1d780830c3d02d64da88a7029e27fa00fc509003d02ce1cb8974803b00748f0404980921aa2058c1e3049102be0698ec90f4a0022049c093034605ca054c9c918e2073489e401d804600741508188813b03346c6402f8a6a139c0174015802a1b3a04dc9b1029e2282044c1e70111026621690ec812f0c7c15c408f885a046a03ec409209101e611887f280e3141c788406b8bea01e2033c25304dd017e69a8b2a806f073c01b405584622f22029c23100f90126148885e8087145411040278a0e06da000c05700010056288897c8003014c28880270a0a0054000846f0215009e0008053004e11c40218505009200542a484030135012600a8053000211bc10e40278002010c2b2845f004e0124033908b1fb2017c8404049804e010c2a4804906823a32013c0010092009c0338e90804f010c029851100ae02c402a8505004e0004033900f03063f72033c13f028a05247a3911d1e2d017e8bb83010e1d0156000843f1b8d014e00a8053081a010c4414053800211c2024c00108e203cc07b8200802b11dc000c015000214142898dd90092014c22680432302398402b8d591a26015421f846d1992017c163909300e20bf4036908480ab0054730805502e2182412a8159211d017e6ac8c6b1876070c62d40498a22000600a80010a921824024405580aa00542a4860902ee39842be4055815e))) (q (q (ReplayFast.packedGroup 6 0x1246cc4009840200041258dd1001a1d9c072804101e6018431c90c70122428c35d81cf05ce014c00d40078bbe13847b740058462000600080bd000a029c07f8543001201c401c80970202001c07a85ab01a20284000801d013e199c35a91db00350026000801701fe04ac00080390036001405f803501fe007c86880a1001e0a1c11e8d86800b000400e80090036049422b805f000a001c3b380d310f2011c00c825320de186481a907520f6003c29481a72059002600480150016154c003800100be111400e8037033221ec03f80728013001c0044037800a006417c852120e1005602d80008017002c00380690202000402f80ff01a60a2c143800f00b60052005c00b006e006c00c8001003a049422b800701ae1d9c031825301b240b201bc63d000100263b38252800b00140048001003e035c75a8447008e030420e801f0002001c00c876704a6434403b806d01ae3ad402380c122fa0b140908e7501de00dc09d8e1a8073007c005c73d00010016000801f01ae06a475a8039028e00042b980d71d6a111c0058d77026e022403a8005222d00e600b8000806b001c057401f814200643b3808500e2001c07a80ff0b560314080810f020e006a00cc0070215005617c8d86800f3b24000c0b5002a001c27380fb000213cc07f8035003200e2003c015006a0004006803b000e007c70480a7007e0dd404b40078032021405a8007000100ee01a80ff016a005400481cd0142028c0074039801a049c0ea86b6806b02d40008423002a000401c81d901fe13cc01a8081014e03dc21c8081000203241168c3f01a2028401d8070807302c40004035810600e406480a100e202040688241007a00d400d403d8002028401c807104820344080800d01920cb40a980970cce1ad400d80cd01020004050800d0192023c8ed80b7013e08b401582d303fa0a6c05d4039987e000200ac0a9002a000421180928033108c0004015845a000600080a9010200540388019015d00d608380c28033091406480d10c1e19d43b380df22d202d200ac7eb014202bc042801500323b7411e80df0002032c7518105014a19a433a825d00ae10e401c811100a1006612980df000204cc06480a70032032c06480350b5a15d401c8a2700cd00d611e8651021d005612980df0002032400a83d7003303a40f08288802b036c0404001814200543f580150036000400c857501fe03d406880c902021a0c355808100e20e140838763026a00d404c86f3065a0a1c07b83e10369005600d8001003215d406480df002a040407a8085025a01c200ac001003215d401e80af1dba032400a80d1047a199c8a880cb026204140528084807b094c0ac81548033153400c4001815e03ac01e80010aea002405a804f0396020406880c901b60364858403d8012034405780eb1dba032404080b50b5a19f4121867522aa039c01e40db885a006a00cc0cd0031032606480c501fd0326299800f0a7603240668019001103260548535001d02c60428007845a001a041c5ad010100de71981211f31007604180290e92003406f80d10052036c07f8083001a16ac87c822712ae040407a80dd003a03e401b85f3017219e40588cbf0191037606d8029003a038205ec0d30179036e0698029017b03340c340938c161fea041c3b501a60e3c1fd80831d5a1d2406d80930a1a0372041c02907f6441404180bd1d9201a205ec029010604bc01483fb220a040407f80fb08f6017c04180e1017a0a6400d82870bca065a05ec3fb220a00a407f80fb08f6017c04180e1071e3b2405e82870ca502f624e86d10cf202d400480af007a4552049c0d301260fec00d85e500520e3c8be81011b2e0a1c458808300be03c47648069017a033406e40bd81fe02f407d40dd87f636442fc8d97055a1d241c782d916ca3ab2049c3fb1b2217e4014838f1b2e0ab44588e010e920c4428c8e0f100a170406e84590afe024a09ac5ad018504ce00a81330a8604d407f41338892029a00ac4290036111c05080af002a179404080b5001216b40738242802b0054073c7eb01bd0056099801b0bca111c21480150102039c6ee40158852006c2f28447002a15d42ff87eb02d6021209ac5470a7e002400a80a88267028411e80ae818b14dc00740c3885a109a02bc0c3018a074402b412f809e0022096c107021d04ae08d80b4824b025c227809e817f10ac21780be805b0c34016412185ee00b208fc30100590476185802c823713e4016411986ee00b208bc309005904561f4802c82270fbc0164111847a1c6a087c5e710ad042e3b380de820301c4218801a81730dc40164037818a02fc0f580b8800f001c01b40ff800e353a027c007009d00d60038034807b001c01e40fb800e356207cc0071c4903de003811281eb001c0ca4069800e01a2078c007025903ae003816681d3001c0ef40e7800e36aa070c007154d037e003914681b3001c3bc40d1800e4392066c007111d03260038c10818b001c5ee40c3800e32e205fc007194902e6003892e816b001c50f40b1800e2a7a057c007185502a60038d5e814f001c65e40a1800e2eda04fc0071a25025e0038d3e810b001c59f4081800e33d2038c00712e5015e00389d280a3001c4f14039800e33c2007c0071ab9002655c800780ae1d9c0618007001208d40a98050800f02bc00380391a5e) (ReplayFast.packedGroup 5 0x95c8ee4021800210640008007001608bc12b81631a09007e000822f04ad006620c8000802f04848224013800a047c73a400f84a600260438000800f000404387670002001c0178001001e002400380211ede18740098d8103c237ec0158f6d019e09dc02240139ede003c0e78baa801f000401484df000e00847b7800b0246001438e8e530a2a003c20c81e109a2073c1f1800300de4192007c00103ca17ec7134009800e003c7b6871d03f63ba40bc8008801f000400380211ede07842e1800f1cd5002600080070042007a003c001005200047b785df000e046c26f8065003213440058123022a3b7484b86a90d621d3c2e186a50d7e1a8c35a800503ae004c82b90550ba6005c2a990bd0012366200bc001002e18740088007003f002c09180b9023232ea004c1150016012c015801b004a0434004401380023dbc2ef80070236137c032801909a2002c09181151dba425c35486b10e9e170c6fa86a50d7e1a8c35a80170c3a16ec00281d700261b34378855309a6007c6cc8d63003604540058009813a002200fc001019642f42e981028033000400385df0016048c00e84df0226019400c840920aa0354366812120b500660008007003a137c0058123022600142048e7a802f000400384ad002e146c30187df0002001c2ef8f6f001600a426885b702460454256823b08f6046c76e84df00ca0e0c1d086a90d621a34359849b005a060c126401780023dbc2ef8007023600a412584df0476019482f919520ad001e00085df1ede002c09180070a1e145c30e801709a2007476e803302da00645658adb167a179c11e846900d50066000850f0c3a3dbc019816d044a073c2028517003237ec04a82d300550066000850f0c3a3dbc019816d080a145c81b8adb03a22cf200bc0010016048c01484df07c61064003850f0c3a3dbc5e480cf1b3205b410f8f94800f000434984d10016048c00380290832137c1f19064800f000400388090c3900560ba8a12801f0734758400b80f20002004c457001a1d9c26f8d9909a2048c0898425089e3da435281070d7e11ac5ab4005800a000402a807b000200a43ae800d011a2fbc02e80090812022c00a800b001e03940de400f8002102410585bd0ece097c0fe857f07aa1b0416e800e802b000410590d8801f1d9c0068253024636d48a180028013024422e8767001a094c00480e5015635aa005c767001a094c7ce84df1b32044c43684651f290026004805d011a1d9c07e80e300462d82004c001001a2fbc00485d101e6105c85181fd01e61d9c076875d001a094c2d28d630afe002c6da800f025205147b2400f8ece2372005c00d0ece)) (q (ReplayFast.packedGroup 4 0xc00a80070016378c6f2800502fe0034014800908322f2476e877f002208dc2ea8214802327e450e89b103ba280c04d86d6801b00040138002800b00044048003a1d6000400d8019002209ac00380051cea003400180132086007402691930e32005a009c26b000e004a00ec0010022287400380051cea003408b811d024241248269045043a0c3c8c98d94803700041358007000a006c73a40198002001c13580051cea0064822801d0037045c03e401984d6001c00281211ce9005600384ad003200141358e75002a006c00ed195023e410a00ac01904d60014256817f000e0074827801f042a005200fc7f50001007600084ad00360dac3fa85608037001c00280171ce9006600084ad02fe000c003800b003243d4325801b04ae1bb48ee82d708b1006e000801921ea094c00084ad0032006c2028693008600740bf8003000e002c82491dd20960b5c18c87151cea410c018846119be031c14982150211006e00088590bea192c20290f50b7a001c2b0825705ae412c70580b3028a445c7b24019800212b40038021003208bc75e801b0ac2095c1b6836b04f9006e00c800b0046016400084ad0032008c13f822f000e007c05682571eca411c825841f0035007e0108019000e007c8248f29077e412a011c001045e12b40bf8003000e) (ReplayFast.packedGroup 0 0x208c4460800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27364 : (runProg 6 (evenMask 217) (s27364,get4 s27364 0) p27364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h15 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s27364 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4508,(R Z7596 u28 28),(R u1 Z6 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2274,(R Z5626 u109 109),Z2274,Z2274⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6644,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z293,(R Z4716 u117 117),Z7800,Z293⟩,⟨(R u65 Z1700 65),Z5270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z5714,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z6849,Z3635,Z3635⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4984,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u40 Z1831 40),Z5464,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2686,Z5799,Z2686,Z2686⟩,⟨Z3864,Z7143,Z3864,Z3864⟩⟩,⟨⟨Z971,(R Z5070 u84 84),Z971,Z971⟩,⟨Z2083,(R Z5544 u93 93),Z2083,Z2083⟩,⟨(R Z2930 u104 104),Z6136,(R Z2930 u104 104),(R Z2930 u104 104)⟩,⟨(R Z4224 u109 109),(R (R Z7400 u80 80) u82 82),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4566,Z7634,(R u65 Z30 65)⟩,⟨(R u90 Z1421 90),(R Z5208 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2316,(R Z5647 u117 117),Z2316,Z2316⟩,⟨Z3337,Z6760,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R Z4916 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1743,(R (R Z5297 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2598,(R Z5734 u117 117),Z2598,Z2598⟩,⟨Z3706,Z6883,Z3706,Z3706⟩⟩,⟨⟨Z667,Z5002,Z667,Z667⟩,⟨(R Z1865 u104 104),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2718 u84 84),(R (R Z5832 u109 109) u117 117),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z4080,Z7227,Z4080,Z4080⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2157,(R (R Z5568 u93 93) u117 117),Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R Z6256 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4348,(R Z7461 u80 80),Z4348,Z4348⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4620 u63 63) u127 127),Z7732,(R u65 Z63 65)⟩,⟨(R u62 Z1510 62),(R Z5229 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2388 126),(R Z5664 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,(R Z6792 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z470 76),Z4934,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1763,(R Z5421 u93 93),Z1763,Z1763⟩,⟨Z2644,Z5755,Z2644,Z2644⟩,⟨Z3760,(R Z6961 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5019,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5509 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2787 62),Z5854,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z4122 u84 84),(R Z7295 u80 80),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z5132 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2198,Z5591,Z2198,Z2198⟩,⟨(R u121 Z3058 121),(R Z6412 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4410 u93 93),(R Z7510 u82 82),(R Z4410 u93 93),(R Z4410 u93 93)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4670 u63 63) u127 127),(R Z7753 u28 28),(R Z190 u84 84)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5245,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u40 Z2459 40),(R (R Z5692 u63 63) u127 127),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3574,Z6818,Z3574,Z3574⟩⟩,⟨⟨Z535,(R Z4967 u93 93),Z535,Z535⟩,⟨Z1813,Z5445,Z1813,Z1813⟩,⟨Z2670,(R Z5775 u117 117),Z2670,Z2670⟩,⟨Z3806,Z7050,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z854 65),Z5039,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1976 u104 104),(R Z5526 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z5890,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4168 u84 84),Z7337,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨(R (R Z1230 u84 84) u87 87),(R Z5154 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2242,Z5608,Z2242,Z2242⟩,⟨Z3124,Z6528,Z3124,Z3124⟩,⟨Z4462,(R Z7568 u28 28),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4528,Z7604,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1358,(R Z5181 u84 84),Z1358,Z1358⟩,⟨(R u76 Z2278 76),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3304 126),(R Z6733 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z297,(R (R Z4726 u63 63) u127 127),Z7817,Z297⟩,⟨Z1718,(R (R Z5276 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u121 Z2548 121),Z5718,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z6860,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z615 15),Z4988,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u40 Z1836 40),Z5468,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2695,(R (R Z5806 u63 63) u127 127),Z2695,Z2695⟩,⟨Z3874,Z7175,Z3874,Z3874⟩⟩,⟨⟨Z977,(R Z5092 u84 84),Z977,Z977⟩,⟨(R u57 Z2095 57),(R Z5548 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z6188,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4244,(R Z7416 u80 80),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4580,(R Z7650 u28 28),(R u65 Z34 65)⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨Z2348,(R (R Z5651 u63 63) u127 127),Z2348,Z2348⟩,⟨Z3353,Z6772,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1750,(R (R Z5302 u63 63) u127 127),Z1750,Z1750⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z5739 u117 117),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3712,Z6920,Z3712,Z3712⟩⟩,⟨⟨Z678,Z5006,Z678,Z678⟩,⟨(R Z1869 u104 104),Z5491,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2735,Z5838,Z2735,Z2735⟩,⟨(R Z4090 u109 109),(R Z7248 u28 28),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩,⟨⟨Z1076,(R Z5117 u84 84),Z1076,Z1076⟩,⟨Z2162,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6272,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4364,(R Z7483 u80 80),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4636 u109 109) u117 117),(R Z7737 u28 28),(R u65 Z70 65)⟩,⟨Z1553,(R Z5233 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z5670,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,(R Z6799 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z477 76),Z4953,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5428 u93 93),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2651,Z5759,Z2651,Z2651⟩,⟨Z3776,Z6976,Z3776,Z3776⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5023,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u40 Z1928 40),(R (R Z5513 u93 93) u109 109),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2809 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7301 u80 80),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨Z1182,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1182,Z1182⟩,⟨Z2220,Z5596,Z2220,Z2220⟩,⟨(R Z3092 u64 64),Z6440,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7520 u82 82),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4682,(R Z7766 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1654 u94 94),(R Z5254 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u40 Z2472 40),(R (R Z5701 u63 63) u127 127),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3591,Z6828,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4971 u93 93) u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1817,(R Z5450 u117 117),Z1817,Z1817⟩,⟨Z2674,Z5780,Z2674,Z2674⟩,⟨Z3829,Z7062,Z3829,Z3829⟩⟩,⟨⟨Z887,(R (R Z5046 u63 63) u127 127),Z887,Z887⟩,⟨(R u71 Z2021 71),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u40 Z2888 40),(R Z5972 u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R Z4178 u84 84),(R Z7359 u28 28),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩,⟨⟨Z1235,(R Z5160 u84 84),Z1235,Z1235⟩,⟨Z2247,Z5612,Z2247,Z2247⟩,⟨(R u62 Z3181 62),(R Z6544 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4472,(R Z7578 u28 28),Z4472,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4542,Z7616,(R u65 Z22 65)⟩,⟨Z1372,(R Z5185 u84 84),Z1372,Z1372⟩,⟨(R u76 Z2283 76),Z5636,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3318,(R Z6749 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z322 71),(R Z4904 u84 84),Z7828,(R u71 Z322 71)⟩,⟨Z1726,Z5282,Z1726,Z1726⟩,⟨Z2566,(R Z5725 u109 109),Z2566,Z2566⟩,⟨Z3663,Z6866,Z3663,Z3663⟩⟩,⟨⟨Z652,Z4992,Z652,Z652⟩,⟨Z1847,(R Z5473 u109 109),Z1847,Z1847⟩,⟨Z2703,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2703,Z2703⟩,⟨Z3878,Z7185,Z3878,Z3878⟩⟩,⟨⟨Z986,(R Z5097 u84 84),Z986,Z986⟩,⟨(R u121 Z2117 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z6224,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4320,(R (R Z7444 u28 28) u80 80),Z4320,Z4320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4594,Z7672,(R u1 Z39 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5217,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2358 62),(R Z5655 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,(R (R Z6783 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),Z4925,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,(R Z5307 u117 117),Z1755,Z1755⟩,⟨Z2620,(R Z5743 u117 117),Z2620,Z2620⟩,⟨Z3729,Z6926,Z3729,Z3729⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5011 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1888,Z5496,Z1888,Z1888⟩,⟨Z2744,(R Z5843 u117 117),Z2744,Z2744⟩,⟨Z4098,Z7258,Z4098,Z4098⟩⟩,⟨⟨Z1082,(R Z5122 u84 84),Z1082,Z1082⟩,⟨(R Z2183 u122 122),(R (R Z5581 u93 93) u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3020 57),(R Z6304 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4380 u93 93),(R Z7492 u82 82),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5237,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u15 Z2408 15),(R Z5676 u117 117),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3521,Z6806,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z481 76),Z4957,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1792,Z5433,Z1792,Z1792⟩,⟨Z2662,(R Z5766 u109 109),Z2662,Z2662⟩,⟨Z3783,(R Z6994 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5029 u109 109),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1957,(R (R Z5517 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u126 Z2816 126),(R Z5863 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4144 u84 84),(R Z7316 u82 82),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩,⟨⟨Z1200,(R Z5145 u84 84),Z1200,Z1200⟩,⟨Z2232,(R Z5600 u109 109),Z2232,Z2232⟩,⟨Z3105,Z6460,Z3105,Z3105⟩,⟨Z4434,(R (R Z7528 u28 28) u82 82),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4692 u63 63) u127 127),Z7780,(R (R Z269 u5 5) u8 8)⟩,⟨(R u1 Z1663 1),Z5261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z5706 u63 63) u127 127),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3613,Z6837,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z586 76),(R Z4976 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨Z2678,Z5786,Z2678,Z2678⟩,⟨Z3840,(R (R Z7072 u28 28) u80 80),Z3840,Z3840⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5055 u63 63) u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u40 Z2041 40),(R Z5535 u93 93),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2911,(R Z5992 u28 28),Z2911,Z2911⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),Z7367,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5169 u84 84) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2254,(R (R Z5616 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u62 Z3193 62),(R Z6568 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩,⟨Z4486,Z7586,Z4486,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4556,Z7630,(R u65 Z26 65)⟩,⟨Z1384,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2288 76),(R (R Z5642 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3326,(R Z6754 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R Z4910 u84 84),Z7832,(R u71 Z361 71)⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨Z2582,(R Z5730 u109 109),Z2582,Z2582⟩,⟨Z3689,Z6872,Z3689,Z3689⟩⟩,⟨⟨Z657,Z4996,Z657,Z657⟩,⟨Z1854,Z5478,Z1854,Z1854⟩,⟨(R Z2714 u84 84),(R (R Z5824 u109 109) u117 117),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z4064,(R Z7208 u82 82),Z4064,Z4064⟩⟩,⟨⟨Z1041,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1041,Z1041⟩,⟨Z2136,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6244,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4334,(R Z7454 u80 80),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4608 u117 117),(R Z7695 u28 28),(R u1 Z43 1)⟩,⟨Z1470,(R Z5224 u93 93),Z1470,Z1470⟩,⟨(R u62 Z2365 62),Z5660,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z6787 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z458,Z4930,Z458,Z458⟩,⟨Z1759,(R (R Z5312 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2637,Z5750,Z2637,Z2637⟩,⟨Z3738,(R (R Z6936 u28 28) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5015,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5503 u117 117),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u62 Z2780 62),(R Z5847 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4114,Z7265,Z4114,Z4114⟩⟩,⟨⟨Z1102,(R Z5127 u84 84),Z1102,Z1102⟩,⟨(R Z2188 u122 122),Z5587,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3033 57),(R Z6340 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4398 u93 93),(R Z7499 u82 82),(R Z4398 u93 93),(R Z4398 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4660 u117 117),(R Z7748 u28 28),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5241,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5684 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3534,Z6811,Z3534,Z3534⟩⟩,⟨⟨(R u90 Z486 90),Z4963,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1799,Z5441,Z1799,Z1799⟩,⟨Z2666,(R Z5770 u117 117),Z2666,Z2666⟩,⟨Z3799,Z7031,Z3799,Z3799⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1972 u104 104),(R Z5521 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2826,(R (R Z5868 u63 63) u127 127),Z2826,Z2826⟩,⟨(R Z4154 u84 84),Z7330,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨Z1223,(R Z5150 u84 84),Z1223,Z1223⟩,⟨Z2238,(R Z5604 u117 117),Z2238,Z2238⟩,⟨(R Z3119 u122 122),Z6500,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨Z4448,(R Z7539 u82 82),Z4448,Z4448⟩⟩⟩,⟨⟨⟨Z289,Z4702,Z7792,Z289⟩,⟨(R u65 Z1692 65),Z5265,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u80 80) u104 104),Z5710,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3619,(R Z6841 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4980,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1827,Z5458,Z1827,Z1827⟩,⟨Z2682,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2682,Z2682⟩,⟨Z3860,(R Z7097 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5060 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z5539 u93 93),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R Z2925 u104 104),Z6028,(R Z2925 u104 104),(R Z2925 u104 104)⟩,⟨Z4206,Z7384,Z4206,Z4206⟩⟩,⟨⟨(R u90 Z1317 90),(R Z5173 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2269,Z5620,Z2269,Z2269⟩,⟨(R u126 Z3198 126),Z6592,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4496,(R Z7591 u28 28),Z4496,Z4496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4510 u63 63) u127 127),Z7598,(R u1 Z7 1)⟩,⟨Z1341,(R Z5178 u84 84),Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z5627 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3301 126),Z6652,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z294,(R (R (R Z4718 u63 63) u117 117) u127 127),Z7801,Z294⟩,⟨(R u65 Z1701 65),Z5271,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z5715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z6852,Z3642,Z3642⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4985,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1833,(R Z5465 u109 109),Z1833,Z1833⟩,⟨Z2689,Z5800,Z2689,Z2689⟩,⟨Z3866,Z7145,Z3866,Z3866⟩⟩,⟨⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨(R u57 Z2086 57),(R Z5545 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2938 57),Z6172,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4234,(R (R Z7404 u80 80) u82 82),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4570,Z7637,(R u65 Z31 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5209,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2318,(R Z5648 u117 117),Z2318,Z2318⟩,⟨Z3339,Z6761,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4917 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1744,(R Z5299 u117 117),Z1744,Z1744⟩,⟨(R Z2607 u122 122),Z5735,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3707,(R Z6891 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z669,Z5003,Z669,Z669⟩,⟨(R Z1866 u104 104),Z5488,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2722,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2722,Z2722⟩,⟨Z4082,(R Z7238 u28 28),Z4082,Z4082⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5112 u84 84) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2159,(R Z5569 u93 93),Z2159,Z2159⟩,⟨(R u121 Z2962 121),Z6260,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4352,(R Z7470 u80 80),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4624 u109 109),(R Z7733 u28 28),(R u65 Z65 65)⟩,⟨(R u62 Z1515 62),(R Z5230 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),Z5665,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,(R Z6793 u82 82),Z3469,Z3469⟩⟩,⟨⟨(R u90 Z472 90),Z4935,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1764,(R (R Z5423 u93 93) u109 109),Z1764,Z1764⟩,⟨Z2645,Z5756,Z2645,Z2645⟩,⟨Z3762,Z6964,Z3762,Z3762⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5020 u63 63) u127 127),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5510 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2789 62),Z5855,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4124 u84 84),(R (R Z7297 u28 28) u80 80),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R Z1126 u94 94),(R Z5133 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z5592,Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6416,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4412 u93 93),(R Z7511 u82 82),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4672 u63 63) u127 127),(R Z7757 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1637,(R (R Z5246 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2461,Z5695,Z2461,Z2461⟩,⟨Z3575,(R Z6819 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z545 u79 79),(R Z4968 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1814,(R Z5446 u109 109),Z1814,Z1814⟩,⟨Z2671,Z5776,Z2671,Z2671⟩,⟨Z3823,Z7056,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5041 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5918,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4170 u84 84),Z7339,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R (R Z1231 u84 84) u87 87),(R Z5155 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2243,(R Z5609 u109 109),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6533 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4464,Z7571,Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4534,Z7612,(R u65 Z19 65)⟩,⟨Z1359,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1359,Z1359⟩,⟨Z2279,Z5632,Z2279,Z2279⟩,⟨(R u126 Z3305 126),(R Z6738 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z298,(R (R Z4728 u63 63) u127 127),Z7820,Z298⟩,⟨Z1720,Z5278,Z1720,Z1720⟩,⟨Z2560,Z5719,Z2560,Z2560⟩,⟨Z3651,Z6861,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4989,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u40 Z1837 40),Z5470,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2697,Z5808,Z2697,Z2697⟩,⟨Z3875,(R Z7178 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z980,(R Z5093 u84 84),Z980,Z980⟩,⟨(R u57 Z2099 57),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2942 57),Z6192,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4248,(R Z7420 u80 80),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,Z7656,(R u1 Z36 1)⟩,⟨(R u76 Z1430 76),Z5213,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2351 62),(R (R Z5652 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,(R (R Z6779 u80 80) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),Z4922,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1752,(R Z5303 u117 117),Z1752,Z1752⟩,⟨(R (R Z2612 u82 82) u122 122),Z5740,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3713,(R Z6922 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z683,(R Z5008 u117 117),Z683,Z683⟩,⟨(R Z1870 u104 104),Z5492,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2740,(R Z5839 u117 117),Z2740,Z2740⟩,⟨(R Z4092 u109 109),(R Z7250 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z1077,(R Z5118 u84 84),Z1077,Z1077⟩,⟨Z2164,(R (R Z5577 u93 93) u117 117),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6284,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7489 u82 82),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4640 u109 109),(R Z7738 u28 28),(R Z87 u82 82)⟩,⟨Z1554,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨(R Z2396 u109 109),(R (R Z5671 u63 63) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3498,(R Z6802 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4954,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2656,(R (R Z5760 u63 63) u127 127),Z2656,Z2656⟩,⟨Z3778,Z6980,Z3778,Z3778⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5024,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u40 Z1937 40),(R Z5514 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z2812 126),Z5860,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4138 u84 84),(R Z7303 u80 80),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z1193,(R Z5138 u84 84),Z1193,Z1193⟩,⟨Z2222,(R (R Z5597 u63 63) u127 127),Z2222,Z2222⟩,⟨(R (R Z3093 u28 28) u64 64),Z6443,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4424,(R Z7521 u82 82),Z4424,Z4424⟩⟩⟩,⟨⟨⟨Z247,Z4684,(R Z7768 u28 28),Z247⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5257 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2477 u64 64),(R Z5703 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3593,(R Z6829 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z580 76),(R Z4972 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1818,Z5451,Z1818,Z1818⟩,⟨Z2675,(R (R Z5782 u63 63) u127 127),Z2675,Z2675⟩,⟨Z3830,Z7064,Z3830,Z3830⟩⟩,⟨⟨(R Z888 u26 26),Z5048,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u71 Z2022 71),(R Z5532 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u40 Z2897 40),(R Z5976 u82 82),(R u40 Z2897 40),(R u40 Z2897 40)⟩,⟨(R Z4180 u84 84),(R Z7361 u28 28),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R u57 Z1248 57),(R (R Z5161 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z5613 u117 117),Z2248,Z2248⟩,⟨(R u62 Z3182 62),(R Z6548 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨Z4474,Z7579,Z4474,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4544,Z7617,(R u65 Z23 65)⟩,⟨Z1373,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2284 76),(R (R Z5637 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3319,(R Z6750 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R Z4906 u84 84),Z7829,(R u71 Z326 71)⟩,⟨Z1729,(R (R Z5284 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2572,(R Z5726 u109 109),Z2572,Z2572⟩,⟨Z3668,Z6867,Z3668,Z3668⟩⟩,⟨⟨Z653,Z4993,Z653,Z653⟩,⟨Z1848,Z5474,Z1848,Z1848⟩,⟨Z2704,(R (R Z5816 u63 63) u127 127),Z2704,Z2704⟩,⟨Z3879,(R Z7189 u80 80),Z3879,Z3879⟩⟩,⟨⟨Z989,(R (R Z5098 u84 84) u117 117),Z989,Z989⟩,⟨(R u121 Z2119 121),(R Z5556 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z6232,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4324,(R (R Z7446 u28 28) u80 80),Z4324,Z4324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4596,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨(R u76 Z1439 76),Z5219,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2360 62),Z5656,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,(R Z6784 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),Z4926,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1756,Z1756⟩,⟨Z2623,Z5744,Z2623,Z2623⟩,⟨Z3732,Z6928,Z3732,Z3732⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5012,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5498 u63 63) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2772,Z5844,Z2772,Z2772⟩,⟨Z4102,Z7261,Z4102,Z4102⟩⟩,⟨⟨Z1086,(R (R Z5123 u84 84) u117 117),Z1086,Z1086⟩,⟨(R Z2185 u122 122),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3021 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4384 u93 93),(R Z7494 u82 82),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4650,(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5238,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2432,Z5678,Z2432,Z2432⟩,⟨Z3524,Z6807,Z3524,Z3524⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4958 u109 109),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1793,Z5434,Z1793,Z1793⟩,⟨Z2663,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2663,Z2663⟩,⟨Z3784,(R Z6997 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z811,(R Z5030 u109 109),Z811,Z811⟩,⟨Z1968,(R Z5518 u93 93),Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4146 u84 84),(R Z7322 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z5146 u84 84),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2233,Z5601,Z2233,Z2233⟩,⟨Z3114,Z6468,Z3114,Z3114⟩,⟨(R Z4440 u109 109),(R (R Z7529 u28 28) u82 82),(R Z4440 u109 109),(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4696 u117 117),Z7781,(R (R Z270 u5 5) u8 8)⟩,⟨(R u1 Z1668 1),Z5262,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2503 u80 80),(R (R Z5707 u63 63) u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3614,Z6838,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z587 76),(R Z4977 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u40 Z1823 40),Z5455,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2679,(R (R Z5787 u63 63) u127 127),Z2679,Z2679⟩,⟨Z3854,(R Z7073 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z5056 u63 63) u127 127),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u40 Z2042 40),(R Z5536 u93 93),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2913,Z5996,Z2913,Z2913⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),Z7368,(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5170 u84 84) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2256,(R Z5617 u109 109),Z2256,Z2256⟩,⟨(R (R u62 Z3194 62) u64 64),Z6576,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,⟨Z4488,(R Z7588 u28 28),Z4488,Z4488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4560 u109 109),Z7631,(R u65 Z27 65)⟩,⟨Z1386,(R Z5190 u84 84),Z1386,Z1386⟩,⟨Z2289,(R Z5643 u117 117),Z2289,Z2289⟩,⟨Z3327,Z6755,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4911 u84 84),Z7838,(R u71 Z363 71)⟩,⟨Z1739,(R Z5294 u117 117),Z1739,Z1739⟩,⟨Z2584,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2584,Z2584⟩,⟨Z3690,Z6878,Z3690,Z3690⟩⟩,⟨⟨Z660,Z4999,Z660,Z660⟩,⟨Z1858,(R (R Z5480 u63 63) u127 127),Z1858,Z1858⟩,⟨(R Z2715 u84 84),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨(R Z4066 u93 93),(R Z7217 u28 28),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5102 u84 84) u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2141,(R (R Z5563 u93 93) u109 109),Z2141,Z2141⟩,⟨(R u121 Z2958 121),Z6245,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4336,(R Z7457 u80 80),Z4336,Z4336⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4610,Z7701,(R u1 Z44 1)⟩,⟨Z1472,(R Z5225 u93 93),Z1472,Z1472⟩,⟨(R u62 Z2367 62),Z5661,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3417,(R Z6789 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4931,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1760,(R Z5418 u93 93),Z1760,Z1760⟩,⟨Z2640,(R (R Z5751 u63 63) u127 127),Z2640,Z2640⟩,⟨Z3739,(R Z6937 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5016,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R Z1919 u109 109),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2781 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4116,Z7274,Z4116,Z4116⟩⟩,⟨⟨Z1105,(R Z5128 u84 84),Z1105,Z1105⟩,⟨Z2189,Z5588,Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R Z6360 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4400 u93 93),(R Z7500 u82 82),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4662,(R Z7750 u28 28),(R (R Z164 u3 3) u8 8)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5685 u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3545,Z6814,Z3545,Z3545⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨Z1802,(R (R Z5442 u63 63) u127 127),Z1802,Z1802⟩,⟨Z2667,Z5771,Z2667,Z2667⟩,⟨Z3801,Z7032,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z849 65),Z5036,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u104 104),(R Z5522 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4160 u84 84) u109 109),Z7332,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨Z1224,(R Z5151 u84 84),Z1224,Z1224⟩,⟨Z2239,Z5605,Z2239,Z2239⟩,⟨(R Z3120 u122 122),Z6508,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨Z4452,(R Z7548 u82 82),Z4452,Z4452⟩⟩⟩,⟨⟨⟨Z290,Z4704,Z7795,Z290⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z5711,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z6844 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4981,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1828,Z5459,Z1828,Z1828⟩,⟨Z2683,Z5796,Z2683,Z2683⟩,⟨Z3861,Z7100,Z3861,Z3861⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5063 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R Z2927 u104 104),Z6040,(R Z2927 u104 104),(R Z2927 u104 104)⟩,⟨Z4212,Z7392,Z4212,Z4212⟩⟩,⟨⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5174 u84 84) u117 117),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2270,Z5622,Z2270,Z2270⟩,⟨(R u126 Z3201 126),Z6600,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4500 u117 117),(R Z7593 u28 28),(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4516,Z7601,(R u1 Z15 1)⟩,⟨Z1352,(R (R Z5179 u84 84) u117 117),Z1352,Z1352⟩,⟨Z2276,(R (R Z5628 u109 109) u117 117),Z2276,Z2276⟩,⟨(R u126 Z3302 126),Z6714,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z295,(R (R (R Z4720 u63 63) u117 117) u127 127),Z7802,Z295⟩,⟨Z1706,(R Z5273 u117 117),Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R (R Z5716 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z6854,Z3644,Z3644⟩⟩,⟨⟨Z599,Z4986,Z599,Z599⟩,⟨Z1834,Z5466,Z1834,Z1834⟩,⟨Z2693,(R (R Z5801 u63 63) u127 127),Z2693,Z2693⟩,⟨Z3868,Z7154,Z3868,Z3868⟩⟩,⟨⟨Z974,(R (R (R Z5072 u63 63) u84 84) u127 127),Z974,Z974⟩,⟨(R u57 Z2089 57),(R Z5546 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z6176 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4240 u117 117),(R Z7412 u80 80),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4576 u117 117),Z7641,(R u65 Z32 65)⟩,⟨(R u90 Z1424 90),Z5210,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2319,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2319,Z2319⟩,⟨Z3351,Z6762,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z395 1),(R Z4918 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1746,Z5300,Z1746,Z1746⟩,⟨(R (R Z2608 u82 82) u122 122),Z5736,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3708,Z6892,Z3708,Z3708⟩⟩,⟨⟨Z675,(R Z5004 u109 109),Z675,Z675⟩,⟨(R Z1867 u104 104),Z5489,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2723,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2723,Z2723⟩,⟨Z4084,Z7241,Z4084,Z4084⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2160,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2963 121),Z6264,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4356 u117 117),(R Z7471 u80 80),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4628 u109 109),(R Z7734 u28 28),(R u65 Z66 65)⟩,⟨(R u62 Z1516 62),(R (R Z5231 u93 93) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2391 126),Z5666,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z6795 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z473,(R (R Z4936 u63 63) u127 127),Z473,Z473⟩,⟨Z1765,(R Z5424 u93 93),Z1765,Z1765⟩,⟨Z2646,(R Z5757 u117 117),Z2646,Z2646⟩,⟨Z3763,Z6969,Z3763,Z3763⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5021 u109 109),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1924,(R Z5511 u93 93),Z1924,Z1924⟩,⟨(R u62 Z2790 62),(R (R Z5856 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4132 u84 84),(R Z7298 u80 80),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z5135 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2210,(R Z5594 u117 117),Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z6424,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4416 u93 93),(R (R Z7512 u28 28) u82 82),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4674,(R Z7764 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1650,Z5247,Z1650,Z1650⟩,⟨(R u40 Z2463 40),Z5696,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3579,Z6822,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z574 76),(R Z4969 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨Z2672,Z5777,Z2672,Z2672⟩,⟨Z3826,(R Z7058 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z877,(R Z5043 u117 117),Z877,Z877⟩,⟨(R u71 Z2018 71),(R Z5529 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z5964,Z2878,Z2878⟩,⟨(R Z4172 u84 84),(R Z7353 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨(R Z1232 u87 87),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2244,Z5610,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6535 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4466 u63 63) u127 127),Z7576,(R (R Z4466 u63 63) u127 127),(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4536,Z7614,(R u65 Z20 65)⟩,⟨(R Z1363 u28 28),(R (R Z5183 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),Z5633,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3306 126),Z6740,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4730 u63 63) u127 127),Z7822,(R u71 Z318 71)⟩,⟨Z1723,Z5279,Z1723,Z1723⟩,⟨Z2561,Z5722,Z2561,Z2561⟩,⟨Z3656,Z6863,Z3656,Z3656⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4990 u63 63) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1842,Z5471,Z1842,Z1842⟩,⟨Z2698,(R (R Z5810 u63 63) u127 127),Z2698,Z2698⟩,⟨Z3876,Z7179,Z3876,Z3876⟩⟩,⟨⟨Z982,(R Z5095 u84 84),Z982,Z982⟩,⟨Z2105,(R Z5552 u93 93),Z2105,Z2105⟩,⟨(R u57 Z2943 57),Z6200,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4252 u63 63) u127 127),(R (R Z7424 u28 28) u80 80),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4586 u63 63) u127 127),Z7657,(R u1 Z37 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5215,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2354 62),Z5653,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,(R Z6780 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R Z4923 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1753,Z5304,Z1753,Z1753⟩,⟨Z2613,Z5741,Z2613,Z2613⟩,⟨Z3716,Z6923,Z3716,Z3716⟩⟩,⟨⟨Z696,Z5009,Z696,Z696⟩,⟨Z1871,(R (R Z5493 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2741,Z5840,Z2741,Z2741⟩,⟨Z4094,(R Z7254 u28 28),Z4094,Z4094⟩⟩,⟨⟨Z1079,(R (R Z5119 u84 84) u109 109),Z1079,Z1079⟩,⟨Z2177,(R Z5578 u93 93),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6292,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4368 u63 63) u127 127),(R Z7490 u82 82),(R (R Z4368 u63 63) u127 127),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4644 u109 109),(R Z7739 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u15 Z1559 15),Z5235,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2401,Z5673,Z2401,Z2401⟩,⟨Z3505,(R Z6804 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z479 76),Z4955,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5431,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2658,(R Z5761 u109 109),Z2658,Z2658⟩,⟨Z3780,Z6990,Z3780,Z3780⟩⟩,⟨⟨(R u15 Z761 15),Z5026,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1943,(R Z5515 u93 93),Z1943,Z1943⟩,⟨(R u126 Z2813 126),(R (R Z5861 u63 63) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4140 u84 84),(R Z7306 u80 80),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z1195,(R Z5141 u84 84),Z1195,Z1195⟩,⟨Z2224,Z5598,Z2224,Z2224⟩,⟨(R (R Z3094 u28 28) u64 64),Z6452,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4428,(R (R Z7522 u28 28) u82 82),Z4428,Z4428⟩⟩⟩,⟨⟨⟨Z267,Z4686,Z7778,Z267⟩,⟨(R (R Z1658 u80 80) u94 94),Z5258,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2481,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2481,Z2481⟩,⟨Z3595,Z6832,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z581 76),(R Z4973 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u40 Z1819 40),Z5452,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2676,(R Z5783 u117 117),Z2676,Z2676⟩,⟨Z3833,Z7067,Z3833,Z3833⟩⟩,⟨⟨Z926,(R (R Z5050 u63 63) u127 127),Z926,Z926⟩,⟨(R u71 Z2023 71),(R Z5533 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2900 u64 64),Z5980,(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R Z4182 u84 84),Z7364,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u57 Z1251 57),(R Z5162 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z5614,Z2250,Z2250⟩,⟨(R u62 Z3191 62),(R Z6556 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨Z4478,Z7581,Z4478,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4546,Z7622,(R u65 Z24 65)⟩,⟨Z1378,(R (R Z5187 u84 84) u117 117),Z1378,Z1378⟩,⟨(R u76 Z2286 76),(R Z5639 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3321,Z6751,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4907 u84 84) u93 93),Z7830,(R u71 Z329 71)⟩,⟨Z1732,(R (R Z5288 u109 109) u117 117),Z1732,Z1732⟩,⟨Z2576,(R (R Z5728 u109 109) u117 117),Z2576,Z2576⟩,⟨Z3672,Z6868,Z3672,Z3672⟩⟩,⟨⟨Z654,(R Z4994 u109 109),Z654,Z654⟩,⟨Z1852,Z5475,Z1852,Z1852⟩,⟨Z2706,(R (R Z5819 u109 109) u117 117),Z2706,Z2706⟩,⟨Z3881,(R (R Z7192 u28 28) u80 80),Z3881,Z3881⟩⟩,⟨⟨Z1023,(R Z5099 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z6236 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4328,(R (R Z7449 u28 28) u80 80),Z4328,Z4328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4598,(R Z7690 u28 28),(R u1 Z41 1)⟩,⟨Z1461,(R (R Z5221 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z5657,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,(R Z6785 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,Z5310,Z1757,Z1757⟩,⟨Z2632,(R Z5747 u117 117),Z2632,Z2632⟩,⟨Z3733,Z6931,Z3733,Z3733⟩⟩,⟨⟨(R Z703 u94 94),(R Z5013 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5500,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u62 Z2774 62),Z5845,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R Z4108 u117 117),Z7262,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z1088,(R Z5125 u84 84),Z1088,Z1088⟩,⟨(R Z2186 u122 122),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3022 57),(R Z6316 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4386 u93 93),(R Z7495 u82 82),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨Z141,Z4654,(R Z7744 u28 28),Z141⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5239 u109 109),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5679 u63 63) u127 127),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3528,(R Z6808 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u90 Z483 90),Z4959,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1794,Z5436,Z1794,Z1794⟩,⟨Z2664,Z5768,Z2664,Z2664⟩,⟨Z3786,(R Z6999 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5032 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1969,(R Z5519 u93 93),Z1969,Z1969⟩,⟨(R Z2821 u117 117),Z5866,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4148 u84 84),Z7323,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩,⟨⟨(R (R Z1205 u8 8) u23 23),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2236,Z5602,Z2236,Z2236⟩,⟨Z3117,Z6484,Z3117,Z3117⟩,⟨Z4442,(R (R Z7530 u28 28) u82 82),Z4442,Z4442⟩⟩⟩,⟨⟨⟨Z284,Z4698,Z7784,Z284⟩,⟨(R u1 Z1672 1),Z5263,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5708,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3615,(R Z6839 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u40 Z1824 40),(R Z5456 u109 109),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2680,(R (R Z5788 u63 63) u127 127),Z2680,Z2680⟩,⟨Z3858,(R Z7075 u80 80),Z3858,Z3858⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5058 u84 84),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u40 Z2044 40),(R Z5537 u93 93),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2917,Z6004,Z2917,Z2917⟩,⟨(R Z4200 u93 93),Z7369,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u121 Z1276 121),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z5618,Z2259,Z2259⟩,⟨(R u126 Z3195 126),Z6580,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4490,(R Z7589 u28 28),Z4490,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4562,Z7632,(R u65 Z28 65)⟩,⟨Z1390,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1390,Z1390⟩,⟨Z2302,Z5644,Z2302,Z2302⟩,⟨Z3333,Z6756,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z4912 u84 84),Z7852,(R u71 Z366 71)⟩,⟨Z1740,Z5295,Z1740,Z1740⟩,⟨Z2585,Z5732,Z2585,Z2585⟩,⟨Z3691,Z6879,Z3691,Z3691⟩⟩,⟨⟨Z663,Z5000,Z663,Z663⟩,⟨Z1859,(R Z5481 u109 109),Z1859,Z1859⟩,⟨(R Z2716 u84 84),(R Z5829 u109 109),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4068 u93 93),Z7218,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5105 u84 84) u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2147,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z2147,Z2147⟩,⟨(R u121 Z2959 121),Z6248,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4340 u109 109),(R Z7458 u80 80),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4614,Z7714,(R u1 Z45 1)⟩,⟨(R u62 Z1504 62),(R Z5226 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2368 62),(R (R Z5662 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z6790 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z462 u12 12),Z4932,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1761,(R Z5419 u93 93),Z1761,Z1761⟩,⟨Z2642,(R (R Z5752 u63 63) u127 127),Z2642,Z2642⟩,⟨Z3756,(R Z6939 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5017 u117 117),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R Z1920 u117 117),(R (R Z5507 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2783 62),(R (R Z5851 u63 63) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R (R Z4118 u63 63) u127 127),Z7275,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨Z1118,(R (R Z5130 u84 84) u109 109),Z1118,Z1118⟩,⟨Z2194,Z5589,Z2194,Z2194⟩,⟨(R u121 Z3047 121),Z6408,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4402 u93 93),(R Z7501 u82 82),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4666,(R Z7751 u28 28),(R u76 Z178 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5243 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3550,Z6816,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4965 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1805,Z5443,Z1805,Z1805⟩,⟨Z2668,Z5772,Z2668,Z2668⟩,⟨Z3803,Z7046,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z851 65),Z5037,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u104 104),(R (R Z5524 u93 93) u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4162 u84 84),(R Z7333 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z1228,(R Z5152 u84 84),Z1228,Z1228⟩,⟨Z2240,Z5606,Z2240,Z2240⟩,⟨(R Z3121 u122 122),Z6512,(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨(R Z4456 u117 117),(R Z7549 u82 82),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4708 u63 63) u127 127),Z7796,Z291⟩,⟨(R u65 Z1695 65),(R (R Z5267 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z5712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R Z6845 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4982,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u40 Z1829 40),Z5461,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2684,Z5797,Z2684,Z2684⟩,⟨Z3862,(R Z7130 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R Z5542 u93 93),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R Z2928 u104 104),(R Z6044 u80 80),(R Z2928 u104 104),(R Z2928 u104 104)⟩,⟨Z4214,Z7394,Z4214,Z4214⟩⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5175 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2272 76),(R (R Z5624 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3202 126),Z6616,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4502,(R Z7594 u28 28),Z4502,Z4502⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4524 u109 109),Z7603,(R u1 Z17 1)⟩,⟨Z1355,(R Z5180 u84 84),Z1355,Z1355⟩,⟨(R u76 Z2277 76),(R Z5630 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3303 126),Z6731,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z296,Z4724,Z7806,Z296⟩,⟨Z1712,Z5274,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z5717 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z6856,Z3645,Z3645⟩⟩,⟨⟨Z609,(R Z4987 u117 117),Z609,Z609⟩,⟨(R u40 Z1835 40),Z5467,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2694,Z5804,Z2694,Z2694⟩,⟨Z3873,Z7155,Z3873,Z3873⟩⟩,⟨⟨Z976,(R (R Z5088 u84 84) u93 93),Z976,Z976⟩,⟨(R u57 Z2093 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2940 57),Z6184,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4242,(R (R Z7413 u28 28) u80 80),Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4578,(R Z7648 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z1426 76),Z5211,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2320,Z5650,Z2320,Z2320⟩,⟨Z3352,Z6766,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R Z4919 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1749,Z5301,Z1749,Z1749⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z5737 u63 63) u127 127),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3710,Z6919,Z3710,Z3710⟩⟩,⟨⟨Z677,Z5005,Z677,Z677⟩,⟨Z1868,(R Z5490 u117 117),Z1868,Z1868⟩,⟨Z2726,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2726,Z2726⟩,⟨Z4086,Z7244,Z4086,Z4086⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5116 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2161,(R (R Z5573 u93 93) u117 117),Z2161,Z2161⟩,⟨(R (R u121 Z2964 121) u122 122),Z6268,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4360,(R Z7472 u80 80),Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4632 u109 109),(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨(R u62 Z1520 62),(R Z5232 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),(R Z5668 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,(R (R Z6796 u28 28) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z476 90),(R Z4952 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1773,(R Z5425 u93 93),Z1773,Z1773⟩,⟨Z2647,Z5758,Z2647,Z2647⟩,⟨Z3775,(R Z6972 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5022,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u40 Z1925 40),(R Z5512 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 Z2792 62),(R Z5857 u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z7300 u80 80),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R Z5136 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2213,Z5595,Z2213,Z2213⟩,⟨Z3071,Z6428,Z3071,Z3071⟩,⟨(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7518 u82 82),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4676,(R Z7765 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5252,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2467,(R (R Z5697 u63 63) u127 127),Z2467,Z2467⟩,⟨Z3589,Z6827,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z575 76),(R Z4970 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1816,Z5448,Z1816,Z1816⟩,⟨Z2673,(R (R Z5778 u63 63) u127 127),Z2673,Z2673⟩,⟨Z3827,Z7059,Z3827,Z3827⟩⟩,⟨⟨Z880,Z5044,Z880,Z880⟩,⟨(R u71 Z2019 71),(R Z5530 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z5968,Z2885,Z2885⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7358 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨(R (R Z1233 u84 84) u87 87),(R Z5158 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2245,Z5611,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6536 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4468 u63 63) u127 127),Z7577,(R (R Z4468 u63 63) u127 127),(R (R Z4468 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4540 u117 117),Z7615,(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),(R Z5184 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,Z5635,Z2282,Z2282⟩,⟨(R Z3315 u127 127),Z6741,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4732 u63 63) u127 127),Z7827,(R u71 Z319 71)⟩,⟨Z1724,(R Z5281 u117 117),Z1724,Z1724⟩,⟨Z2563,Z5723,Z2563,Z2563⟩,⟨Z3661,Z6865,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4991,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1846,(R (R Z5472 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2700,(R Z5811 u117 117),Z2700,Z2700⟩,⟨Z3877,Z7181,Z3877,Z3877⟩⟩,⟨⟨Z983,(R Z5096 u84 84),Z983,Z983⟩,⟨(R u121 Z2112 121),(R Z5553 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z6212,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4316 u93 93),(R Z7437 u80 80),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4588 u63 63) u127 127),Z7665,(R u1 Z38 1)⟩,⟨(R u90 Z1433 90),Z5216,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2356 62),Z5654,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,(R Z6782 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),Z4924,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1754,(R (R Z5306 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2619,(R (R Z5742 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3718,Z6925,Z3718,Z3718⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5010,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1879,(R Z5495 u117 117),Z1879,Z1879⟩,⟨Z2743,(R (R Z5842 u63 63) u127 127),Z2743,Z2743⟩,⟨Z4096,(R Z7255 u28 28),Z4096,Z4096⟩⟩,⟨⟨Z1080,(R Z5120 u84 84),Z1080,Z1080⟩,⟨Z2180,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2180,Z2180⟩,⟨Z3018,(R Z6300 u80 80),Z3018,Z3018⟩,⟨(R Z4372 u93 93),(R (R Z7491 u28 28) u82 82),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u15 Z1565 15),Z5236,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2402,Z5674,Z2402,Z2402⟩,⟨Z3517,(R Z6805 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4956,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5432,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2660,(R Z5765 u109 109),Z2660,Z2660⟩,⟨Z3782,(R Z6992 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z774,(R (R Z5028 u63 63) u127 127),Z774,Z774⟩,⟨Z1949,(R Z5516 u93 93),Z1949,Z1949⟩,⟨(R u126 Z2815 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4142 u84 84),(R (R Z7310 u28 28) u82 82),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z1197,(R (R Z5144 u84 84) u117 117),Z1197,Z1197⟩,⟨Z2226,Z5599,Z2226,Z2226⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6456 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨Z4432,(R (R Z7524 u28 28) u82 82),Z4432,Z4432⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4688,Z7779,(R (R Z268 u5 5) u8 8)⟩,⟨Z1659,Z5259,Z1659,Z1659⟩,⟨Z2486,Z5705,Z2486,Z2486⟩,⟨Z3596,Z6835,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4975 u93 93) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1820,(R (R Z5453 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2677,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2677,Z2677⟩,⟨Z3835,(R Z7069 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z2024 u104 104),(R (R Z5534 u93 93) u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2909,Z5988,Z2909,Z2909⟩,⟨(R Z4184 u84 84),Z7366,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2253,Z5615,Z2253,Z2253⟩,⟨(R u62 Z3192 62),(R Z6560 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,⟨(R Z4484 u109 109),Z7584,(R Z4484 u109 109),(R Z4484 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4554,Z7628,(R u65 Z25 65)⟩,⟨Z1379,(R (R Z5188 u84 84) u117 117),Z1379,Z1379⟩,⟨(R u76 Z2287 76),Z5640,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3325,Z6753,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4908 u84 84),Z7831,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1734,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1734,Z1734⟩,⟨Z2581,(R Z5729 u109 109),Z2581,Z2581⟩,⟨Z3677,Z6870,Z3677,Z3677⟩⟩,⟨⟨Z656,Z4995,Z656,Z656⟩,⟨Z1853,Z5476,Z1853,Z1853⟩,⟨Z2709,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2709,Z2709⟩,⟨Z4056,(R Z7195 u80 80),Z4056,Z4056⟩⟩,⟨⟨Z1032,(R Z5100 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R (R Z5560 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z6240 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4332,(R (R Z7451 u28 28) u80 80),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4602,(R Z7693 u28 28),(R u1 Z42 1)⟩,⟨Z1469,(R Z5222 u93 93),Z1469,Z1469⟩,⟨(R u62 Z2364 62),(R Z5659 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,(R Z6786 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z440,Z4928,Z440,Z440⟩,⟨Z1758,(R (R Z5311 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2635,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2635,Z2635⟩,⟨Z3735,(R Z6933 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5014,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z5502 u63 63) u127 127),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u62 Z2777 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4112,Z7263,Z4112,Z4112⟩⟩,⟨⟨Z1098,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1098,Z1098⟩,⟨(R Z2187 u122 122),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),(R Z6328 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4392 u93 93) u109 109),(R Z7497 u82 82),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z4656,(R Z7746 u28 28),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5240,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5681 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3531,Z6809,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z485 90),Z4960,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1796,Z5437,Z1796,Z1796⟩,⟨Z2665,Z5769,Z2665,Z2665⟩,⟨Z3789,Z7007,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),(R Z5033 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u104 104),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,(R (R Z5867 u63 63) u127 127),Z2825,Z2825⟩,⟨(R Z4150 u84 84),Z7325,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R (R Z1207 u8 8) u23 23),(R Z5148 u84 84),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨Z2237,Z5603,Z2237,Z2237⟩,⟨(R Z3118 u122 122),Z6497,(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨Z4444,(R Z7535 u82 82),Z4444,Z4444⟩⟩⟩,⟨⟨⟨Z287,Z4700,Z7791,Z287⟩,⟨(R u65 Z1689 65),(R Z5264 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5709 u109 109),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3616,(R Z6840 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z592 76),Z4979,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u40 Z1825 40),Z5457,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2681,(R Z5794 u109 109),Z2681,Z2681⟩,⟨Z3859,(R Z7088 u82 82),Z3859,Z3859⟩⟩,⟨⟨Z958,(R (R Z5059 u84 84) u93 93),Z958,Z958⟩,⟨(R u40 Z2047 40),(R (R Z5538 u93 93) u117 117),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2922,Z6020,Z2922,Z2922⟩,⟨Z4204,Z7380,Z4204,Z4204⟩⟩,⟨⟨(R u121 Z1277 121),(R Z5172 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u12 12),Z5619,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3197 126),Z6588,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4494,(R Z7590 u28 28),Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4564,(R Z7633 u28 28),(R u65 Z29 65)⟩,⟨Z1391,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1391,Z1391⟩,⟨Z2310,(R (R Z5646 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3335,Z6757,Z3335,Z3335⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4914 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1741,Z5296,Z1741,Z1741⟩,⟨Z2586,Z5733,Z2586,Z2586⟩,⟨Z3696,Z6881,Z3696,Z3696⟩⟩,⟨⟨Z666,(R (R Z5001 u63 63) u127 127),Z666,Z666⟩,⟨Z1860,(R Z5482 u109 109),Z1860,Z1860⟩,⟨(R Z2717 u84 84),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z4072,Z7220,Z4072,Z4072⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R Z5106 u84 84) u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2151,(R Z5566 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2960 121),Z6252,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4344,(R Z7459 u80 80),Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4618 u63 63) u127 127),Z7728,(R u65 Z62 65)⟩,⟨(R u62 Z1509 62),(R Z5228 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),Z5663,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z6791 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4933 u117 117),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1762,(R Z5420 u93 93),Z1762,Z1762⟩,⟨Z2643,Z5754,Z2643,Z2643⟩,⟨Z3759,(R Z6957 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5018,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5508 u63 63) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2786 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7276,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z5131 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2196,(R Z5590 u109 109),Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R Z6411 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7502 u28 28) u82 82),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4668,(R Z7752 u28 28),(R u76 Z182 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5244,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2454,Z5691,Z2454,Z2454⟩,⟨Z3572,Z6817,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z529 76),(R Z4966 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1808,Z5444,Z1808,Z1808⟩,⟨Z2669,(R (R Z5773 u63 63) u127 127),Z2669,Z2669⟩,⟨Z3805,Z7049,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z853 65),(R Z5038 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,(R Z5525 u93 93),Z1975,Z1975⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z5872 u63 63) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z4166 u84 84),Z7334,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R (R Z5153 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2241,(R (R Z5607 u63 63) u127 127),Z2241,Z2241⟩,⟨(R Z3123 u122 122),Z6524,(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨Z4460,(R Z7566 u82 82),Z4460,Z4460⟩⟩⟩,⟨⟨⟨Z292,(R Z4712 u117 117),Z7799,Z292⟩,⟨(R u65 Z1698 65),Z5268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z5713 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z6846 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z596 76),(R Z4983 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u40 Z1830 40),(R (R Z5463 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2685,(R Z5798 u117 117),Z2685,Z2685⟩,⟨Z3863,(R Z7133 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5069 u84 84) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R (R Z5543 u93 93) u109 109),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R Z2929 u104 104),Z6068,(R Z2929 u104 104),(R Z2929 u104 104)⟩,⟨Z4218,(R (R Z7398 u80 80) u82 82),Z4218,Z4218⟩⟩,⟨⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5176 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2273,(R Z5625 u109 109),Z2273,Z2273⟩,⟨(R u126 Z3207 126),Z6632,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4504,(R Z7595 u28 28),Z4504,Z4504⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27364 ok27364)
