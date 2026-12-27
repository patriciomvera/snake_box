import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1835015) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 126458467762266) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569875) (lf 137998104690700) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 1117002666804314123) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 8043681236124437119030) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 138001461313572) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162371)) (node (node (lf 12013723795) (lf 123155771768860) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1116998268757835840) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 675614712372822024) (lf 15772459235) (lf 15772459235)) (lf 3260715)) (node (node (lf 2214846487) (lf 15033876534) (lf 2214846487) (lf 2214846487)) (node (lf 981897982089117834) (lf 1026940568519524428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234498218) (lf 1071933684510261260) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3514795))) (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 131957099724906) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 137999044263956) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 12752191558) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 1117009264881107028) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16711622839) (lf 8412697182392592056374) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 138001058709546) (lf 6241869909) (lf 6241869909)) (lf 3227913)) (node (node (lf 14429905047) (lf 8486403079600620503068) (lf 14429905047) (lf 14429905047)) (node (lf 1026930679425286276) (lf 8855473088855513284672) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 129757741858980) (lf 936823494652723208) (lf 129757741858980) (lf 129757741858980)) (lf 3391803)) (node (node (lf 1297071879269629980) (lf 16107044922) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 100344827939109294114897932) (lf 8634040113371674230868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 999903580276899852) (lf 15906726061) (lf 15906726061)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 1080958477897957420) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605713) (lf 900814488574951468) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 130854635290694) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 136354475335800) (lf 1695889) (lf 1695889)) (node (lf 4094124077) (lf 15033008186) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 1130534360165761072) (lf 6376087631) (lf 6376087631)) (lf 3195157)) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852103) (lf 1008923977697640520) (lf 48933703852103) (lf 48933703852103)) (node (lf 135255434215590) (lf 104462732017672) (lf 135255434215590) (lf 135255434215590)) (lf 3227975)) (node (node (lf 12013887651) (lf 119860189937736) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 1026943874973335642) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 828753600967917590) (lf 132507192090831) (lf 132507192090831)) (lf 3506557))) (node (node (node (lf 1122439) (lf 125353654517818) (lf 1122439) (lf 1122439)) (node (lf 1466531) (lf 8412697176895033917484) (lf 1466531) (lf 1466531)) (node (lf 123709622493385) (lf 1130534358689366042) (lf 123709622493385) (lf 123709622493385)) (lf 2105581)) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (node (lf 141300197695665) (lf 1080989262411497530) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 138002265882694) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 119311039013061) (lf 9150611991234194735176) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030211084331) (lf 8191291192222633558024) (lf 61030211084331) (lf 61030211084331)) (lf 3391829)) (node (node (lf 10847144912192639614982) (lf 117661971955796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1008921229322158224) (lf 16845881461) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192107185) (lf 101166210138144) (lf 132507192107185) (lf 132507192107185)) (lf 981870490002604060)))) (node (node (node (node (lf 548871) (lf 15301959780) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 15302656100) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 1130493675819008012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 972881984257458214) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 119856096297036) (lf 1663115) (lf 1663115)) (node (lf 100617327796375) (lf 8633977046484216512566) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 1130534359360454692) (lf 122610379350171) (lf 122610379350171)) (lf 3252619)) (node (node (lf 945853788618670227) (lf 7379562406379015110684) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 55531042086981) (lf 8412670166292385923136) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 936823494652624904) (lf 15504007363) (lf 15504007363)) (lf 3457325)) (node (node (lf 6375596055) (lf 131953610063926) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 131956428636236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 828747003226963980) (lf 7584194667) (lf 7584194667)) (lf 3359083))) (node (node (node (lf 1204363) (lf 94567328596012) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 7084369473998944649260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 138000520839188) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 130854635896942) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 123159933182042) (lf 385041) (lf 385041)) (node (lf 1581241) (lf 900825483422728250) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 1130514568553513002) (lf 6241820701) (lf 6241820701)) (lf 3178765)) (node (node (lf 14564139159) (lf 1026906483658948636) (lf 14564139159) (lf 14564139159)) (node (lf 56630151028807) (lf 963880277192048712) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 1080987070099226708) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 104463939616788) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 981884783653765174) (lf 4630814725) (lf 4630814725)) (node (lf 11216124835161333678096) (lf 8633977040986658373676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865737) (lf 137999044313114) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477880) (lf 936856480001867844) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695879) (lf 1080992562758418538) (lf 1695879) (lf 1695879)) (node (lf 4094009373) (lf 123159530078266) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195679) (lf 138002669437008) (lf 123710025195679) (lf 123710025195679)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 8486484144393913319452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964745) (lf 8855401035659521736776) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121016421) (lf 1071961174046523400) (lf 8121016421) (lf 8121016421)) (lf 3195211)) (node (node (lf 10773348923200854310916) (lf 128656283091016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843418185) (lf 8855464095949909688410) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268750) (lf 936853186164686870) (lf 131957436268750) (lf 131957436268750)) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 105562445021248) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12349489316) (lf 8634103141776224976940) (lf 12349489316) (lf 12349489316)) (node (lf 16711885013) (lf 138000520839200) (lf 16711885013) (lf 16711885013)) (lf 7986864223)) (node (node (lf 14026940557) (lf 7084324429206577840156) (lf 14026940557) (lf 14026940557)) (node (lf 140750441922736) (lf 900825483691229248) (lf 140750441922736) (lf 140750441922736)) (node (lf 141302345441489) (lf 1130517869235929162) (lf 141302345441489) (lf 141302345441489)) (lf 3326241)) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 118761216090308) (lf 9150639012831959007304) (lf 118761216090308) (lf 118761216090308)) (node (lf 61030076801067) (lf 738667307118788620) (lf 61030076801067) (lf 61030076801067)) (lf 3178841)) (node (node (lf 126455045701766) (lf 126458065109076) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839167571) (lf 137997836353544) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 12348604448) (lf 132507057660081) (lf 132507057660081)) (lf 11543863340)))) (node (node (node (node (lf 286739) (lf 15704342535) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 16644833400) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960776315090) (lf 1130500272888872972) (lf 120960776315090) (lf 120960776315090)) (node (lf 2056403) (lf 7453277332776530870314) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 125353654517836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010591510958326464662) (lf 1008922876978036790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 138001058676774) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 47832446984211) (lf 8633941003393546321948) (lf 47832446984211) (lf 47832446984211)) (node (lf 125907571876035) (lf 9150548936441364922432) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693667) (lf 7231799291609604079624) (lf 7315693667) (lf 7315693667)) (lf 3260721)) (node (node (lf 12819095703) (lf 622650) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 1117018059967332428) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 104463000141836) (lf 7584194661) (lf 7584194661)) (lf 3244399))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 123156845510700) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 1130493676490096662) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 118759604551750) (lf 7986798679) (lf 7986798679))) (node (node (lf 385031) (lf 1053962168901124186) (lf 385031) (lf 385031)) (node (lf 33539064422427) (lf 1116998268757737530) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853205) (lf 138001058758704) (lf 14832853205) (lf 14832853205)) (lf 3326221)) (node (node (lf 14497022102) (lf 1116978477548535836) (lf 14497022102) (lf 14497022102)) (node (lf 98531217821732469624815622) (lf 1053952271081635912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808365639) (lf 7453250292487068925960) (lf 61029808365639) (lf 61029808365639)) (lf 3440961)) (node (node (lf 3422871587) (lf 125357211287616) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 1008926177660452950) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 12752191508) (lf 62129856897071) (lf 62129856897071)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 1026920779927552054) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607889) (lf 981879282807177260) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441764553) (lf 1130500273828397082) (lf 119311441764553) (lf 119311441764553)) (lf 2056427)) (node (node (lf 1140957193) (lf 10469457948) (lf 1140957193) (lf 1140957193)) (node (lf 105565935550622) (lf 1117010363385823290) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973774) (lf 16845881414) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326231)) (node (node (lf 120407060603027) (lf 1080987066341130268) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120437257) (lf 8634058121173113978952) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121016393) (lf 7969876220142187741192) (lf 8121016393) (lf 8121016393)) (lf 3457357)) (node (node (lf 11611185285) (lf 14362001484) (lf 11611185285) (lf 11611185285)) (node (lf 123709085573321) (lf 1035953273654001764) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211053) (lf 999881586957139990) (lf 7584211053) (lf 7584211053)) (lf 85771235328007))) (node (node (node (lf 1188989885118226438) (lf 123158188351552) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1499191) (lf 864791188308705334) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 138002265882656) (lf 16711885001) (lf 16711885001)) (lf 25636487262)) (node (node (lf 936845489248239752) (lf 8043555121041219354652) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 5033730115) (lf 1008916280579260480) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942032) (lf 1130525566220091472) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211559)) (node (node (lf 85837127663780156267462668) (lf 126455380754476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 1026937269984591948) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 101164465160204) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3490139)) (node (node (lf 32438747504683) (lf 119861129461846) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430150867) (lf 138001058430984) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919390896) (lf 828755800930730020) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 12886040640)))) (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 136354743648356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 1071961176328224810) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 981901276059746388) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 8412679167994082541622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1130517866820010022) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 7896107269240841109532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907571875973) (lf 1026943873228505152) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 7674539163777948139528) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408183)) (node (node (lf 35736342749213) (lf 1835066) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535388872717) (lf 1117024657037197388) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 7453250294686092181516) (lf 7315693613) (lf 7315693613)) (lf 3375473))) (node (node (node (lf 872488965) (lf 1026915282369413164) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1008911881190506540) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 138001058545686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1071975470918910040) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 126458870718566) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414163272302936090) (lf 1026930672914726970) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832803997) (lf 1130514568956166192) (lf 14832803997) (lf 14832803997)) (lf 3260687)) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 1008922878185996360) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 7674638242969750470664) (lf 135805726941351) (lf 135805726941351)) (lf 3227973)) (node (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 1053965472469172310) (lf 14027448523) (lf 14027448523)) (node (lf 7449960527) (lf 118753161953300) (lf 7449960527) (lf 7449960527)) (lf 3391869))) (node (node (node (lf 73735) (lf 116557561364538) (lf 73735) (lf 73735)) (node (lf 1080969475564863632) (lf 1080958476085723180) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272279) (lf 137999044624410) (lf 15101272279) (lf 15101272279)) (lf 1711431637323710524)) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (node (lf 1441187618913386528) (lf 1117012562409111610) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926440472734) (lf 138003609010270) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277083)) (node (node (lf 981871590655615114) (lf 8855491083462813499420) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5973352521) (lf 1053965471529648200) (lf 5973352521) (lf 5973352521)) (node (lf 8121098313) (lf 972852292208869384) (lf 8121098313) (lf 8121098313)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 15435874380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085524113) (lf 8855491123045232099428) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 828753601236353050) (lf 62129856716849) (lf 62129856716849)) (lf 774704907143184412))) (node (node (node (lf 1138699) (lf 109960223096904) (lf 1138699) (lf 1138699)) (node (lf 1396180759362289686) (lf 1008911881861595190) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52232909905947) (lf 1130494776941264932) (lf 52232909905947) (lf 52232909905947)) (lf 17248952545)) (node (node (lf 3422724115) (lf 7379517370382741323804) (lf 3422724115) (lf 3422724115)) (node (lf 13624713411) (lf 9150485886046581620800) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483)) (lf 3326247)) (node (node (lf 120956816408716) (lf 12214435894) (lf 120956816408716) (lf 120956816408716)) (node (lf 99740291233317385855918090) (lf 981902372551442508) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 909804095509004300) (lf 131407411962027) (lf 131407411962027)) (lf 3244383)) (node (node (lf 90068884532267570048622602) (lf 131955757547606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 1130514566271811592) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 882806693175001126) (lf 974965) (lf 974965)) (lf 14362402902))))) (node (node (node (node (node (lf 155653) (lf 1835143) (lf 155653) (lf 155653)) (node (lf 128654337392778) (lf 128657491050586) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 116557292929100) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 1008916279908171830) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 137999715713060) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3187075)) (node (node (lf 14161207443) (lf 1026906483658801180) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 747672307484491784) (lf 15369789635) (lf 15369789635)) (lf 3309867)) (node (node (lf 6375612447) (lf 125356540198966) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576127045770) (lf 1117012562409111628) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 855766401967898636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424613))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 136355146301546) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 16844587028) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 111063426596938) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 981902375571374166) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953526455) (lf 1117015865104990262) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 138001461362730) (lf 6241869901) (lf 6241869901)) (lf 3260681)) (node (node (lf 7896026205551422750854) (lf 9150485866255372320796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026937276495052932) (lf 8855491103254022799424) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909249589412) (lf 999873890375434248) (lf 125909249589412) (lf 125909249589412)) (lf 3440955)) (node (node (lf 10625612834976808796176) (lf 16643981370) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 882782497476739084) (lf 16175177957) (lf 16175177957)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 100060658843659) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 7896107278036934131756) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 1130517865746268182) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147481) (lf 972888582937837642) (lf 8121147481) (lf 8121147481))) (node (node (lf 1302667) (lf 1053967664244621323) (lf 1302667) (lf 1302667)) (node (lf 4094124061) (lf 126450682921018) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 16845881528) (lf 6376087583) (lf 6376087583)) (lf 3227925)) (node (node (lf 50029859659795) (lf 1008923974744850460) (lf 50029859659795) (lf 50029859659795)) (node (lf 5436416071) (lf 8412679177889687191624) (lf 5436416071) (lf 5436416071)) (node (lf 135255904018598) (lf 936853185225162760) (lf 135255904018598) (lf 135255904018598)) (lf 3260743)) (node (node (lf 15235113123) (lf 15034024008) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 1053965472737607770) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 855780696290361366) (lf 132507192058063) (lf 132507192058063)) (lf 3539325))) (node (node (node (lf 1237127) (lf 128652189450298) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 8634058105779951190060) (lf 1466515) (lf 1466515)) (node (lf 15101272277) (lf 137999715434528) (lf 15101272277) (lf 15101272277)) (lf 2105565)) (node (node (lf 5436219409) (lf 131951865233436) (lf 5436219409) (lf 5436219409)) (node (lf 106115624272048) (lf 1053968763756265530) (lf 106115624272048) (lf 106115624272048)) (node (lf 141302345490649) (lf 138002668585030) (lf 141302345490649) (lf 141302345490649)) (lf 3211553)) (node (node (lf 18143888236557) (lf 109962706092076) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912455598217) (lf 8634112164368642523208) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930565173291) (lf 675616911396077580) (lf 59930565173291) (lf 59930565173291)) (lf 3424597)) (node (node (lf 10847144912193109417990) (lf 119860995244116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1080978823360086160) (lf 1130480481410842632) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363537) (lf 91264163037216) (lf 141303419363537) (lf 141303419363537)) (lf 123155772432412)))) (node (node (node (node (lf 155659) (lf 15436144742) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 15436873830) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307530437) (lf 1130494775330652172) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 999903582021730342) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 15033491532) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 8855337975369133785142) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 1130496976098770982) (lf 121510733439179) (lf 121510733439179)) (lf 3260675)) (node (node (lf 1243008891726479364) (lf 8043645193033766928412) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 55531042021381) (lf 8634031095177303195712) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 972852292208459784) (lf 15504007331) (lf 15504007331)) (lf 3522861)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 136354475212876) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 855768600991186956) (lf 7315742821) (lf 7315742821)) (lf 3391851))) (node (node (node (lf 1335435) (lf 94567328743468) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 7379517379178834346028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65427317907479) (lf 16845881364) (lf 65427317907479) (lf 65427317907479)) (node (lf 974951) (lf 107764488126532) (lf 974951) (lf 974951))) (node (node (lf 647185) (lf 1035947770123173978) (lf 647185) (lf 647185)) (node (lf 16711688377) (lf 123158187737146) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 1130517867088445482) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 14564139145) (lf 1035913683047907356) (lf 14564139145) (lf 14564139145)) (node (lf 56630687899719) (lf 981894675969966152) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 7453232278088559411208) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 2617548835) (lf 117660629778496) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 1117015867118256212) (lf 7449747535) (lf 7449747535)) (node (lf 7584211051) (lf 12348293140) (lf 7584211051) (lf 7584211051)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 123157516566539) (lf 9463472261) (lf 9463472261)) (node (lf 11216124835161333661712) (lf 8855337969871575646252) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1549287205854937160) (lf 1130493676758532122) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153058410315055288) (lf 972885277557702724) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695903) (lf 1117021359777448042) (lf 1695903) (lf 1695903)) (node (lf 105565935550622) (lf 981902372551442490) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025162959) (lf 138003608961118) (lf 123710025162959) (lf 123710025162959)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 8634058096983858167836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899528713) (lf 9150548940839411433544) (lf 4899528713) (lf 4899528713)) (node (lf 6913040457) (lf 882780298453483528) (lf 6913040457) (lf 6913040457)) (lf 3244363)) (node (node (lf 11611185315) (lf 131954818023496) (lf 11611185315) (lf 11611185315)) (node (lf 12396576851988690042896) (lf 8634112174264247173210) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131957436235982) (lf 972881983183716374) (lf 131957436235982) (lf 131957436235982)) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 954868683447631936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1507506) (lf 9150611975841031946284) (lf 1507506) (lf 1507506)) (node (lf 136904298930377) (lf 16845832224) (lf 136904298930377) (lf 136904298930377)) (lf 210014640652382)) (node (node (lf 11879456905) (lf 7379472334386467536924) (lf 11879456905) (lf 11879456905)) (node (lf 140750441873584) (lf 7822320312737077985344) (lf 140750441873584) (lf 140750441873584)) (node (lf 9445746397716005191888) (lf 1130522267282505802) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178789)) (node (node (lf 33537319477269) (lf 119858310889516) (lf 33537319477269) (lf 33537319477269)) (node (lf 118760746287240) (lf 963886874261880908) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076604459) (lf 747674506507747340) (lf 61030076604459) (lf 61030076604459)) (lf 3342681)) (node (node (lf 1035927981061849222) (lf 128657088397396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (node (lf 141303419117745) (lf 114354578571296) (lf 141303419117745) (lf 141303419117745)) (lf 475147)))) (node (node (node (node (lf 548883) (lf 15704342539) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651620) (lf 126459138850916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118761551708356) (lf 138001058463756) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056371) (lf 909831589742592042) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 128652189450316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 138001461329958) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 47832447049751) (lf 9150449837458353291292) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377182403) (lf 1008926176184057920) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806341) (lf 675614715594063880) (lf 6778806341) (lf 6778806341)) (lf 3309873)) (node (node (lf 14966579351) (lf 14227767354) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1053968763756265548) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 76970511826956) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 1597603) (lf 123156845395979) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1080958476085575724) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 1130494776001740822) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 122058139484230) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 125359359058020) (lf 385055) (lf 385055)) (node (lf 32439015923739) (lf 109956263641146) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 104465416757296) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 118759605059720) (lf 7896161312436369653788) (lf 118759605059720) (lf 118759605059720)) (node (lf 98531217821735768226848774) (lf 1117002666804346952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65428391780423) (lf 855780695350837256) (lf 65428391780423) (lf 65428391780423)) (lf 3522881)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 8634058128869695373398) (lf 6375989319) (lf 6375989319)) (node (lf 7584210991) (lf 118759604551700) (lf 7584210991) (lf 7584210991)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 1080963973643681803) (lf 13221601413) (lf 13221601413)) (node (lf 105564995944592) (lf 123156845658156) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564384981) (lf 138001058578458) (lf 14564384981) (lf 14564384981)) (lf 2056411)) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 12819284126) (lf 123159932780602) (lf 12819284126) (lf 12819284126)) (node (lf 8265145767599913156766) (lf 138002266832970) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162395)) (node (node (lf 120407194820755) (lf 1117015863360159772) (lf 120407194820755) (lf 120407194820755)) (node (lf 5973286981) (lf 9150566955237920948296) (lf 5973286981) (lf 5973286981)) (node (lf 8121098341) (lf 8191237149027105013768) (lf 8121098341) (lf 8121098341)) (lf 3490125)) (node (node (lf 15369347237) (lf 14630469708) (lf 15369347237) (lf 15369347237)) (node (lf 132505178595529) (lf 1080989269927788644) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 101165404782618) (lf 62129856946225) (lf 62129856946225)) (lf 117656804573195))) (node (node (node (lf 13490004101) (lf 1026926277485690944) (lf 13490004101) (lf 13490004101)) (node (lf 30239992635415) (lf 900819985864540214) (lf 30239992635415) (lf 30239992635415)) (node (lf 9150593986187843240136) (lf 138002668584992) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 17249018097)) (node (node (lf 1204243) (lf 8412490002516081475612) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 8412616123096857378880) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909264) (lf 1130534363252768862) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227943)) (node (node (lf 10537353356) (lf 131952938975276) (lf 10537353356) (lf 10537353356)) (node (lf 50032947060803) (lf 1035944469373550668) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535279146) (lf 104463000043532) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539291)) (node (node (lf 58827831877675) (lf 15034138710) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 138001461084168) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107209818288) (lf 828755801064947750) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 13422878792)))) (node (node (node (node (lf 1138821) (lf 16107044875) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 128658296356966) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587159) (lf 1130517865075179532) (lf 48934106587159) (lf 48934106587159)) (node (lf 1126035161941164210) (lf 104465954111536) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 95118293049477) (lf 1026937272333533268) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 8855401025763917086774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1130522264866586662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3383707)) (node (node (lf 10671546515) (lf 8043681221830785957916) (lf 10671546515) (lf 10671546515)) (node (lf 125908377182341) (lf 1053965470992777280) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 882780298318970888) (lf 125909316706469) (lf 125909316706469)) (lf 3424567)) (node (node (lf 35736342732817) (lf 15301640250) (lf 35736342732817) (lf 35736342732817)) (node (lf 51132727140365) (lf 1008923978502946900) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 104465953816588) (lf 7315497005) (lf 7315497005)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 1035922481624170540) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 8633941012189639344172) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 138001461198870) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781943) (lf 1071978769453793374) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 128657893974122) (lf 1187979) (lf 1187979)) (node (lf 11584825526706189451290) (lf 1053952271081603130) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008927827197329564) (lf 936845487368699952) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3293455)) (node (node (lf 50029859676187) (lf 8486457122796149047324) (lf 50029859676187) (lf 50029859676187)) (node (lf 48933166964805) (lf 8412670170690432434248) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904018658) (lf 882806691161735176) (lf 135255904018658) (lf 135255904018658)) (lf 3342661)) (node (node (lf 11476983971) (lf 13422395464) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 1080987070233444438) (lf 14966989007) (lf 14966989007)) (node (lf 7449960495) (lf 122052099489812) (lf 7449960495) (lf 7449960495)) (lf 3416479))) (node (node (node (lf 188423) (lf 119856096297018) (lf 188423) (lf 188423)) (node (lf 131954281685136) (lf 1116987273641558060) (lf 131954281685136) (lf 131954281685136)) (node (lf 136903762043081) (lf 1130514567479771162) (lf 136903762043081) (lf 136903762043081)) (lf 2105595)) (node (node (lf 3288473609) (lf 119857237147676) (lf 3288473609) (lf 3288473609)) (node (lf 175926223011888) (lf 125359358771258) (lf 175926223011888) (lf 175926223011888)) (node (lf 1004422578034032798) (lf 138004682752110) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293467)) (node (node (lf 981870491076804746) (lf 9150638988642703196188) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933703852041) (lf 1080987069293920328) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621357445350457416) (lf 999873890375745544) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3260753)) (node (node (lf 1368103) (lf 15704342604) (lf 1368103) (lf 1368103)) (node (lf 132505178546321) (lf 9150666049822886068324) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194609) (lf 855777398023864346) (lf 7584194609) (lf 7584194609)) (lf 85771235573788))) (node (node (node (lf 106507) (lf 109956263641099) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 900819986133090358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1130496975964553252) (lf 52232909840411) (lf 52232909840411)) (lf 17248952513)) (node (node (lf 5570207763) (lf 864776894657544220) (lf 5570207763) (lf 5570207763)) (node (lf 14161584323) (lf 954868679756578880) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 630578719320277000) (lf 7181475939) (lf 7181475939)) (lf 3162411)) (node (node (lf 14765236364) (lf 116560447045686) (lf 14765236364) (lf 14765236364)) (node (lf 99740291233317385788735498) (lf 123159664312396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 936825693675880460) (lf 131407411765419) (lf 131407411765419)) (lf 3277151)) (node (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134467) (lf 1130517864806744072) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 101166210400294) (lf 958563) (lf 958563)) (lf 14362001419))))) (node (node (node (node (node (lf 286725) (lf 1835019) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1130488178260787212) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 1071957877524906022) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269899) (lf 116557561364556) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 8412616117599299239990) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 1130514568150859812) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195139)) (node (node (lf 12013756563) (lf 1053928081825677340) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 8043735284817523802176) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 882780298318872584) (lf 15369789603) (lf 15369789603)) (lf 3326251)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173398212746) (lf 125359358771276) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9224435015574619766954) (lf 6125012663782550487052) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3228009))) (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 136355548954736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470487) (lf 137999849668628) (lf 52232641470487) (lf 52232641470487)) (node (lf 991351) (lf 118760007991384) (lf 991351) (lf 991351))) (node (node (lf 774704907278172292) (lf 123159664713814) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136902151184567) (lf 8855464076158700388406) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 1130511270018580522) (lf 6241869853) (lf 6241869853)) (lf 3293449)) (node (node (lf 12416376969) (lf 981870486714155036) (lf 12416376969) (lf 12416376969)) (node (lf 1026937276696404100) (lf 9150666030031676768320) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1062975421309026468) (lf 7453223270889304653832) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473723)) (node (node (lf 1297071879269629968) (lf 109964048269376) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5436465227) (lf 1026943874570682452) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 104463671148564) (lf 16175177901) (lf 16175177901)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 100064886882358) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 1008916279237083180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 972891881472720976) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 1053967666459263076) (lf 1695883) (lf 1695883)) (node (lf 4362575917) (lf 128649974612026) (lf 4362575917) (lf 4362575917)) (node (lf 12913148743045081579550) (lf 16845832262) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326229)) (node (node (lf 50031738740763) (lf 1008926173768138780) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453641) (lf 8486466154184659615816) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 972881982244192264) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293511)) (node (node (lf 1351717) (lf 125357748158536) (lf 1351717) (lf 1351717)) (node (lf 1071978771065200842) (lf 1080987070501879898) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1080995317913796814) (lf 101165136658454) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3359103))) (node (node (node (lf 1368199) (lf 131948912001035) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 1053965469650599980) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 137999849668640) (lf 136903762026697) (lf 136903762026697)) (lf 1941725)) (node (node (lf 9731940489) (lf 136349911810076) (lf 9731940489) (lf 9731940489)) (node (lf 1153027620231119024) (lf 1080990361923141690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 138003608223814) (lf 141302345490641) (lf 141302345490641)) (lf 3244321)) (node (node (lf 51129505521691) (lf 11543347244) (lf 51129505521691) (lf 51129505521691)) (node (lf 119310502109321) (lf 9150620998433449492552) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564976683) (lf 693631310173995020) (lf 59930564976683) (lf 59930564976683)) (lf 3490133)) (node (node (lf 88859811120685952352403462) (lf 15034122324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898621072) (lf 1130485978969063432) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363505) (lf 936839987327189024) (lf 141303419363505) (lf 141303419363505)) (lf 1080949681804935196)))) (node (node (node (node (lf 286731) (lf 15435874315) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 15705309290) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 1130496974353940492) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 828759099868315690) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 15033524300) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 9150485880549023481910) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 1130500274633703462) (lf 121510733373595) (lf 121510733373595)) (lf 3285391)) (node (node (lf 10182981046450943836164) (lf 1008911880116764700) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926090784102505085681668) (lf 1008923977160769600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 999873890375335944) (lf 15772442819) (lf 15772442819)) (lf 3178801)) (node (node (lf 12819095707) (lf 12885426234) (lf 12819095707) (lf 12819095707)) (node (lf 51132727140427) (lf 1053967664244621388) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742797) (lf 693631313126834188) (lf 7315742797) (lf 7315742797)) (lf 3457387))) (node (node (node (lf 1597579) (lf 954857684640038923) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 864785690750566444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 1130488178931875862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 936856486981271620) (lf 974935) (lf 974935))) (node (node (lf 385035) (lf 1035947770391609434) (lf 385035) (lf 385035)) (node (lf 2039993) (lf 1026926274868150330) (lf 2039993) (lf 2039993)) (node (lf 12839352759550854397980) (lf 1130525563669954602) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3244301)) (node (node (lf 12349259912) (lf 1053928081825824796) (lf 12349259912) (lf 12349259912)) (node (lf 98530627489893313900199942) (lf 123158724706376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 7674593206973476683784) (lf 7449927719) (lf 7449927719)) (lf 3375425)) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 8855464092651374805076) (lf 5302214727) (lf 5302214727)) (node (lf 7584211047) (lf 12750946324) (lf 7584211047) (lf 7584211047)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 123157517262902) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 9150485875051465343020) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549304248486510664) (lf 1130494776270176282) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905708208312) (lf 972891874627551302) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 927828394321723526) (lf 94568469331996) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12886466742) (lf 123159664312378) (lf 12886466742) (lf 12886466742)) (node (lf 123710025162911) (lf 138004682702958) (lf 123710025162911) (lf 123710025162911)) (lf 3277079)) (node (node (lf 87421711769747) (lf 9150566931048665137180) (lf 87421711769747) (lf 87421711769747)) (node (lf 48933703852101) (lf 1008926176720928840) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098343) (lf 7453367386077380771848) (lf 8121098343) (lf 8121098343)) (lf 3260747)) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (node (lf 101553901283135817486237712) (lf 8855473103149164445786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407344877774) (lf 7674728322658879438870) (lf 131407344877774) (lf 131407344877774)) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 963875882702389312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1458340) (lf 8855491092258906521644) (lf 1458340) (lf 1458340)) (node (lf 15101272265) (lf 16845881376) (lf 15101272265) (lf 15101272265)) (lf 25636552814)) (node (node (lf 14026940553) (lf 774704902915325980) (lf 14026940553) (lf 14026940553)) (node (lf 1597507) (lf 7896107289032050409536) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 1130525565817438282) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195173)) (node (node (lf 33537319477261) (lf 15033794604) (lf 33537319477261) (lf 33537319477261)) (node (lf 118761216090248) (lf 981901273039798348) (lf 118761216090248) (lf 118761216090248)) (node (lf 58830516477995) (lf 765688905285664780) (lf 58830516477995) (lf 58830516477995)) (lf 3359067)) (node (node (lf 126456052375686) (lf 131955623329876) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731837136) (lf 118753161953312) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1138746)))) (node (node (node (node (lf 548899) (lf 15704612970) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651596) (lf 128658162139236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960574963908) (lf 138001461116940) (lf 120960574963908) (lf 120960574963908)) (node (lf 1859795) (lf 972881984525893674) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 131950724382796) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 137999849930790) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 900805692481929244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377215173) (lf 8634058116775067467840) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 7674521149379438624776) (lf 7315693637) (lf 7315693637)) (lf 3326257)) (node (node (lf 14966841503) (lf 14362001466) (lf 14966841503) (lf 14966841503)) (node (lf 51132458688525) (lf 1080990361923141708) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194605) (lf 828753600296828940) (lf 7584194605) (lf 7584194605)) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 123156846174252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1116987273641410604) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621101266) (lf 1130496975025029142) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130775) (lf 130854232637510) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 125359359090788) (lf 647199) (lf 647199)) (node (lf 1414163272303001642) (lf 954873077803057210) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101305045) (lf 138001461411888) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 118759605059720) (lf 8043735265026314502172) (lf 118759605059720) (lf 118759605059720)) (node (lf 98531217821735768159698950) (lf 7896161336625625464904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 7231916385199915925512) (lf 61029808136231) (lf 61029808136231)) (lf 3547567)) (node (node (lf 11476967587) (lf 128655746220096) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 1026943874704900182) (lf 7449731143) (lf 7449731143)) (node (lf 7449960551) (lf 107756837699604) (lf 7449960551) (lf 7449960551)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1080963975456096310) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 1026915279751970860) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709622509769) (lf 138001461231642) (lf 123709622509769) (lf 123709622509769)) (lf 892989)) (node (node (lf 3288473613) (lf 109961632350236) (lf 3288473613) (lf 3288473613)) (node (lf 1581121) (lf 1035947767908483130) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 138002669486160) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195163)) (node (node (lf 711654513434574986) (lf 8634103132980131954716) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933166948361) (lf 1026943873765376072) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584129097) (lf 909801896486158344) (lf 7584129097) (lf 7584129097)) (lf 3178833)) (node (node (lf 125905692565637) (lf 1835084) (lf 125905692565637) (lf 125905692565637)) (node (lf 132506252353743) (lf 1117024664016584816) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 104463939665946) (lf 7584211025) (lf 7584211025)) (lf 10469212171))) (node (node (node (lf 13490069641) (lf 1080969473014235200) (lf 13490069641) (lf 13490069641)) (node (lf 65424633159703) (lf 1026920777309962294) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 138003608223776) (lf 1794139) (lf 1794139)) (lf 17249018081)) (node (node (lf 1543675923) (lf 8633850931400998748188) (lf 1543675923) (lf 1543675923)) (node (lf 5570650179) (lf 8486403099391829803072) (lf 5570650179) (lf 5570650179)) (node (lf 1153045214430691536) (lf 630578715964833800) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3260711)) (node (node (lf 14765236378) (lf 136350985551916) (lf 14765236378) (lf 14765236378)) (node (lf 58829979623499) (lf 1080980466318344268) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 882782497342128140) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3178845)) (node (node (lf 58827831894059) (lf 125358687682646) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 1130511267736879112) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731607728) (lf 828759099599880230) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1138764)))) (node (node (node (node (lf 1204357) (lf 16107266160) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 131956831289446) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 1130525561656688652) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 972881984928546864) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 1026937272601968724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953526455) (lf 9150548930943806783542) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 1130525563401519142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 14429642899) (lf 1008916278163341340) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276696404162) (lf 1117015865776078912) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307497435301) (lf 74771488571400) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)) (node (node (lf 10625612834976808796176) (lf 15435874362) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 59928820162573) (lf 8412679184486756958292) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177963) (lf 882806691430170636) (lf 16175177963) (lf 16175177963)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 1053936877918584843) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 8855301941074556616748) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621101206) (lf 1130511268676403222) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577650871) (lf 114361960628294) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187975) (lf 131956428824688) (lf 1187975) (lf 1187975)) (node (lf 1414162721943142426) (lf 1080973869248479290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 32437539397651) (lf 8634031075386093895708) (lf 32437539397651) (lf 32437539397651)) (node (lf 4899528773) (lf 8634031099575349706824) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 101164197134344) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162439)) (node (node (lf 12013854883) (lf 116561655005256) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 1117015867252473942) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 972891874627551252) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441021))) (node (node (node (lf 319495) (lf 15033524282) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 7896161321232462676012) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 1130517866014703642) (lf 14564384969) (lf 14564384969)) (lf 2056429)) (node (node (lf 5435957257) (lf 15033663516) (lf 5435957257) (lf 5435957257)) (node (lf 175926223011872) (lf 131956428636218) (lf 175926223011872) (lf 175926223011872)) (node (lf 123710025212121) (lf 1130517868833275972) (lf 123710025212121) (lf 123710025212121)) (lf 3326235)) (node (node (lf 981871590588432522) (lf 100067101294636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5436416009) (lf 1117015866312949832) (lf 5436416009) (lf 5436416009)) (node (lf 1925227) (lf 7674755336560062316552) (lf 1925227) (lf 1925227)) (lf 3293521)) (node (node (lf 10846928735012479320070) (lf 16107044940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353681) (lf 8855491124144743727206) (lf 132506252353681) (lf 132506252353681)) (node (lf 7583965233) (lf 104465953931290) (lf 7583965233) (lf 7583965233)) (lf 85771235721244))) (node (node (node (lf 221195) (lf 1026930675263766600) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 7822320307239519846454) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 1130500274499485732) (lf 50033349713947) (lf 50033349713947)) (lf 17248821441)) (node (node (lf 1812127763) (lf 900805692213379100) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 123158187835456) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 7453115184498247565320) (lf 6778806307) (lf 6778806307)) (lf 3195179)) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (node (lf 129207314768067) (lf 1117010363385823308) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 972854491231715340) (lf 129207851638955) (lf 129207851638955)) (lf 3318163)) (node (node (lf 94569476931722) (lf 15034171482) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 1130525561388253192) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947)) (lf 14362435670))))) (node (node (node (node (node (lf 548869) (lf 15301640203) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 137998104789004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 104464745283622) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 117656804573260) (lf 1400971) (lf 1400971)) (node (lf 105015642841239) (lf 8486403093894271664182) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 1130525563267301412) (lf 122610379350219) (lf 122610379350219)) (lf 3219847)) (node (node (lf 14161240211) (lf 1116978477548388380) (lf 14161240211) (lf 14161240211)) (node (lf 55531042054213) (lf 1008922877649125440) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 74771488473096) (lf 15772475619) (lf 15772475619)) (lf 3391789)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173196812426) (lf 128657893703756) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 6272586616372495335436) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 1597575) (lf 819749693805658123) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 819749694074175532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 65427317907527) (lf 138000118136852) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147479) (lf 122058542874718) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 1117010364392734806) (lf 253969) (lf 253969)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 138000118366250) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 14563860617) (lf 123155771916316) (lf 14563860617) (lf 14563860617)) (node (lf 47834058006599) (lf 954873077803089992) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757741613220) (lf 828753600028393480) (lf 129757741613220) (lf 129757741613220)) (lf 3506491)) (node (node (lf 1297071879269613584) (lf 12885524544) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5436465223) (lf 1053965472334954580) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 101165404733460) (lf 15906676909) (lf 15906676909)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 963870384875814966) (lf 4630683653) (lf 4630683653)) (node (lf 11216124826914795126800) (lf 8412616112101741101100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 1130534358420930582) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754200477912) (lf 999917877283504216) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1302663) (lf 1080989264223535204) (lf 1302663) (lf 1302663)) (node (lf 4362575901) (lf 131948912148538) (lf 4362575901) (lf 4362575901)) (node (lf 123710025195735) (lf 138002266783818) (lf 123710025195735) (lf 123710025195735)) (lf 3162391)) (node (node (lf 50031738707987) (lf 8412697168098940895260) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973286983) (lf 8634040106774604464200) (lf 5973286983) (lf 5973286983)) (node (lf 7584145509) (lf 999903580008464392) (lf 7584145509) (lf 7584145509)) (lf 3342663)) (node (node (lf 1315075282931302404) (lf 126457259802696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1712209) (lf 1117015867520909402) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 999900282413105174) (lf 131957436268774) (lf 131957436268774)) (lf 3383707))) (node (node (node (lf 1122313) (lf 131950724382778) (lf 1122313) (lf 1122313)) (node (lf 12416606373) (lf 1117015864433901612) (lf 12416606373) (lf 12416606373)) (node (lf 14564368585) (lf 138000118136864) (lf 14564368585) (lf 14564368585)) (lf 140754267504860)) (node (node (lf 11879456909) (lf 774704901707366428) (lf 11879456909) (lf 11879456909)) (node (lf 140750441922744) (lf 1080992560946430010) (lf 140750441922744) (lf 140750441922744)) (node (lf 123709890961617) (lf 138004682096710) (lf 123709890961617) (lf 123709890961617)) (lf 3277089)) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 119311039013001) (lf 8855491107652069310536) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076801099) (lf 76967961591820) (lf 61030076801099) (lf 61030076801099)) (lf 3490135)) (node (node (lf 100066766635142) (lf 125358553464916) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 96761721258016) (lf 132507191877809) (lf 132507191877809)) (lf 1116978477548142599)))) (node (node (node (node (lf 548875) (lf 15436177510) (lf 548875) (lf 548875)) (node (lf 33538124898317) (lf 16107962480) (lf 33538124898317) (lf 33538124898317)) (node (lf 990910679573217476) (lf 792710508083281932) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056419) (lf 855780697632538666) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 125353386082380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802505322647) (lf 1080963973643862070) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 101166210785318) (lf 122610245066907) (lf 122610245066907)) (lf 3293443)) (node (node (lf 1237015) (lf 8412580074508629049372) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 8412679173491640680512) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 855766401699463176) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 14966579355) (lf 13422362682) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162635) (lf 1080989262411497548) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 101164465258508) (lf 7315742765) (lf 7315742765)) (lf 3162479))) (node (node (node (lf 1335443) (lf 981879282806915083) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 900814488306401324) (lf 3288719403) (lf 3288719403)) (node (lf 135804653084887) (lf 137998775877654) (lf 135804653084887) (lf 135804653084887)) (node (lf 974903) (lf 114361557975110) (lf 974903) (lf 974903))) (node (node (lf 647179) (lf 1053962166686400519) (lf 647179) (lf 647179)) (node (lf 16711688377) (lf 1080969471201902650) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1130534359763107882) (lf 15101305051) (lf 15101305051)) (lf 3260685)) (node (node (lf 14496743560) (lf 1080949679992700956) (lf 14496743560) (lf 14496743560)) (node (lf 98531217785703672605851654) (lf 1026930672914759752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 855777396815904776) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 2886000675) (lf 15033958464) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897103) (lf 101166210138132) (lf 62129856897103) (lf 62129856897103)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 1026920777309929483) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833297) (lf 954857684640301100) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 1130496975293464602) (lf 123709622509781) (lf 123709622509781)) (lf 140754200232120)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 12886466718) (lf 1053959967663112250) (lf 12886466718) (lf 12886466718)) (node (lf 122610245099679) (lf 138001864179780) (lf 122610245099679) (lf 122610245099679)) (lf 3293463)) (node (node (lf 120407194837147) (lf 1026943870812586012) (lf 120407194837147) (lf 120407194837147)) (node (lf 5436416069) (lf 8412697192288196706376) (lf 5436416069) (lf 5436416069)) (node (lf 7584145481) (lf 7674728314962298044424) (lf 7584145481) (lf 7584145481)) (lf 3293515)) (node (node (lf 15369281699) (lf 14227767372) (lf 15369281699) (lf 15369281699)) (node (lf 12396716465226540187664) (lf 8855491117547673960538) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 936831191234428950) (lf 1974385) (lf 1974385)) (lf 3539327))) (node (node (node (lf 1188989884648439812) (lf 981890281211904064) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1507492) (lf 9150666019036560490540) (lf 1507492) (lf 1507492)) (node (lf 16711950553) (lf 16844898336) (lf 16711950553) (lf 16711950553)) (lf 25636552798)) (node (node (lf 14027202705) (lf 7822194192156302082076) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 8043681241621995257920) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 1130534361910591562) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162407)) (node (node (lf 51129505521677) (lf 125355869110316) (lf 51129505521677) (lf 51129505521677)) (node (lf 972891882211803272) (lf 123159530078284) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164705535475786) (lf 792710503452540940) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391835)) (node (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 1130500272620437512) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731837104) (lf 828753601907441700) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 131956697071716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120960776315076) (lf 137998105100300) (lf 120960776315076) (lf 120960776315076)) (node (lf 1859763) (lf 999903582290165802) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 963886877550231636) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076626847213796245654) (lf 1008923976489680950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1130514568285077542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795)) (node (node (lf 10256777031044682629126) (lf 7822320292945868685340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111478853765) (lf 9150566950839874437184) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 693629114103578632) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 999903581552459926) (lf 14630469690) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928551710733) (lf 1080992560946430028) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 828755799320117260) (lf 7315693645) (lf 7315693645)) (lf 3342703))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 999917878962176150) (lf 1130500273559961622) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16712130743) (lf 999917876880851032) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 126458870685798) (lf 647215) (lf 647215)) (node (lf 1414163272303001626) (lf 123158724673594) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101304989) (lf 138000521019440) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 14497022088) (lf 1008922875233206300) (lf 14497022088) (lf 14497022088)) (node (lf 1646665) (lf 8043735289215570313288) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 7453277314084833198088) (lf 131407143526567) (lf 131407143526567)) (lf 3195205)) (node (node (lf 12013838499) (lf 131954281152576) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 1035951073959657558) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833871) (lf 114354578571284) (lf 61030076833871) (lf 61030076833871)) (lf 3375485))) (node (node (node (lf 1105927) (lf 105562444922938) (lf 1105927) (lf 1105927)) (node (lf 131953275011216) (lf 1053936877918847020) (lf 131953275011216) (lf 131953275011216)) (node (lf 136904298930391) (lf 1130511268944838682) (lf 136904298930391) (lf 136904298930391)) (lf 761917)) (node (node (lf 5435957261) (lf 10469605404) (lf 5435957261) (lf 5435957261)) (node (lf 35738221944865) (lf 1053962166686400570) (lf 35738221944865) (lf 35738221944865)) (node (lf 1008928926708908190) (lf 138003206357080) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244315)) (node (node (lf 8043492070650799079562) (lf 8634112140179386712092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899512329) (lf 1035951073020133448) (lf 4899512329) (lf 4899512329)) (node (lf 8121000009) (lf 936823494653034504) (lf 8121000009) (lf 8121000009)) (lf 3211601)) (node (node (lf 15369281669) (lf 15301640268) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353737) (lf 8634112179761805312100) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210993) (lf 84667093221402) (lf 7584210993) (lf 7584210993)) (lf 10470121500))) (node (node (node (lf 900799099506311300) (lf 109956263641095) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1396180759362289702) (lf 7379562420672666271798) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 51133398212635) (lf 138004682096672) (lf 51133398212635) (lf 51133398212635)) (lf 17249018049)) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 6644392003) (lf 8633977051981774651456) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 855760904141242376) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 120956816408716) (lf 109963377180726) (lf 120956816408716) (lf 120956816408716)) (node (lf 99739700883462732043010058) (lf 1117009263874179148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 76970511728652) (lf 131407411962059) (lf 131407411962059)) (lf 3211615)) (node (node (lf 90068884478223274941366282) (lf 126458199326806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 137997836664840) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597390000) (lf 104465954029606) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 14227767307)))) (node (node (node (node (lf 1335429) (lf 16643981319) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 1130534357749841932) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 999903582692818992) (lf 958565) (lf 958565))) (node (node (lf 702640716170477700) (lf 1080980468130512980) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515703) (lf 1008926175512969270) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 1130500274902138922) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 14429708439) (lf 8412616103305648078876) (lf 14429708439) (lf 14429708439)) (node (lf 954873085387358340) (lf 8855464081656258527296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 129757741859012) (lf 909801896485847048) (lf 129757741859012) (lf 129757741859012)) (lf 3359035)) (node (node (lf 1297054836638056464) (lf 15704342586) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 100344827939107644646129676) (lf 8486466160781729382484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726117) (lf 972881982512627724) (lf 15906726117) (lf 15906726117)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 1053936880133685292) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446959) (lf 9150449846254446313516) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 137998776188950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028512710705334) (lf 118760007204934) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302673) (lf 131956428857456) (lf 1302673) (lf 1302673)) (node (lf 4362575931) (lf 1117002666804314170) (lf 4362575931) (lf 4362575931)) (node (lf 6376087639) (lf 1130525564072607792) (lf 6376087639) (lf 6376087639)) (lf 3178773)) (node (node (lf 50029725442067) (lf 8855392004271011168284) (lf 50029725442067) (lf 50029725442067)) (node (lf 40136939708425) (lf 9150539933640156676168) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704486) (lf 936849886690279432) (lf 130857387704486) (lf 130857387704486)) (lf 3211591)) (node (node (lf 15235080355) (lf 117661166649416) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 8855464093750886432854) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 82468069965846) (lf 132507192090855) (lf 132507192090855)) (lf 3473789))) (node (node (node (lf 581639) (lf 125351036928011) (lf 581639) (lf 581639)) (node (lf 1499315) (lf 1008926174841880620) (lf 1499315) (lf 1499315)) (node (lf 16711885015) (lf 1130525562596212762) (lf 16711885015) (lf 16711885015)) (lf 2056413)) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (node (lf 106115691389105) (lf 136354475212858) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 1130525565414785092) (lf 123710025212113) (lf 123710025212113)) (lf 3490077)) (node (node (lf 1286173) (lf 11543199788) (lf 1286173) (lf 1286173)) (node (lf 5973286921) (lf 8486529204579442917448) (lf 5973286921) (lf 5973286921)) (node (lf 61030211084363) (lf 7969930263337716285448) (lf 61030211084363) (lf 61030211084363)) (lf 3342673)) (node (node (lf 10847144907794593103878) (lf 16643981388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080987069898670280) (lf 137998776573974) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 936833390257684506) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 954848892238331932))) (node (node (node (lf 352267) (lf 1117002666804314119) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 7896107283534492270646) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 138001058660388) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1157561459784024256)) (node (node (lf 10403111059) (lf 981870486714007580) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 1080969471202000960) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779)) (lf 3244331)) (node (node (lf 2214846491) (lf 119858981978166) (lf 2214846491) (lf 2214846491)) (node (lf 1053962173398212802) (lf 123159932780620) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234498250) (lf 999876089398591500) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3342687)) (node (node (lf 128654404575370) (lf 125358956118106) (lf 128654404575370) (lf 128654404575370)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931)) (lf 14630871130))))))
set_option maxRecDepth 524288 in
private def p30190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e0e04483849f0314ac5ee4f7f830206146244f7d8bae14b45ee4f7b807601a27bccc970a6a33827bbc7b50d553b2676482469eeb3134732c53518b11e7630286591cca1e727b9cf6f0cdd3dc630e8eaf1edf196473287c49edb014404e46f180fe01740d78f4903ee1bc47b5c7b50df93ca679486f29ed301747a44f6782fe058c05c80910d661ecc3544f6580a602827b1c083009602727b0c6510b562b8a7afc65f02e93d7632f804b02f13d1e1dc8f469eb70ec41da8ce08d271d1c05c86930d791a4637786f70d061a4434e87451e553d663448f578d6e02e2791cf230466194c7928c4f194e32ac5f683b50bb22f3457281451eab02e435986b70d061a2434e87411e573cac0364f538f4a1d027a8c6f70efa1d127a7c05d00be32527a6c07f0466194c3288f4d075617645ee8bcd15ca07cc123870d0d061acc37780b91e9205146264f4d8ca632646718f49076a1bdc3488745065e0ccc179841919d20efc26d4f4b8352080a7a4c1af03bd3d1e0418f458ca619441c24f438cb6184c303829705d60b327a0c2f308520cd279fceb51e7b00bc1014f3b80ba19440ee8ecf0352080c64f4f13876a32da766c56b05e611ec1bd4c31810a3b32343cf131dfe3b7c66686871862328278cc0f301fa3b4c6274c31999a3c4c343865b00fe30c417582cd059e09c4145817d032a063478c4f39944207cc4d04f3780d2000c08a4c7b88523312618cccd1e261a1c65848f181120ee406646879dfe3b7c032865f0ca6194413e82d303ce030c065817d032a063401981a9036605dc1c48c310d0e31a46288c1118fa327c65f8cb902c611ec10688f08d0f016c7928c7b1e6e1a1c103820918113cde1198c711832316c67680df02c60edc7904c7b8cbe05dc3298c0d18f6313c6338ca9195a08440b1847b11e130c60c880c31dbe30c461a4f359e6202e2346c68d01712c8e3d286ca9643194459185b516413cce2148c389e3308cc61c8c6b18a6016c07e80df022a3c64798c6cb1e531e9435b468d8d1a1ae2789cf291e253cbe34887129e5b06140c38c449e57001c1974f298366019430786070a7607a2793c56b14053c9603e807f189d3c8e07180db17f53c563d986c69e273c4c03286131e2a079a790c05b1de13c7e02d803d01b23c7603480b91d8b3b1434e4f1b8852046278ccc391996016c1db80b89e2f019413e81e694c71e4c36c4687846e01fc3298651076215ac53181f70dfa1a1c35a80b901be312423d8c74986300bc76980330ca61944065819503220e2461b8c31185a310462282070ad611ec5314f138c263c4c78ac27d04d13c4e00f865d01063c441138ebf01413c4632881bb04053c3e16f8f0d84fa0b32346c68d0d9a0452785c23100ba02e476586b705aa1a2416686f304e20772784c2d504e20b32783c18502293a1e1228e8703b93c163d986ee9e071ed436a4f0181fa11ec0a54eff8cba1944114822d1dfb021c0da82029df71ecc39e474d8f6a1ad2004c14b0daa1b64343868d0d6a1d3405c800906ed3be60ce80b91d8a1b8277bc65302b302140ac4ef58c26181c0318065052e3b02779c0bf04a53bc605c8eef8d661a0c370819e9da7063475a432981be3b4c02e819d0dc21b9434186890d661bbc35080b903be01c41948ce69ddb1b34775c7930de93ba608a80691dcf1b1c3d9869c9dcb0aa41664ee38dc63b863da86c0999b3b841548ccc9dc30b3414f8ccc9dbf194476ec08703fd3b6e34886f69db30afc32c478b8f761e2a76bc6f701721a4435d4ecd8ca63b3276ac6ad0d121b0c0854ed382fa194c0bf818118c2311c768c0851d993b3e0d781dc9d9b03fc0ae4ecb848a3b2605c8ec78e1a3b163d986b29d870ecc6734ec1818e0b4a75fc0bf05a53af60328ebb8366079a75cc2a10c913ade0278e6e9d6b194c759c08502b91c7632885cd01960b3a34cc6990e3906fe0de81bf0c351a5e34b87ae8e5b1cb416e4eb182420a5a757c6250cdd3a5674a871e9d5b097c135469b8d361cb2755c62f0cdd3aa61f88e9c9d4f0b7413c8ea58e5a1c5e3e387169d4706541684ea1855a09aa74fc3f108a63a7625c84109d370aa413546458c3a191274cc63508be19dc155864a8f431e8430247638f5a1d8a74bc7710f021c9a3b6c7c70ed93a563e387a68d2b1a5438d82788f33094406643e58f8a1f1c3cc43df87be03041f24e938a3e19942074e918c5e09da747c62108860fa42034e8b803a00c418f4d5f9d16357c1a18d589d1b19d43274e8b86b20d1c6ab4e89848e3a1e37787b30e193a1605f80c109ad3a0e3a18e818f261b3273fc0c5019200d273ec6590f061eb43de41b9836e06e430d4e7b8bda39e61e180cc9cef182430a84389ceb11ac3274e7380c203ac03b4e718e7a39b63d98754887b10f4305843689cb139426f866697fb2fe423d8bfc89ab022417c8e6c89a3135406584d09cdf0184076836300ed39b61dc83809cd7196416d87b90f761cba734c1d7039e00d2733c4a306ea163423f86590eda39963e387b69cc716341ba85729cc31964384879b0f7d397e251837509050f661e883d9019939763368e5b8f4e39663e387c49caf19d4153846f0c952eee30a860b03ce15025d4cba9088a2eea72ac61d0c521912729c3f507ee00d2728ce510b1e2882728c1d312e5393e12e82bf0569084e12185950425) (ReplayFast.packedGroup 6 0x1064268900919aa402e2708cd708423342804c34519a1401e06c900580b201c2801c6d50f6a1b8c0cf4f3785aa03643b9817d00b240142db8c4d00fa3f6436386cd0f661e4c34e86b9189602e479b8c791ec700f40344f3781b202fc061805900d200dc01c8c0b1eda0274646821f1f35322601c8c8898973d8c80145b781b21dcc0be87010b6e314479b8c4b1fbe313c11a8ee89e6f03643b9817d0196016432881ab1dd23cdc11c877d18c21bdc80445b782fa1c0480380d900b23f6436387b30d3a16dc608803900d11c0606c82311dd116de02c817d1fb21b343c986f50d8e1ecc34e80d9019619442db8ee900d208e4002803d0e0240260f08f138a521732644c163011d1c066578fdf191116de02c817d1fb21b343c987010dea1ae403e80d9019602fc32881af046a02e40f2852904a6173410281f71fe216dc0ca8cda998305f4065865118fa06bc11a80b903ca3c4c29485cd19814016802865f0ee605dc803c05902fa401c7ec86c70f661a7436687930dea03640be80cb00b219447748069046208d411c8005007a31f40f08fe90a521734657500781b21dcc0be8ee9046208d46288fe9189d40163b9815f02fa032c06180590ca61944626807d01fa3f6436587a50dae052c8028385192d401623d9003993a06546495001845e32d27ffc3ad19c93eae02c8faa9ffb0ebc1d9838519c13aee0638eba9ff70cfc1974ff98a5207a2795c0cb00b219442e68529187e0d2c7954ff38186194476781dd1e973d2c6334ee980b23cdc3be86f703ba00440028ee89e6f016435286cf1e6d3b0e1db8ec29e533ca40f14c6398ce3f7c63147739fe606343b94ff79fd2300a7fac3b3187d3fce0c680591f5231b406c80690d3a1ecc363818d031e33640be8059185603d408b842919a13fc611a81af00fe194435c86f50172079429485b70b9a3b0c6794fef96461b5a77ec77d0e0531f63288c7d1dfa327a7f6c27f17713f7e0da8fde8e731e9439c4feb8d7a0ccc3a3c72b0e8d3fa60418651043a07fa7f3c6b5017139b605c83cf1cda1aca360c6c102153e563298f95022a0214079815a9fcb021c7884fe381ce094a7f0c15f02c63db46094fdf8ca2021c10d82009e2f06cc78b4fdd80b20344047806b1fb73b4c3564fd981fa04527ebc18d059d3f5630786070a753f4e15f82da9fa3062475782b71f9f1f247e6c7bb0e413f2e02c80d90302067408a8b230dc93f263c9870087a3197c329865b09a2136c1e884f48873197c303865b0ca2184421c4fc78ebe1cac3584fc581ce08841294f6d81063db2465c65f02ea1944465895b18423db607382211ed93f0e3d587309f8319643d487bb0f713b1605c8ec500d53efe00e804b1f7b05ec0ad4fbb8bce172234bc6970ec92ee616f82cc8873107c25e843909de2ee27d7c2a904d13b663e4876f8f761dba396cb230dfd1c7e7d3871f0f8e1cb23d5c7ad0f5526d635d80b8902331543b9cc3118751d866188c528ba71eec3b04295852a3b94215c61304d50a56328865b085608ec14a89b5090b0aa4173429598aa30c4328899f0c26181c15f84851f4e261c3b98294890b19444cf82bf0d3510ae6368c5517c219444cf86531406196c1748cb5136a0b5c661842b040a3ebc651820b0ee61c7c3e387b71db110ae65a8cc305ae037c62a8c311876060432986511406204c2e98ca3045e30ac07a87730e52121439a87cf08551dce328899f1f4e0a7c4c3442b8cda19c4317842b09823e322e9cc55186219444cf88150c26181c0f782b90e521cd43e784850cda18bc788829b130d121639487350f9e1dcc38f87c70f6e194c3288a030ba60edc1d8866f0bfe12122e9c2330ca22f844cf86531406204c4088ec90ba63b6676c84a313b53ee61c48cd29f6f080c651469b85b61a6c38f4fb58b9e171a7d9cf8519a53ec666983b119b53ebe042865103fd3eb60c682d29f570d5c01f806c9863062c6184fa9807630aa7d3c25d056d3e963e387c51d5d1b0636087b50d3d316e627856b18b52ff65fe8be698bf05142618c5e9f433e841678ee50cb608ec1754fa38bee17227d0cee50ca6181c3088191032a10fc665896b097e25a27cfc0fd1f193e761de80cc9f3708bc1188c8a9e370f0c26b4f1980b632b46538f1903123c6a7ccc05b17da329c1a580709ec70ecc64a4c2381ca3d8a610cc23184230040b08c04984305a40b18c209847308c6248167180d0a9e15782a705991a2634482d29eff3dfc616817f185d3e5e0be8c6702fe06046278c3118693e5608a80fd01ea30823a6c1f701721d3437e46fb8f661bea772c29f1dc91a2614e82ce8d07017411980b90d6e1a2437986b30d061c347a48ecf04e20b3416a85ad04913c2e043865103fe080c10281a91e153e4e05c8f8f9e523b3a7bdc7a50de53cfe0c8827f05a53be63728ed38f4a1a82612c05d1ef501e666682330d0e3e3c7c980791da60644618827f189a0b3463282d502fe04945f58c2500b2058477c4ed38d0e01e47c98c331da6060463240798ca201e403e807f189a322c0c68f3e9f27037c6324ed38d0e30cc02d8ccd1f1e08cc05c86b30d6e1a0c34486e10d963194769805b022a09c41668f9185aa06927c7c3b519293e3602d80b91e620462769c0f301fa3b4a7c5c0e301713e263e3871e9da73b4c6264f8781960b4a7c2c6530ca2)) (q (ReplayFast.packedGroup 6 0x1dcc03c8fe51e4a05f402c8245032e0de414d8cc305023aea1bcd00119450a6e7648ca3040e3202122c0790ee63f94792817d00b20de478682d5048a08bc14d80b8848b01e478682d503223f940be8067186a09147cc437980f206447f2865b05d60b341388379045e32821bcc77300f23f94792817d00b202e435986b70f661e9434e87410d963cac7ec8c5280f316dc0c8807919250a6e763824880f31a3c065865106f2173429485b703220a6c03c817d00b220446368fb719b201f406c86f5183f0ecc668468f819619441bc85c90b6e064414d80790ee6197c32d8c1f046208d44088c6d194632d47f485e702ee3054278868e983f16dc0c88c928d1f058c46e43798b6e06441bc866999b608e464943798b6e064466d85b703220a6c66c8c1f0b6e064433483790d1e324c62681911f6d31361db817d00b201f405c86b30f661c340c886f5018619446518cb503fe08142d682468d1f16dc0c8877318a90de62db81910ee60de462a4669876e307c3b9817d0196030c02c86530ca219a414a8c4d0d1e3c9462d80b907121adc7ba8c5905da0be43d28c570e823fea347c77302fa030c02c865104063fa40d48c0500f6399437a4669876e307c0be805900fa02e435987b30d3a0de43348f6318c519a61db8c1f02fa016403e80b906f21acc3d986a90b6e064403e80c30ca2328c0ff8fe9040a322460a4379876e307c0be805900fa02e435a87b50e921bf436a85b70322032c06186530ca20e1403e83b702fa194c3288c6d19263edc5f08cd308f615ac56b81f706f20dec15882b30cd21a3a60fc5b703221b6e06c8c6c8b6f0a6c03c877302fa01646168c33188a01f404e8ff50b6e30d436d8c47047214b437a80db01a23fdc61b46db80f21dcc616829b188a030c06586530ca216dc61a820300660e24620847b18663fd404e807d02fa016432f865b0b9a172429486db0dea08c461b85e709e227f237aced703bd16de03c829b188a3fd4619809d0ee630b403e817d0196016432882350b6e311c2e685c90a52077c37b877d0d7602e436dc0db01ba30dc2f38c428b6f01e46198235053631147fa809d0ee630b403e8bdf02fa016432986510b6e310423d856b15ae19a415882b3185e036405c86b50f6a1b5437e874903ee0de41bd868f8b36004c17a82f70f3a05940a545b78ee630b403e817d0196030c02c86530ca20e2461f82ed05f214d461e833f065e1d043d286b701720364617429b80f2064c0ca8c3a813b030c32881a9035e080c61a4079813a01e4636409d80f20b6463a829b013a1dcc0658651189216dc3478231046a08e46348c6718ee3b7c12685c88d1f1dcc624807d02fa032c06180590ca231ac16f8c6901b61a3c63b85cd0b9214a42e782490e1e1e9437981df1e923d2a347cc69076e3c2c3418c66853701e43b982d90536312216cc19518d90a6e087807918ea0b5404e80cb0186194c30986070ca216dc14d82d9046208d411c8cb51946336c1018fe90b9200cc60a85e707123354669839108f6274a16cc6f504ea09cc7db80fd00b21a3c0ef86f70efa1d1436d8cd3075e11ec16c46db8196030c329865107123344176842907660cd2347c0cb0ca214a42e6852d19b50b665f0807d02fa016435d868f0db602e40a580db02be0b1c80782d9002e1cbc17a82f70e231eec3cf86048deb3edc0be80590e221bd40ee47118196030c3298651046208d411c8cb51946336c1018fe90b9200cc60a85e707123354669839112f116de07e809d00f2032c02c86530ca20b3413885b718e211ec3888231046a08e46348c6718ee3fa42e48c070bce31cc1c889d28e2301640be8ff30deb1bdc3be86cf1fb116de0be80cb0186194c328838918de00cc21482030232319c36682351dd63b3a04ecc6500f33cdc803809d00f216dc1388bb9192116de79b9007013a1dcc62680d902fa01647ec85af8d8e1ecc37081a480f3401c79b809d021e032c30786070ca232347a18079065315042e642458d421e9437281a4813b065406c80590b6e1bd437286e70f4a1e4c35086cb0de61ae4388806902fa01640018117013a32fc2148cb6813b00e40028001006e03640be80cb00b21944118809d049202e40ef815f0b9e16bc2e48328813b05f406580bf018619441188245049202e40ef82050b9e16bc04e85c9183d1bd60be80d9034916de2db8271032a03643b9817d00b22ee46298ccb01fa1bd463f8f630d3a1ecc3638c7b022d1bd63b98c5300fa03640be80cb018601647ef8fe119423bbc11a80b9075e3d1466345b78ee605f438086f518a2314c16f85b68deb05f438080d900b201f407e8fd91f961b1c366815f02c61ecc3c985b70d3a1ae437a8f6319820b7c8044f6380b23d8a804cc131eda31fa801c0fd00fa400c0a450078ee6197c0ba90089e6f0b5479b8271059a401c804500b8ee6315407e807d01b2032c06180590ca61944035869d0f661a0400b82ed0712334c1798cd0a0134024805900f817e030c01b8039013e3052805c77318aa03640be805900d61a843d286e5201d3ede0618651035206bc7db5009a01233543b98c5501fa043c0cb80d902fa016480581170d8e1ecc370900f833e40360b08c2aa017194c20c900b09a1401e3b98271059a315407e810f032e03640be80590ca6057c0cf86e50f4a1a843659007022e) (ReplayFast.packedGroup 6 0x179c66d8f8519a632a465c82cf01b608bc16a82490e261df435d80b907663382732c6530ca239947c186511cca1724763847b006e197c32d8cd3059e3f847c984f110b93f8632d865d0bed3e4e3cc82df1de93996763847b0cbe181c32d861107823384732843f033a10a42788acc99b719440438203004a1974328808703fe080c06681b519b53b1e0a081471d8e3e4c622803719b20b4c167827105aa3f2c63a4fb98b9e09227ccc02701993e4e329865118c211ec7638147028200dc0ce8cd305a60b3c13882d51f9631c2763cec719b23dd679f8cca9e8733c403e83a51e8632b411a8f929e8733c41d2807d0272197c7858cbf1fd230740bb839111ad3c367c18cd29d9b0ef430786070ca20b4c2e6828b0a813b1e23d86530ca23184732ccd31e7e331a66dc0e9045932961de860f0c0e19440438f110651318604483c10709316632885c9196e179c6714ad58c22181c21f86530ca2336461d8cdb19aa30542148f4715aa2eca36dcc1d1e8e33c2038ccd919aa305423d807080f332b46068cab08f63d1c6544037806e036c06c807918d2399436d8036989b001c0354c3d9e1e32823b9cfe519411b5635e80b8833b311423d8c40806f00dc0ca819c85b33f94651419d833a334201bc2d9006e01e43b981971e1e067466242d9833a0644668419d8ee601e47f28f2502fa01646268ec7033a31846278f43046e02e20cecc4d00f23f9432986510daa067456b82d9032a328c66d8ff315ab15ac66942d98ca61b54328819d15ae3b3462687730c1e181c0cb8ccd0b6a14ec56a419d8daa3b340be8c3d033a065416c9003187506767668ec7189a1dcc03c8fe51e4a05f402c8197199a067405c8237194a03f461a419d833a30f67668ec7189a04fc7ba8195194a3e6236acfe11d9a3b1c626877300f23f94792817d00b230f436a80b91e1a194c30386510c2210fc0cb8fb919991b5676680370ee601e47f28f2502fa1ad43da86d5029603f462c8c3a987b3f847668ec7189a1dcc03c8fe51e4a05f402c8147187a02e46528f0d832a3c26651823719b5329603c8fe50ee605f406580c300b2194c3288197199a08dc61a8cad085211ec7ad8ca90d9a0e243c982ed05f21d0c196833f194930f60be86b30f661b840ce819f05b1067635b87a50d961acc3d986e11d9a00dc03c877302fa01640cb8f0f18d630f40ce8f091fb130f67668ec700f2032c06380c30ca61944622847b18820e2478682f918793b367638c4d0ee601e47f28f2502fa01640878191048a328c66d823701721ad43da87491fe63b346694ff38ee601e47f28f251d8e05f402c8c4d19b6328c11b80b90196031c06186530ca23fae1c48f0d05f2333a7f0c141027a3dd40ca8c4d1eea33340c880791fca194c30386510c2210fc7cc8fb9846e30d465684290b762eca7cccf75032200dc03c8f0f1d8e1dcc7f28f2502fa016405c86b70f4a1b2c61c8f5b0852332a7bad00d18d93d0e7638c4d00f21dcc06580c70186194c3288f4307123c3417c8c56984f319c0b08c269eb7016408b4f55819602fc06186530ca20e1404f8c1908f630727a5c01f03d13d162148c409e8701e47f2877318b70a5462d8c609e6f15ac1bd4f2b817e030c04f4f0d8d6e1e943a082ed0066016419f8ff9065d3bae13881e69d8f31341da8ebb999a336a626c0370196030c32986510b92179c62683ad074e0e146744c4d806e01e43b98c4d18aa3c3c6294c4d989a31b401b80791ccb3c3c6354c6f85b231d2626c34b006e032c32885c90bce173c2e6852900b2313425e8195048a33546378cc1865e322639e8c7f8f6631ee3aa83ce98df001c00a900a989b00dc03c8c4d19b2318e7878cca989b0d2c01b80cb0ca217242f385cf0b9a14a40be805918de064463180fd189931be06580c30ca6194466a83cf0eb21e943a0832f05da0bcc7dc4c63806e01e43b9819718b33c3c61c4c519da61d62626c059189900de03c877302fa032c02c8651006e314465a8191032a1a1c61b8cbf0b9a03f42948cb706960ecc626c429022e3a0c19945b7869616da347cf8519c116de02c8f54806f16dc03c80cb0ca2173429480370ee63f94792817d00b20b646338c6d18de31d4117819106960ecc61780b908523faa2dbc03700f21a1c636403780f2032c32880370b921a1c2db85d719b516de03c80cb0ca200dc2e486870b6e3f943288f39194516de03c8fe50196194401b85c90d0e0de40658cdb0b6e0ec47d945b78ee601e47f28f2502fa0164764429b9eb6339c1d68cee848b33640c98c3a806f09143b980791fca3c940be80590cb619742fb829b040a16dc11782090d1e065460e80371e8e1a7467687b31ffe1a9635980b88d1f0a6c2db8209040a00dc14d85b7041208bc32d865d00f217dc3b98fe51e4a05f402c869d0f661acc05c8cd1075a3054038cf4719a500de05f80c300b201c4034834b006e028460b45b780f209147f28cad032a328a14dc65b0cba01e42fb82450b9e1dcc7f28f2502fa01642db82291e8e0a6c6568ca7195206541d683791d910a6e32d865d00f217dc7f285b704523d1c12285cf045e1a3c0ca829a8d1f01e43b98fe51e4a05f402c8ce519da0eb476445b780f2173c7f28fa106f20a6e02c8cd10696091c38980710efa1a92122c0cb0186194c3288ffd0b9e196c32e85ef097a))) (q (q (ReplayFast.packedGroup 6 0x1ecc3aa83450d0504fe0388067077e00dc09f837319a60b3c16f8cc686e701c41e186070c1e151475d80370ca215ac57185351ee904fe03883c31d76019c11b83bf074601f401b8059028a02e435b87a50e821bcc7f081af0a6a337c0f28fb919a5019e03883c3027e019c7f286871945019e03883c30776196c32e813f0be60d1475d83a30272183c303854500ce0dcc0a286ab0dd714d40ee8c8c8d573d84572437386e6050e11982391919019e02c8067193e322c29a8f22827f04fc7f28c3d194504fe03883c31d760efc1d180c500fa00dc02c860f0c0e15143558ac30dd604fc7f48c8b0472050c7cb8692827f04fc0bf8c068dd70e443754ac38ca232a47bc8cd303fe3d84167824d15c91bae3288ac50b6a2b0a355c3a300fa00dc0a281410dd61aac09f8fe919460b3c16f8ca0827f01c41e18ebb077e0e8c606813f18151bae03883c31d760efc1d18ca9192e04fe11c813e8d5700e41c880910d561ed43ab86ea983b0eec6714c1780ca033237bc60f0c0e1944194854518e231dc632856b0ded30466338fe9180d0ca630786070ca20ca2604c35107952b3e1a4834519d6138467446eb868a0f2a1c2c089077e0e12341ccdf0b5a0f3a1b9c07d00b202e41b986828db7326c2708c988d07021c35987b30dd619440ff8203040a06a40da8c79007a071a1b9c08700b2194429a820303521bd209fc08700fa016405c86511fbe3fa40ff8203040a06a409f8ce10d6a1ed434286b30f661aa403e80591906305c01e8372827f01f402c80b90d6a1ed434286b30f661aa4341803d0db6325c60582f3027d1b6e02c8ace8d071ad43da86850d661ecc354807d00b2321460482f3007204fe09f808e828700dc02c865305e614d419a8cdf083232ac03cc3bb09b501c60a180710d06339403c86db19b23d0c35dccf30d7608dc1da807d00b206bc567c5350de91b6e06880dd0db5077632d865d0ca20f1c2ec85f30b6a2b9a03cc14300e233cc67283b5195a01e40ee8cd880f301e4341c0710d06036463a46fd8a562b8a37bc53515c51a0e0a1807119e633b41d88cd903ba32b42b586830d77327463186868d07050c0388cf303ba32b403e81390ca21aec65f868318be267a35dc0370dfa0b3a0eec07d006e016432880871e22327410182d3047206a413881dd0dee1df435d8f4301710dce7b2808f06e604fe09f801680e3050c01b8c1d18222b3c06c80d101ba01c47f98686959f2b3c0a18c1d18223aec11b80891d86061c03e80590ca6194405c86b70f4a1d047fd868719a232bc8018cd49ff7050c761807d030e2b3c60e8c111d7608dc02c80b90d6e1e943a080371d9e3fec7ccccd51e1e3322608cc1d006e3e6406c80db01ba30447f9cecf18e53e6656781431d7608dc60e8ec3030e01f402c80b90d6e1e947f98ffd0de61d0404486530ca232bc7cc900387720e127fecebb19a232543418cb69fe7050c761807d030e2b3c75d823700b202e435b87a50de61d0460e80371d9e3fcc7fdc037195e3fe66688ff7859e3fd616f8cc49fe73e646714fe1806e3dd66498f75059d3ee613882d29d9f022432986511d9d3e6611b803700b2326466a81af0a6a0b4c13881e49d9f0ee40778f99071132be02c83450112194c32884bf065a0bb41c34acf8ca230740a18ec3030e01f401b86070c223aec6578fe5194e328c16982cf00f209c414582d5186a10fc63380fd08523f2c7c681410b762b3a657ccaf1d9e30727bac2df19213b3e329865101123b3a7acc6510b5616b47b0814112ad32be60e81431d86061c03e8059195e322c651823900f23d64365803705a609c478c8c351e7e328265ec50f03b130466088f47197901e604480370ca2033c06d80d101ba01e41018025019a0ee465e8fe918353d9601c80929d9f080c0198386983b050c23d8cef1d9e32a411b8ec3030e01f402c8c1d017203646384c1d828611ec6778ecf195208dc0c3803700b21adc3d286cb0de6334c169827118c2307464b4ecf828611ec6778ec3030e01f476780db01a232e47f48c189d9f016432880871e22080c64b81a904723de437a4c6180b23b3a0a1c6530ca231840a14c879da61bfa124c3c11f09050e0a183bd049233b403e80370ca217242f38cbf19b632b47a1822f0ca217342948ce503f3036c1d685b6828709246768cf1074a050c0fc8cad190e3d0e0bf8c74990f19442e68529049233b401b8cd905a6321c6728cdf874a01641798cde9d8f016466fc345065d07e632885c90b9e092467880dd1d8e01f401b80590cba021c78881ff040632741028025036a03341278cbf045a08c47648099027623420a1c24919da33c406280c119ca0bcc1a28cd9028632b40fc8f751e591bbe76786ef0d221c363d985290e1a3ee42e341f9806e0b3c1698345049233b417983a501ba3b1c03e80590ca2321c19785290b8e173c0fc822f197e1bf616f8cca83f30e9405c86b30d6a1ecc3da87550dfa07e2643c27119da0e9406e807d00b21d043a187a50f261adc36680b9046a327460ec28b1fb206720a1c03705a609c467880dd00fa01643288f11040632740d481b5190e00f4036869d0f661a0400b8143027e3d0a0fcc3cd06ea0e2c1c881f919be3074732c2051ec9304606d80d118211c4e06d83b30a5e16da124c47b030e01f401b80590ca239941de85c90b9e) (ReplayFast.packedGroup 6 0x151445588ad0199318e3288fba8dd70dcc66a8c9300fa01641dc83bd19a633443348ebb05e614d405c86b70f4a1d041a5832e86ff03bc626437386e60e8c1d383ab0652339a1b9cc9306e6019c01b865318c6136c19484191d763344329860f0c0e19441a286eb0a6a151439e837f179531962d58c7a98c7019c03e83c3077e334475d8cd30a6a0bcc66f86db0e7e317e3da8748989b021c06646eb80b20d143754c3d8752339260ec05901721acc3d9869d00da001437a4ae78ca2021c0ff8ac5849e03321b9c37319a11b6e79b837719460e447f48c1486e7019c03e80590ca6183c3038651074e0d141b983290cd2151466c8c931d76061c36d46eb865a0ccc17682f315ca3de46774373868a0e9c033807d00b2194c30786070ca23364649818706e63aec33485450db714d405c8bcb0d660dfe2d58c7e86e70e9c033807d00b20f0466982f306e614bc66f43738e7e1d043da87a50e921adc1bb80b9072208d409dcc151fd2328a038c05906e5019e01b807100ce033c06c80db01a203746368c69180e0b3c0418c7305be0eec36d40678dd604ec3298071006e019c26b84db06fe338c27086070c2210ec79f8cc4958700dc167865b0d120baa375c06700e2194c01b84db02761bac37b8ebb07563f9420c807d06fe0b4c138828b18222aee6538c3f046e3e7a37bc3c7006e196c32e86510b9233441678ff50bed1bae1e3813b00e200dc03386eb1d760dfc3418533878e196c32e85f30c1e181c3288533196d1a0e32984d709b6197c30986070cb60b3c16984f505be10c414b437f82763342124c0b91e62045a0eec65b0cba19447d1413b80e2194c01b806709b6106426b807d00b204ec0ee868304923aec34383b5196a1bdc6368233069205fc1bf42498ca601c401b84d709b601f4303865b0cba194430885c90b9a2b3c29485f704921384608843b1d9a32d480081f919a51a0e0ee813b00ce01c403e80590c1e181c3758ebb0a8a0ed434181430e821e9435b80b902fe0514632853513391bde66a84e119ad1bae033832886ff02e435986b70f661e9434e874106e7313419641dd8276194c038803700ce136c20c807d00b20e9c1a283731fca1aac75d8687194632d411b85d9079e1d643af87a50e561d0435e8333017205140ee4373868a0e9c09d865300e200dc03384db083201f402c86f71d76050c375814501720dcc1bf46eb8c0e183c2a286eb15851bde1a280590d5504ee3298071006e019c26b84db00fa0164303861102763e1437b8abb1d760a6c5678237182202e45738cd3158a33a2608c13902fe3dfc6368c0b85160b4a573c2f300ca106401b80590cbe196c35b87a50e820cb419a8337067e14a40f4801f005600cc60b80ef09ea3374227831e959f3f9432984d709b6181c3088cab19462b1627082d3051610ea55dc6510b92179c7cc46f7827600dc329807100ce3e147f284db083201f402c83a7068a1aac75d86f719a632a4169823718e209c4145817f1f3e310237bc05900ce01c4329803709b6106426b83450d563aec1d383c700fa197c32d865105e60cb439e87410f661e943aa86b7079e0f2c1ba85b30172051455d845509e91aae1d386510b9217342e7813f8a521aaa09dc06700e201f401b805906523aec1da813f158a1a0c3a087a50d6e02e40bf813b1fe631c209dc06706523aec1da807d006e04fc562805900e21a0c3a087a50d6e02e409d814502fe1cf43d986a90272197c32883710dee3044045803901220dd40bb89048d070ed4329803709b6106426b80590d060bb41798ae51ef22b3c1994ae58ca619440448388958b08dc11c8669059e322c64c82df010e03bc36dcef501991a0e1da8653006e136c20c84d700b20cb419a83490a6a1b6a09fc06706523aec1da865300e200dc26d841900fa01641a2813f06fe1a0c29a8ac5046e02e40bf8c648d07016403380710ca600dc26d841906523aec1a2813f06fe0ed4303860f0a8a01f43418ac2958b194c3288f790a6a02241c48c8b0066080a561c3b51ec21aae644833286ff0ed432986510d6e1e943a0832d06660bb41bf8f78827f0d1403383291d760ed4303860f0a8a194c038803709b6106403e805905e60cb439e87410f661e943aa86b7079e04fc341c145017208e47f0413f8b9e16b4355406780e2183c303865b0cba19441dd83c31d76019c6688c1d027e32dc2f986870a6717642a2838f943a16d4510413f806e3fe4033c07107863aec1dd860f0c0e196c32e865100ce335409f85f30d0e32642a28535143616ac50e413f806e01c41dd806719aa0b3c16f8cc880cf01c41e18ebb077e0eec1d184bd00fa016432d865d0ca20d140338237027e17cc341868719a62f8465a84770ad617645738145056202e435986b70f661e943aa8741079a337c1c785331ee51a0e03883c30776196c32e813f0be63aec0338237068a0efc1d1807d0272016430786070ca21514341856b06e602e40a286fd8d5616b45734683806e016465c8f791e990dce35b87a50e821acc3d98755068a337c29a8c8d028f17641e7413f80e20efc09f814719a63c3c6634147828e01c41e18ebb00ce19442b58fd50df9051e09f8071077e00dc0a0814706e6334c16982cf04e20a2c16a8c711f9631021b9c3a300fa01c41e18ebb00ce08dc02c814501721adc3d287410d66)) (q (ReplayFast.packedGroup 6 0x16e602c8651193e322c11880b9183a1c3435943b1818a0d141b9807d00b219441d88ca3040606d46498cb5190208c401e8ec487630f0406080c5068a0dcc03e80590ca2400405c86b30d061ecc29487550b8e173c1e68cd3196a0e441c58ec9182a3994667437380ce00dc329865104760dcc03285bb07461a3c36d8c591d760ec435d80ef019a16e445846db8d1e0e8c1d686bb1d9e318c14d46bb9f0a33a2347c3a3074e0e9434745bb86e600dc60886bb06e63f94032823b00ce01f409c803700b2197c32986510b761bac16782d305aa09c414586db18b233343b9823701721adc3d286cb0dee03bc76780cd010622c40bb856b0fc231c40b18c188ee700dc6558c67186a03bc07e80cd1f96020c0b18c0c8db701f402c8ca70db608dc05c86b70f4a1b2c61f46f780b23f6462146eb8b76334236dcce7077a338a2ddc6bb06e63f94033807d006e194c36d82d31e1e09c414586eb18d633343b980fd0b7632bc26d8acf083208dc7c646eb8db60dcc01b82d3051609c435d8fe500ce01f402c86eb199a1dcc2dd8caf07760efc6558ce9046e1bda2ddc6070c2212f421f85ba8ee71b6c1b9803705a60a2c35d8fe500ce01f402c8c43186a3b3c11b8c410def02e466e8c5f0d6916ee03e86530ca203f42148bb30b763e32375c07d0cbe194c303865b0ca218441e183bd0dee13c421f8cab1886326c07e8429176607d47c646db8d760dcc7f2806700fa00dc02c86db0dd6318c66a46f787860ef467846db8d760dcc7f2806700fa00dc02c86db0dd73c2405c86b50f6a1d246518cd51d763b3c66e8cd28db70ef466a46bb86e600dc60886db06e63f9403e80370ca631d4169827105161aec61c86f7199a1bac26d841915751bae03e8059195a1bac11b8f348d7731d41b9803705a60a2c36d806700fa016432986070ca218441a287731872321466686bb046e136c26b80b908761acc22a87b318ca2d42642cf0f190a332a61ccc750ee60dcc01b82d3051609c41678f0f0db60f1c7f280670cbe194c32d8651097a30e42788ebb193617247c9824d116207cc4184c7599a21b6c1b98fe500ce01f402c8c7519c23c2405c86b50f6a1d246518ebb19ba3eca670ccd9190b0d1401b80590ca6136c20c86aa98eb1b6c1b98fe500ca019c03e80590ca6194463a8f0901721ad43da874919463aec66e8cd301123faa63ac3450db60dcc7f2806700fa016432885c90b9e12f463b8e6c8db70dcc36d8f0f18ea331261fcfd9187d1bae02c86ea987301f402c8ca1046e02e435b87a50d963f6461c4c758db60dcc01b82d305160b3c16a8c111e1e3f94033807d00b232146668c75195e0efc3b9823701721acc35a87b30f6a1b843a48cdd034a31c266ec2f31e6d3326196801305e60464620477386e63c3c3b94caf8d7632b263ac34500ce01f402c86070c2212f463a843f046e02e435b87a50e823ccc64cc6530ca23262642c6db06e63c3c1e18ccb0db60dcc01b82d305160f0c1e3865b0cbe13c46088fe500ce01f402c86530ca231d464280b9193607d45e14c9b8ca62b4a642c3c10db60dcc01b82d30516304402c86b70f4a1b2c6428c4101fa10a408b4c858d6e1e943a086b50f6a1d241a286db06e600dc169828b059e0304062806500ce01f402c865105e6337c19683770a5210a41c885c71e96300c12680a098eb1844303843f078e196c32f84f10ca630d42148bb08db7334463a837300ce01f401b8059068a326c0c28c831d7630ec1df8cd305e61b6c3a587a50e82321264dc3731fca31d4784806700fa016405c8c9b0d6a1ed43a48cd91d760efc66982f30db5326e1a28c7506e6019c03e803700b202e435b87a50e823aec64d8c85990a330a64dc4bd0ca6181c3288611087e30ec2148c99976616d41994c8580ca0a040f381ed005e14a40918419066531d61e18c8318ea3342641c18719b131de1e3865f0cb613c463b4c7587820f0c1e383731fca019c03e80590cbe196c2788c75017231de329865115a62f0c0fa8ca298eb0d143288c3d8d661ecc3aa8683178b14a42e388ad8b9e0f3a375cfd918891a0e35b87a50e82337c6694373806e0dcc37583a30d060ca466683b519c63b3c14d468387460f1c1d3868318791bae1b98037059e0b7c77a80670ca619443758bc5115a32640778ecf18c6033464b8ccd010e22c42b58c8a915b0dcc01b82cf05be22b46624c6b98c63322456cbc50dd60dcc01b82cf05be3bd403386530c1e181c1948ccd0a8a14d466488ad01de03325e2c6eb06e600dc16780670cbe194c32d8651078e1a0c2788bc311523e4c2e48bc50b563332375c6eb06e600dc7fb4c13806e0b3c16f8c6a8dd70dcc01b82cf05be1bac0bf8c6a8dd71bac1b98ccd006e0b3c16f8c91006e0dcc169827100fa016411c853511551bae01b8373059e0b7c1de86eb199122ae79480b88dd70dcc1e188ab006e0b3c16f86eb198922ae0c38f428dd70dcc01b82cf05be32441b983c1006e0b3c16f807d0dd608d42978cc705e6337c01b82cf05be019c03e873f0f6a1d241bb839119423fa460946eb806e0b4c138805901721adc3d287410de614bc763801503c90dce033803706e6335407786eb074622aa375c37319aa03bc03380370dd633641dd88aa8dd70dcc66a80ef00ce00dc0c386eb1157318c6688ebb1926194c30786070a6a) (ReplayFast.packedGroup 6 0x33541c88179184224aa1e8c0ef06e70eec066429398aa019c14983c3028e1944043820303de00dc32986070c222fcc6698cd5027633646688145072211ec61d843f08522de2149c651010e080c0128ae70b91051601780250c26181c308812505261a1c09140678c1e181c328806706e6316c6698c9319463aec2b5854519a207d429a814515c50dce62a83731905019e651869318b6181c03380370c1e1944308854517e6334c6498cd11d76018407585350ad607d4571847b0282336466189571eba01dc095843b07a11a4e62a80670c0e194c3088373087e334c6688cd9187610a423d89f080cf019c3498c5a8d43197c329865b0ca213c45e146938d1e1a4c0928cc68d27181c033860f194615143288c9319a23aec29a856b03ea2b8c0a08f5f12ad1a3e01b8bf280cf0ca40a3813f0b76019a343c127086916ee66a80e118d916e601b8be901c22fea09fcca3046a324a033cf2500ce04fa2dbc47b199504fe1d18f4f01721acc3d987550182051c12d85cf19aa33441a183ce80cf196c1738037024a2fca01bc13f00ce00dc169827d08550dce1e1832882bb3f5c7d682df052d019e0338ac3027d019e09f8067006e184c30382cf05a60b7c3b08296827f019c01b86530ca23154042815d006204fc1c38cd2827f019c4088c550ca6021401b815d01e6008c017813f06e602042db8c931fca0de434185b900b216ec05c4683875a33422ddc0590d6e1e943658eeb022916de03388110b6e16e60c08c6c8b6f04fc65a8067102231543298085006e05746158373184a1a743d986c70d6608c404080f300b202e408b83a3075e106426d8cd8884f109c623438987ae17da1b9c0d901b631a209fc067052a00dc02c86530ca20dcc62a88111d7602140ae8fa9006204fc03f82370ad6334c1c48cd107460ee41df85b719aa33641a281891d89109e2b58c348847109c211879c86e7019c01b865f0ca6051c2db8c5519aa021477b815d004616e403388111f5201641d183c10786334c66c8cd105e60dca2dcc533019916de06c80dd18e514ce073817a86e70d14214806b065a092e77d869c828f0ef4631413f80ce00dc329865118aa328c0428f3d02b901b602c80810d26337a033c06d01b2036c634806700da03646094067828e019c03680d101ba04fc66a86530ca2305475d8f471e4e334a0facc931d76194c30786070ca2151466885351795051e03680db196a01b4068813a827f01b406d813f077a318c65a413f80da037466a406d86e62b0c668806d0746194c32883ad1e1901b60368373158501b6668824b03ea01b40a3807d00b20dcc09f8fe506f202e435a87b50e92019c329865119aa3aec66e8cd305b30224801424b85b204fa0fac06d028e01f41b9813f1fca0de43288cd5077a173429485b719a104fe09f8cd08287183c303853c827f051c03e8059028619a405c86b70f4a1bcc09f8c931d7614d47a4413f8c0e050c30785450cd2051c09f806700fa016432986511926328c75d80870a6a2f2c37a81a90b5608041028ec88287051c0a18cd0828f05fc636414382860dcc800807d00b202e464986b70f4a1bcc02c852f1e91050e0a18ca51945050e0368cd4827f0dcc0a18ee5196101b6347806d06e6051c09f86870a6633320a3c06d078e00dc09f82d3028e09f4662414786e632dc0ee803705a609c403e8059078632546728231030e3c2c05c8f8f194d04fe668806d878e0dcc03386530c1e181c32d865d0ca207d42f9806d0d0e33342a2824b0762323429a85ab179501b61e383730cb619740fa85f300da0d14033803700b2194c65a814719063aec26d85d90496106409f414783ea16e47f28f0906e6051c65a45b9878e0dcc32d865d03ea17cc033860f0c0e151475d8cb5049717641d841f586e60f1c03681dc82870dcc65a406d878e0dcc03386530cb61974328806d1fca050c34385f3196a07d46418ebb19460efc2ec8cd30ad62f3a0fac37300da3f940a18687196a3c240a3c34500fa016405c86b30f661d540a38eba828701b401b83c30286320c6058f2c82870f041e1806d1fca0d141b98067006e016432986070ca218440a182d304e209f4145843f0b72092c11785bb176607d4565424b868a01f402c80b90d6e1e943a086cb1992332c1258f448b7732fc2148c368b7332b46548c3505e63c6421486d103ff1d1c196414387820d141b9807d00b219440a19001187a02e20a1c2d900db0d141e3837300ce183c303865b0cba01b42f9854502863aec1d885d903fe32d21d8c6530ca22f3c2da8bcc83ff016464685bb0a6a1a420a1c66902863332036c34506e600dc02c8651078601b405981871906327465f82cf05a60b5413881ff0dde32b20ffc0c50ca2080c0ff81a9040a3a1a036c37300da07bc1d88f9b046a32321d8c06d006e0ec41698271078201f402c80b90d6e1e94379824b18c2325a125c07d00b202e435b87a50e821acc3d98755068a19445e28cde80db00dc1d882cf05aa0f04062834506e601f402c86510b72080c0ff81a9036a081434186bb0462325c63c803d00da1a7435087b30f4a1cf43878cdf049614a47da46bb86e601f402c8cb918fa0bcc01e806d0d3a1ecc340801701ee30a2341c651018a0d1401b82cf05aa16e40ff820500b202e435b87a50de63b2c2ddc03705a609c40628f3b1919)))) (q (q (q (ReplayFast.packedGroup 6 0x3f41d7847b07223084004413b80ce0b7c167865f02ea04ea05cc0cb1efe07d432f817705ae3e5436687930d723fc462580b8833b197c329865b189e32b423d812b09de05d46138944827f00dc5f58bed046a15ac0ee8bfe813b019c16f82cf032a032c05f8fed1efe07d411d80810ca619446198c2d185e2f7c04e8c45033a0ebc129820503fe30d409f8235162a07dc56b82bf0dfe1c0c15982db0f4a1df439786f30e9e1eec0f2837b0f3e18ac17a82f70c0907fe0338fed05be0b3c0ca8c2d033a2f7c617823b0cbe194c7f481771806058c48588ff124a0afc1cb83951cd504fe0408651186a109c11a81470b9a310c29480e11dae0792033ccc3027e019c09c803704ea3f941bc881117e6334c6368cb500b6060404080df185603d40958cd703fe063c66c8423071907fe0338139102231b409f8cb501be334c040803717e60ac40c0805b1fca0de403280850cbe3bdc0af817b048a039466a80771cde0cdc20d8ccf19a202e4178842103fe1af2211c3af1ffd106e03283a3019909d609f8067186204e401b81f510222fcc6698c9318da32d40c082b10102037c1188c2b01ea04ac66b82751dee063c66c8c1f071b107c12442758cbe18442088cd718da30ac6498231006e2fcc0c081f50c1e181c0af824519aa39bc6678cd10a8210ec202852f08422e7a122c0df01023bbc122413f827e019c6698cc3006e2fcc0328fe5194604e44088c310256335c1c6814704ea3aec66c856b08710e3609c8811006e2fcc158806501d630ac07a8077066e31b40c0805b1fca328c66a85bb074a0e3414a81e70ad600bc75d8eb50196063c6688cd908521aaa1c6c05b04e20a8c08a825b0d8e173c63f4275810a063c1e842738ca2080a0b5c03717e104fe0338cd3010a197c3298651027e3fa4101802f1f7904fe01b8bf3056201840758077066e02046368139102206046498c3103ea0a5409f8ca30ad615942b68ebb028e33542dd83a501721acc35b87b30f4a1b843aa86cb19860e940c0803717e62f840958c2b19ae03d408a81170796067c139827508360e340b5879c8563021432f86531f7d07d602d805d18650776040805d006e19440a38bfb0b720e9405c86b70f4a1bcc0ee81e5035206bc1018bec83bb00dc2978bf680cf31540338fe51e4a07d46698ca303ba3aec2b58ebb196a183c303865b0cba19442f7853b19a2175c7c041dd996a31b406f817f006e2fcc7f283790ca21a0c668805f05e602e435b87a50e8207741de85cd0a520cbc19e8eb7199d07763418c6d02fe32d406f8fe506f2334402f80b90d721e4c3bd86b50f6a1d241798ca317c2196c32f865319aa07741e184f119b211ec350837715a613142b2856d071a0ac415984228acf06cc0ec44ad823e10ea0fac0671fca019401b860f0c0e197432884ad17e6334c6518ebb0ad607d4668853b03d214ac00f81b31cde32042908ccf0a2e2f5a0fac4ad006e2fcc0fa865b0cba17b4075865f0ca6181c32d861104b60b9c092812b09ea10ec268455f8a5616f2256c1f50ca2051c1e185c90b9a173c2948cd30d0633542dd8cd100be0bcc1a18cc088fb0b5c63980d7180d0b5e07080d3183507d60338fe51e4a019401b86530c0e19443088c8317e6334c6518c6d19b203ac1d7847b03ea3aec784856b115e1a841e38cd119ba1d2c3a487a50f6a1d0435a80b901a6305456a804b00ee049c19b8cd7086a107464c41f599b20ebc01b8bf31fca051c66a85bb19a231dc02f80b90d721e4c3bd84c50852107461d812719ad06c60ba809e80cf31540338cd30cb60ba463681f51f623aec65a80df02fe324c118805d17c201f430786070cb6197432885ef0a7a12b42eb852d1efa11f423b8b210dea22ac2b3855f05ae06c4317879c895b3aec65a860f0c0e196c32e85ef0a7a175c1d841f5998632d46368c93006e2fcc25685c503ea1a0c01b8bf301da19a464081ab0786037c0bf823100ba01f43288f130de919a6030866883eb0f0c32986070c2207d41b384d709a2064c21d4669809a01da2e2c3c303b912b6636817f006e2fcc03e8cd9075e12b41de85c519b604940cb45c5996a037c02e823101721adc3d286f319463d242978cd0895b31b40bf807d196a037c02e823119b20ebc05c86b90f261dec35987b30eea11ec2d4865b05d22f8432f865319aa13c43508b1315a6131416b862d0cda1f143e487c70f761edc390879f095a393c14f8a9e895b15942b682b30cb218140b2838d07d212b214dc337079d07d630786070ca20f5c0fa42938d7202e2122c3a51f1507d62a085c480cf019c62a4145806e2f9c1c9839118ae39bc62e413b80963caa033c07d00ce05f40658f4f06520a6c3348cd319263aec6688fb705e614d40a28c3b01fa07d42b58ca302763f7c6408043002e1a143da86b50e7e02e47a080d318dd07d63038c9301960ca475d8cd10a6a183c2a2865f0ca207d4571814102ea255a0a2cc9301960ca475d8cd10a6a181c30785450cbe194c087824518da11ec0fa856b194604ec7f4816302ee2522033cc5500ce07bc09d8fdf1902010c649805d05263ec4669807d0cd219440438203035233441798145187603f40c280170d0a1ed435a80b901a631b20a2cc9305263aec66885350c0e183c2a2803717e6019c0f7813b19a619440438203004a3fa432f814507a2) (ReplayFast.packedGroup 6 0xfac241490580ba1d147a98edb1eae00340ef48ff80a6027a465c1891b8522be179834b0f851b0e02d84290d863a0c08c48ab82d2023a408c50704e91f1e25b817a8f8b00fc19f87c3865e1f06125806a8f7f062c07f81548abf17542af44f388da13b6279866309d91bce06d8235035e1bca3dec3f9095e131c15847bb824610c409b47b983b2098413547b781ae01141cc80928ea3167c3a847b589d2199a3d9c19509b11eb62f3825a8f4b020c0bc47a38dde0c7a170c2e10ccd1e8605f82ca8443039c110479f84be09a23cdc2570cf60b9a3cbc3a90d151e5601c8351073201ac3c9cfdb01211e3e16f82ca8f1b16743c4c5010a3d17ae025809e8bd317ac2f486668f0f08dc7ab422180a208823c2c019013d1e0e12d85a504551e060ca83d084430884050477f832a39e23bec5cb0b921dee28382f68eeb0bbc19647738b8203323b8c5830df11dae0c880631f391d9e0cf80911eee1b8a3b2c4a708711d860ef8015065d1d7e1e185ca8ea708c429685d70b791d4628082f68e9f1a4c356474b8a0e15023a4cee102191d060b1819e8e271c4c085473d81ee042a39dc39901211cde01c80688e6b018c0c880cc83cb045c77681e48e6702fc167472b9f12108a394c29d05a51c8601983208e3708c429685d71d12077a389cf150d7d1c3e21481188e1b1014086470b822e3fbc0a5470982c2067a379c20900721bca159c2b30f391c1e769806a8e070bbc19747018d0a10e237ece7d0a31196632c83968def3b4c80246f581d20282379c1f7190e01a2357c08f0d5e125c0cf46f188721a1416e46ef85fa0bec30d46ed80d23b9c1c342998ce6193a148c2910c1a0a62375cf51065d1b9e0c38f208dbf017437a46db80ba22aa36cc0d31ecd07e604081f88daf08c4389406d875a01b2369c1851fa11a4602f86908d9b060478f46cb81ba3022363c3a9079d1b0e1d78f408d7b01ec7ee46bb83023d6a35cc1810e011ade1d38ec68d6b08d43784037806e2ff2034c05900d101be02c806e80d7016403545198c3e1462049c07b012507de03f81f6829701f40a5433180be0cc2197c05f065d023e03d808e865b017c196433580be0cd2199c05f0665078602e81e083cb01740f241df80ba077a0f1c05d03c5046602d8118822f016c08b411580b604521bbc08106ed024603d80908813188420444078c42101a109c2c504251ace3d687a08d571eb438d46a98f5a1e0a213c7bb084d1a963dd87068d431e943c246938f4a1b0a345c7b30d490e363d9838c8d0f1ecc3c746858e6a1cca341c7350e511a0639a870a8cff1e043b846598f021d9a302c7810ec917163c087528b771e0436f45b98f361e322dbc79b0ea116163e387888b071cac3cb45818e561e1a2bfc72b0efd15b6395876a8acb1cac3af449d8e561cea24dc77d0f2912663c9877a892f1e4c37343958f6a0e5224ac7b50e6d11f63da86ec88731f0c32c442b8f821962213c7b90cb1108e3db865888371efc32c43b18f7a19621cbc7a30c09005e3458016872b1a1400b438d8d02005a1c3c0fd00b63c1a0a1c17f02850e060448380814b020c05240a1810602820f3c06503cd0e0e044838286f702241c343798ca216020f5c06503d507a603281e883db01940f64203810e080a0fec08703f9080604382008653194c24b42f78ca2161217ac65309310b5e329849a8563194c24a412380c6048a04fc083013d028e04180a2854f19442c142758ca215fa03bc06100ed055e042815682ab02140aa415b810a056a139c653093900261b88008848b013473941ff806e2ffa0fac03717f5077601b8bf8836300dc5fb419d806e2fd20aec03717dd052601b8bec828f00dc5f24145806e2f8a0a1c07d01ee05840a4413f8cfe199a09dc03b01b61b04612409d8f361c2204acfc90db1002603386130c0e0024618815c8013019c32f865100120b4c16680cb012a3fa476f8177049a17246668143013a04ec14a409d80ce002416980cb0ca20b3404a8edf049a17240a18ccd013a019c00482d3032a2ee409f4095828e02540a3829500ce00240a2414780ce00245dc8c530012197c033819d17720b4c0ca80cb059a196c3288ca10ad633340a385c909e209343298c9b03e6297a0cec067028b0b4c0ca8bb90b6d04fe2db8c5280130024215413b8ca6194409d813f0ca205047ac8958827f194437e413b876216b45e5409d8b560ec2004c27100ce197c329865105be0b3c061819500120a5404e8fe904e605dc00f82a718422444482894b12b624b415f847b08ee3d541cb8f70813b09c4004806705be0b3c05f80c30cbe027409d804b036104ee03382df059e02fc1298295032a08ec32f86530cba1944308817704560134153812b11961044610861d127a2444482894b125a128415f8f55072e39aa04ec2710012019c16f82cf032a00dc5fe80958ca619445014009813a019c16f82cf032a030c7f68f7f03ea020432f80091fd23b7c1398177003e3e5461086c70d961ecc3d286a90dae02546248f0118dd02561028081027630140a280948277020407e814b1eaa0dd404ac0d3012902e63d986d28013019c16f82cf0196002409d856b017104ee03382df059e032c645823901730ca4666400980ce0b7c1678fed1efe030c09f809d032a02040ce856b199a051c09d847d017231246378c73180e)) (q (ReplayFast.packedGroup 6 0x23062d28666913706040d2488381920194030802715ca002600481dc90f321e44418305113522ce1ae835f1c990a460308d031a0e0a441ae8db68523340c0308d071b760324063835f1b72138414888c10aa2155c45b88b3199e1362681c34b1a0538665e284da9a1b009c00c8d0b88c60c7a681c0611a1a340c14884571a160cec70c8d049a07343403080651a0638b4460852f0aae22dc66788b29c5b018c0308459025d386619b8027003231cc18f4dd79a160d046844d0d80c23434031812f1bae13846788d089baf01846738d0c9a9f0cf46a74dd589fe148236cc6150c1210ea2a1c07d0db114fe2a186090a7d371e19f8e2c9b5b0cdc66e4dab86ba34f23a7c1690e9d36366c68dd702ce364a6c6c16902c23632667c639199d36a624884d69b4f009c00c85a30641365e25c8414986b061461a4d91804e006418f4d8b8962199a3a7c0910e9e04323e9c24908a61f4a679cce51a7933c603083431a0d1f0e00a80050f8533be03180610686344a676c06106863472675c5a30a3d33a612682ea99cf032406384d899cb0d141a88e2a854b18dc1528c9a99c7169c3334ce187d2101a3e2c2ef0f890a46156829119c2018c21e8e371c66371c21087f899c30324063806309b2135c31a83f90875337606480bd07c1117e71985351c750a461568291018e032422f84d919ba0b447134cdd85223b0433b82e68523031c0328063052218dc64d82ce99b73aac66cc2db19af1a143e74cd589720c7a3d6c0bd0f592f362d381d3179a09a2669c5a70a4d333e0328ccd89fe1502038c6a30e860d140384ccb8af615f429d4cc984621b7a348c69103bd331e259817a998b0bbc19d832c998708e40ef47078e0e1d62660c0c10b9917d617c8380891f123c75941bf837e079a2f8c5f10cc217d265fc0e500ed31c663885bc8aef0f042bb82ff070532e609c82b6996f018c030812e996b18f430d4cb187ea0c82657c4b709e132b614f8eac99530b246544cab89fe147a5e7c5210a3e01545e74ca98b360234653c41b0b6e0e82652c26304d9328e1888319006932862318bc4993f014c052477b8112021c3bd4c9d9a4e37e419f8dfa901f15344074c9b8cee192264cc67708d2192a64bc5210c2e09a264ac2111b2d15d62c68574992718cc3244c8d818a030c04480850c1613641394c8b8c3209aa623c457188d22162558884872f0e5c3028406990f129c4a24c858b46199a449c59b1125320e2d4866c990336ac6d381631ae120ae640882a98b7316c21c4c818112021c2cb858d10721d4441f4c7f895612944444c5d8106021c2d38c5c98fb11842074c798106021c1268c6a98ef020c04284b902f131d631c843a98e712d42278ae298e3126c4da4c6f901215244074945928a0ec2629c0c5018602240428c5309b20bd2449c089010e163c2cc889288ff0dd423f4c6d811202142588c6c8aeb13ec0f983750ae931b61f982d698d716941144c698b721c92457c3ad115d31760e9822a8faf312462e87d698cf3dbc3364c65858230ea62ec0c318b9224e44987511121318e30b826c98c331844648595107d31862c4858f108131162a9881c918f231c2c8858b1191231e4628589118d310e6218c4498bb0b4c62e4c598c52316262ec08318ba310e6218dad02ce364262ec083010a311234ac6950f9531166228dd498b71a0c7d34c5984f2191434c87b098af09141754c55897a3dc2629c089010a0fe416b4c4b857e312a627c3751c8505de0418085096e05da625c62904ba3a9a624c083010a05ca623c6350c952aee55d83b097972f2c2034c459b5205a46c54c4382c2058c6b94c41837607a261fc053014130f62c785b5084e1f243154c3b8b1e07cc2118f89056907060e081c30c3530e603f822f136930de0d981e8986b03f412441c78356071a619c0e7043a0282618c18d02a918ae315866c985f086c616c1b503f930ae7d287a6911f0b1416e487d80c610f228cc4fb0a3121e643e8879060e223a43ec309060621f2614c61d184f39541628fc0984b0b141218e6a8f831f041964c219db2120260fc3a7068a1f041994c1d88f60dda60dc5830e091c36023870c983312cc0bc4c1581ea03f46b2424980b60922609c0550069304631d861a981b08bc0d6820703ed302e1da852b065d30260c580ff0245301e0c682ca980b113c22a831e9807039c0504bff83e616ac70c4bfd9caa396c3374bfb97f60baa5f0c4b517c12fee3c084f497f311bc7464bf7896e13ba5fac6770556193a5f9c4b50ccd2fc625a891097df12d42074bed87f20ca25f5c5ab0cd92fa63068ea097cf103c30a851e97cb0afc15c4be38b3a199a5f0c4f509de0bac3c082e697bf19cc33343258b4617da18ec31d00420c925ebc053179f0be418f4bcd8c2e14925e5c60508552f1625883f3082115ce2c485729787074c1364bb3855209ba5cfc1d30a412de61f8841296a30c5420b4b218cf20f5c27a4b15883616e42ba4ae78c2a148428f805505f60c7a571c3f108212b5e25e83288ae716ac2b94ad58cf2199a569c67d05cd2b3e281851e95970c547494ac38c0a1ebc3224abb8ec6102254fc6250c8927c628285030069120e250848292b33f0c16e4957849a17da4a5c5010a4125260da8200928b1eac322493d87760f74066492d89f615d2488c67d0ccd242e12e82bc8907) (ReplayFast.packedGroup 6 0x18162bd8382840306ec1004395877e36a21a7c673067f0ab432442e1896e084633c88c0828f0644168413b8a6a330a00cccb702760d2c030801900c6051c6d68cef1a29051e09d834b0422018c0308019028e04ec45183371b4e1812108c3370276006468680630ff20cfc1a28dcc80af06ac66440198276084465b8ccf00ae00641a18337180a0cdc07a806500c235746968d21075a0bcc0c082e1022e1b443a3852f06690b860308419085235846868ce68033015c6678cb7042203d409d8337019202f40328061004e0064602831f07020e0c201840d08c6114c3648d2d1a4206041708d39072a08c406f8cff013e05d42488d61076610a43e942e180320cdc02b8027064203241c18cb7063e118c22986c90a02167c2068c0515ca333c450806105c20d3c67f8fc50a411b2609d888b00ca1b221a7c019066e015c01380c9070632dc18f845308c6100c1c08c05199e04ec108806500c20e541a786c98792229445e832b116e13a62df853e872b010423a80f51a4206040b4810d0d7e3c5405c874f029635842488d18869f08440208ccf01ae33b40c0876683bb12440ab4057999e32dc108813b066e032405e8883069e015c1f081dd072a009c0648ae501ea138423184e910f2228a274c18100ca01846948d351aa608c406f8429076609221cac061067a346a193c4e109b1015e09d8cb7199e0d3c0ee8883042203d4032806100ae00942748d1f1a56353469b818105de011c06f8231064e3ddc1ca8899035634c469281fd040a087c4558cfc8d13060406f824889d304ec4508cb7199e0d3c4418337019202f41f0868900c2139c27084e908c61b240c081891a451b2633383ad00ca018443c8d291a3634d46a984290f691a26063868900cd07760648061004e02043648ae503b91b263648337019202f444346c980f6018419e8cf8864f1b241938fe6869f333c1a74327864e045a441cccf196e0d3c19b80c9017a337468188830bd1301606480bd004e00646024cdd89ce0f82667c34b0275301668583e08267018c09948a389d2139c333474f83121d2621481168d2f13545e2831e82771a5c10887491bd204ec6f3874f00c206c419b80c9017a0d7c1ae8ded1bd6221e44383e0903302f400c80a08e9f00ec6c980d10e9e2064356808f040a228a453c403063d228e05e8c049033364c068803b10311d3e063802302be228a09dc2110e921a5c06380230276057c3a788a382aa36323a7c2110d2e1d243a7813b80c636fc07a80650276378a3c2c40302191d2645188a70f0a1a5c10880631b9e03d406c803b066e009c00c83571c9201a418f869f08061d22602c2a904a5229e3c28211018e008c0af8161114605546ef48a386ba1a5a450c06300c204b23c2c7850302018c0c18dd100c236b4270812e8f0b0cdc06480bd07c222843c2488789ce221a450c6970422036401d86e510333b4c03447858d2e03640cf80c702be008c10886970e9e36340ab84af02d20cdc3c28da706ae368a3c2c06300c206c433384e9025d1d3e0af80bd0f091a5e03081b104220cdc0318d1301ea1a5c3a78d591a3a060408b8b230dca228440c8d5709ce229c06988a2914f139c03080631a2606040d8819f02d2228e4438cfa903301840318d13030203d408b8b230dca02f400c80e11032067a450c06100c6344c10886971a3a060407a811716461b9419b8cdd1aae03840cf815f01c201840318d13030203d408b8b230dca031c011819f02aa058468b482182d2208244cc07f035e0e52410c0d301211d3e0308063088204ba34bc06100c6344c19b84190d2e355c3a78d59083e0d346ad8d4b0192031c70c8d908e9f200c23186970e9d20660af8169013e33ea3b3c1690ecd1d3e19b802700320c7c1a74697900601840318d130362084419b80c9004e006468e8181196e139c274846308de1d3c18f8ccf1a9633ec02388790d2e05a4069851f033e140437183831eee35541c980908e9f20842ac881885230104069874e8423018414882111132341a3dac52f0462037c4828335001e0054664434f80c21ed46a5834f1aad2266030833d1a09225e03d823101aa1b52443c4e9019202f466783e290fb18e42a04879866e032405e83e30b461a5a3fcc06300c2344419c8d148f6b0d0c6a74697866e21e2302c06300c20cf4688421186ae1812049c211012518161a58db50523181414886970696018419b80270032032405e80631a0233c42148d0907c230143fc46978d2e36dc030835d1a0d1ebe0f98e4e8d2f181419b8dad09ce01840d88da70f69181619b80c9017a009c00c8dbd1b72181434b87af063e12d41f047af80c21ebc69e83551c551ebe1a4833b1a751a5e6d986059b7a127c14884bd10fa38ec25784b511420ab414f86970c0a12fc44c4605852212f443e8dbd093e38ec25784b511420ab414f869707d2102430287af1042211e31386448d2f225c45188a7108e221c1f58e5506061a5c20348a1855a228444b8449114d38ee6d68db89b7b36f46dc4e3781b608c434582490d3a000c0344dbd9b5a36f41484dd7868e0d4c6a54dbd897a340c33c84ee9b73375c6de8db906b636da6dec349068a36f26ebc0611bae341a719c35706be392a716c1af0dbd36ee11a8f689b4f032405e8da707c5340e19b80c9017a0f8a450c44708862282667c0190dea))) (q (q (ReplayFast.packedGroup 6 0xf82064c1d301911c7638e806699ab189471545e989a212cc16b814f09b20f0c1dd85f0878b017471b40c980a6020c4a583c505f2368c0648ef6878b014c66a80990106168c67c82271dea12e41898e9f1e1217a429086150a0a2b541e280190fe50f1601a8f0d1e160f12786c035019a05340ba4f0b89a2054416b4f0980ce3f5c0ba4cf9929633e402980831dea3c1e1898ef69e030ae45684ef7994a09b413080349deb014c2d18eef863e140c2904eeb829e05d266ac5a3173e3bac11385e50a42183c2818cd50ccd3bae2d181c304053b960a681729db312e4729841095ab12dc56a4eb183a608b258ec63d1d610ae615f8cdd05712b6658e8b0708922bc2568cad115b13b5e35587ca953b189454e4443939a27bc22189fa9d9f3acc0b94ad18cd62b42450c8a113953b3625982b0973f14042d08b9e9d8f10041944c878c3a11146434ec583a614925d0c4b712212cf659e8449088a2d1a59ecb3d088e2e82761caeb088e2c0a760ce591a253aee31c853c9d7330240974eb5981205d2753c5490aae15044e34e938aae154c4e54d378c4a1f2469b430786120c1a747c46d16413a262d58e878486336254ec62d0c5e2a7273eccd70cd93086319867508d6191a335c62d097e0fb4610866a9cf3030426d4ba39ede18aa5bbcba30942128c5bb4ba39746129c5c14307860e2cca73ace9b163139ce33d879905d539be2208e549ccb1774764476d89461db272fc6390c361d9e28487668f6b18e43da46038c061202615c625185539762a48a0a94d3187c5344e4d852612642624e4b8c5a0fb425f8c210cdd39262518d189c7712f47b9488f8ce61c0631b8eb88c9b0b14380888e88b7116c3264b8d877e134a534cb8d0761295652a8a689c67030426c4e2b9cba191270fc3fb1cd138661e184d29bdb3a6c58d4deb848626b26f4cee10e7d379e0eb826c9bc711c45fa4ddf9946147a6e8c3190a45373e120823d052537361df83829b7f0c0c7474dbd89fe348a6dcc13902e936de27f85229a0b189c6824db58b463752608c5a30a4d2e1e00f8033063d299627f8c1094a729942c6858f14a529965c3859b14c936ce4f4855113792eae548844915052e6e5cd8db51b652e6e5cd8bab088e2ce26dac44508922d026d9cb5d08862ef24a2c61d128936b605e80348f4b02143d24da982f603940974da7821a3b8c0cf476d88461db472f4da385f20e0a52bca570b1a163c2c48a589b2712e4233841699b333643364d918b5615bc2fe866c94db0bfc28f4a5794ae2e5c2cd8a6c978f0be41bd4a578b26165452b49558b5217ba47ac9550b3223d25c5cbc709462e2a6c6c55713492ed62238bb49ac3168c65548f38b16163c4794d5f92a612ac5c54d5d88ce10426adc2dd19ae3aaa5c2c4ab11b9253e5c284ab129d345668a84349aaf1664213474589361d12289c5130f3935561f58b1496ff12842538b7e9aa70f042f64d4f87ae13ca327c4710c9d353600f81e6873f129c162839e9a97129c20d4bcb99b2344a58ac621179517162248e54814b0144052442b878e08ec2f8439f86121634310842b07622c542e286a9073e083428c48a39baa14fc4518ebc9a7b11145da4a558b16295269cc0ef04a534de64185ec9a6b0f5c2f64b8d8d521462534ca690b32165c52b4a6994d2166c5c64a558b1e163452a4d319cc2085a49bc08d085617141cf4927924e24dc2558b6e924f129c25489269a5b014404f4d2b928212ac5bb4d298476089a2f9c3b9078217ca692c3b90705348e31c853a9a430da4027836c9a3f0f042e64d1d8aa2284a68dc141123d346631684bf1ee5345e06582d09a2b185429d492d8b1624b2689c62f0cd9344631c84349a1b0bfc17c851e8387070c0da85209a170ff401a4d0988b210d25acc44916b12d6e2248b5a9a0f185430484349a0b11144a24d0388e20da2680c3fd0c3533fe25f8e2699fb162c58c4cfb8cf213c267cc025040530ae615864492b3256472a462b8b5a18aa678cfcd1c9d33be30f8b1499db06ec1014ce79f4e33767e7866c962b162c27d8b14999f18944a24ca9895632a25fec62f17f91abe06986ae8f77064c3dd460587821812038c0dd00e1307e06c819e90f3037460f46c383121b0a2afc3b50abd01b606e806c8a33162c28c4093810621e2021c0430125225e02e889699930d2c71941c7807a071a39dc0d70e75232e4658e1e871319e41c4479581ae1e52363c0e10d8d1af601c86bc98fb12d463e46c9874a1b221cac18f072907760c781dc904301044104c998cf633a2646c63519190abe1578c989297168c4a54cbf8cea39d2247c18f091d311e33a8c469187012c65f483d8a6a1a4241bc8c3106e167c41e48c38b4e1684461440f88a2103a661c45d08791f0e0d981ea83c31f0c0f04c058c2e15025ecc5010b3e14825c7c0db0d210cc61778330924b03a405146918f861a4245bc4a1116d14661848518917b22f449285930b222e32492c8bd17b2165c5cb48bd8b1216342c58b8e916f12a42538924916712d420848ab81de13b2441c555110522962d685ab16c5228e31d84ff0a7522864e6854d138d222e4458d5e913303ac12d488b869622ca443c9c51107156450c448f820e123a43cc06101ca39e22f5c0e50bd51fe60da81d88fa70fcc19447b58c361bbc3b3c50b00691b26178838b06ed) (ReplayFast.packedGroup 6 0x15345094fa38a92154c50e480f901e20727d0c03d00d53e7e07e81169f370efc24885f49f330efc2fa41c1838207f27cbc49703493e2e297869087c702fc06583e285473e2c639867d096a118c09b84ef025e104415181930207040c0914f958772368a7c9c5a5149a02345994f8f803a00c419045af830216bc08a4f8b8cfa12d42318eb709e9127624e86b09f0b169c28f4f8181c2067a7bfc1bb03cd3df6482832f1ef3003c00a86de9eeb0d041e547458e8a16f265cc59f197109ee02d805d04f5048609081349ed30e941e644578cea115a22dc63508b5335e66b8d129ecf0ab4327c6730c9d3d96233841285ff185419482d705fe37323bbc4c502963c0c3bb437d86fa0ac214ec29d1d593d8616184269ebf0a743cf4f5d849a3d6e33d82e89d2f015456444819d2e120279dc4451e762a7a5c7c231171d276e2c989da8d2b16242c689dc809318bc34a8eaa802f0bc402480169e0f00ec07b816101b2052c783806a8e53062420f8728998b0ecc6624f59874e1084662437381da01840ca83729eab0eb4179832c9ea303dc0bf814a9e9f060c60f41dd81fe0772387c1890e1d3d36177833b080a0c327a5c36701da3d262708cf8997314041bc47d389621f4a216c25d19710fbe07a83ef085938a671485351c413d1625c8d5c9e870c546754f418852380a79fc25d04ed3cf62d2867b049a17ba79dc7a90ba6338279bc5a31e6b0c546554f338382080a22bc63508ad37c62ce8df0995f19f46574093832a024a021c0d5008532d62578cb4998312cc6604ecf8b4e3b3a72bc6371cad1a3602d868c97c319f45f046e780fa1b9a375c5350dd604ea3e0c1810e511aee1a8803f00d501c603883451d021aec00980030f81355e30f8d569e6311741b6445788ae191a6dfc4a71b7d3cb623188b29aa3118c2774ba78b9a17b25accb59174d1cce66487331aa13ca62e18d229e4f182c30681089e3f039405045038a060c4c28f4eef9dde149a6aac4a11aa93c1e781869e980712f42774bab9672129c5964aa387720f820e1cbab1545009e0138c0303a6070a780c31b1e0d3b7e1f983f71d653b661bd80669d9f14140e685209d9b16fc1014ec79f06019a0e1c5a3045614840e185011d8b080c1154ec383ae17a273ccec3088a11245764cb5898e2fb20a2c15d196a0512706c31307ea10526f8c5bf06f1340631c8d009297075c4a54c959c1a32546f84c03804e300c0bd4ac981122b2271bc991094e264a660c1511d8d30d661783789807168c6018c35096e12e42598663004e032466080bf1ac23a2c7674c359c6e12e461a4e37980612dc33185a31baa252c660c0c9198217ba69cccc10191300e6018ef3096612e47158d390cc6009c2d181731d663a2c6b08e1f0bd938ae61a894a9c3f33041294dad8b4614826acc0c104a532d676f8fa10412052239dc0450e75300e013817b096619ec0138c02986b168c2808bcf15a1300e74d82a904c605cc1738b11831a3aca564c2f9006917ce17c85f30701206655b844915911ca607a8116804f009c58881d300a219ec0418819014202fc06080e71ce61ca41744b119766009a572c56b03ed14965728066818f12e420a861507e60fd41fb85251cd205d40638eb28c7b299c31e8e1e959f0f3c3c6c10b1dc21d5a335c193025d11e605f8e78836f3f343888479056d009e567866b004e168c588878d171601440e78083036e36b4050478d804e1e325ebc42918692c465eb8051162219ac0138d610dea02840738cc10be12f5e0138c109717318c2924b11959e19ac01385a30a0214940288b1115a12c5e15f82dc96230284060838095a314042d182f7036a3c3a567c0270b462b3a553c2bf1f4d299e12f8cb494cb0b047d347bb83e6085a335c66b0f6b185c5e14733867a35620dbc4b3036d19ae2d180271d8906de2008151036e102e6e682d6836f12cc76683290706054473f414f829e0ca2064c5f71c6e17ba013c5a318063754013867903a63c2479340279806168c6ea80530106032410281b714ce009a17dc1bf0a81009e029831f17ae06dc06482051e12300c2d18dd500a6230c041802700620bec4518c3f0b8602fc07387330bee019c331840b09b23b347598174881718e421d87b5086a099c12f87ba836f03241028f09180613fc2d18dd500a6020c2208f2909720c4c2058c3f017a02fc06080e70be217dc2d485bf0cb6368c0ba8139036e00d478581510c36299431186391c562e2c5538b110cd62c5a553cad1058219b478087c903e63f345534a67987e02f40e78ed88bd33c2c13540c98bd2032478488c3111629122f4cc0309fe168c029808308823ca4189840b01923c2461f80bd01ce17c42fb85a90cb63c2c30d86231c56299a0dbc02f036e3acc3da85e91e3d3cae0e98dd49e53300c239863909fe168c6ea81cf195a079c2a04f279fc617da553cfa7154d3c962d18f0c9e4700ec0354f218302092278fc3f31d993c6614b8f118206186a601c0530192300c7884dab868636aa31ec63d1a013c460648f090106168c2f885f70cc63c4417c83c1187e15dc2fa80bd0a4239a4789c15102e93c462d180c91e1217c40298f0d039e146c7878cc101413c3e0fe82f69e1b318c2904f0b84c2098c01a4ccf8c3a333a784c0530de93bd61fc8ecc8bd313441f985e89c6f0ef41f04cf98776)) (q (ReplayFast.packedGroup 6 0x6bc1018d6c8abf175c296823100ba01fc0068d6d0e36077c10286f91dba160c2ae85bc80bb08c402e86df1d9206a40d7820503fa35b2100c77103bd001e29583430bb2038c1d3800719120cba003c5d901c60d0c1d380070eb20f3a003c2ef1aea005400385d90466038c3ee8247040a14ac1a183a71da63dec350806b03be156c67a8d6b0a1e013c2b38d69040e35b4100855d0abe1a1c63d47dd8686176407183a70e2a15941e747db8aba35e46e68d7e8fb30b4c6b94099813205ea3ddcd8519011e961d48248829f12cc0a7447f960a2bec23f8b028efb0bbc605476d874e0d041e74707803e027a354c055064519d61c58f688b0b03741ad8707079d158e7e383cc8a33004c1964489831e12240ac448789ae314c0664477858e0afc47e441b858a0b1c47542f581d60b2e027807685432f3c18e41b7890e3e62061c4a909562dca00dc7ed191a06dc150801b05960b0428780c30112021c04288bb0b1e07cc1678e131bb611dc23d8f70836f361c00d41798b1a1db200dc17900361fc20bcc2cb05ea0a840bc85190a9206dc2b1861d010e224c3f48d89058a20542118f890b0a1fb4656841a8aeb12dc747451988ea14622b1c0870b16166441f8d891075106e2ba81f31c9e21120dbc1b705ea169416584750106021c114823b0836146628c8c770fb9106e0bc82a1010e0bd44498d89102a162c3f682bf054b187473541b798f20bd20bcc2f5059611d4150861d0106021c04288931b12231400d8873195a214431481b7093e05e43ee41b790c2097415f8c3b10720a9411d8e6b05b61a6c66d8563036e1cba00dc01b00561df217ac675059639f462e82f5110a31243f242f585960a8473e8c5d18c21fd4251861d05ea108c2c2880f01761fb412b841b03e61fa220dc2cb06ea02240438e630bae384217acc5d18921f62165c2cb18da1ffa165c083010e0b2c17a8c5d0b4a31e4152822b0fea224c11d81c51b12146460c841b10520afc42d88bf0fb5146624f87a50fbd106e04388931b120a8430e83b10d523edc42c88630a32218217ac0bb191a106c3ec825305e9106e0bb88bf11510bd6646882b0542022404287df0f761f8c3fe841b05ea1f823fec089010a0bd441847e3810a21bc4358869196a321c436441b8f761f7c41582a10112021420d82f5895e315417a441b9112023420d479f853e1e7a20dc85b05961f7c150861d083602742118f890106021c3f188b11c9e085c42481c50ff91eee3dd81c505961f7c41582a10c3a32342118f890106021c3f48871117221740f98e4f109a1ff614f8c948f7720d416587df10560a8430e841b013a1eea3f1ce7d18fd1eee44688b910ba1f8c04687ba85971ffc150861d018602ec3fe8e7d18ba323412c8cad0596210440787ed0fe21fa40f980870486383a420c89f112a21d443388551192210425382bf04ba30ea407ce7d10291f6641487db05821f623fec01b0056227444887fd0efb1f5c3be8fd88ffb129c3fe88b5101e231c150861d0112021425782f50c4a38ea3fecbff057e1ff245ac8b50541321e3138c869833165c2c688c4917f020c0428c18916b22fc2a988b488130fa422284089b0f31743f4488590823f444428894913b0a8444f85531139203e40782a099ff395474a8e4e991b0a743eb4c7998f21fc263fc0871b12224a442c0890106021c042808d1b32361c1ba814110c5215e33c8bf290530b1c16482c310ae1df441447dd98fe1f8425187dc8fbf1f7c25488848fbf1f7c25387dc9177205473e880891730a8404388bb1cfa362445a8549117131be2308b20918f161c3bd88c691230a8444a8553112131ae18a840e988b12d42308b50984b1184459489398de0a82415c89310552ffe15088730aa621d23fec2a110c2154c433477d98f2317433ac809188a0a82324c3f11ec918de32984af0ccd18d630686170a750a9e2ca8c24854b020c0438c6a854320941528fdd054a18d431b82a1054e192231ac2ad01860a9416882a70c9218d464680c3018a136c16887ff19fe1ff2153c0c50176022404180870cc219d4339877d04b60a9c11487ed0fd22ffc40e42a5854a1f5a7eec0c3059d22c642d81f311613f6e27f86330a823af46ea4bff810e2ffc45d4c058c1a301228bcd690a2e35d2646c089010a182c64684af05ad3f660ec8f5e9faf3d4c1974fd1908223240f988669f9f0fe4139454589fe15127e5c58d0956109a73ec08701121d42611c22b01ce027a58bce7d162d087610e8c2289d7115426384ea9f933bec3b4424b84963d527e1cf7710413efe34e80689f7b092c03746bb81ba1aea7ddc597194d3d360238f4c9f7318bc1618c669a530afc72782db03de34a27dbc2bf1cd515167bf85448e43007c3904fb5858a0b6a795c5a71e553ece2d385209b17194c6c54fb188c6105a6d3c0f50302369a78fc04b1e3d3dbe29282f900cd37c612e82b488ff0fb423f4dd3878617226c4c5071be136166c28dd31b11103e1f8840e902316fc4084d8582d2362241ec16902c236123e6ce210a5e37da2fdc3b5107917e6068806a8adf16242fc85b90ade36442fd8f6e8bf31f3420d85f90cd91a6e34d8e4e9f53188425484268e9717243a585ca9b1f35d46b58d77076a06ac177833b0dd536266c781611b11374e0b38dd29f4b3e8c50c8a250a8e287a7d1cfa3142e) (q (ReplayFast.packedGroup 6 0x360429a827f1ac60624214826501e61b0c0058f8c86e70dcc6b780710fd1092613f8d63031235dc214826501e62154124437384fe358c0c48d770852099407986f906e63604124c24904fb00bc13e43738df209fc6b181891aee10a4132853501e109f603f8081101e35b2078c9051ef20cd202bc0f100ae360413f8d63030a01f46bb826501e6008c014807110aa0dcc06680ef1af60e9c6b88bd70d1a35fc138827c86e7015c6c0827f1ac6061403e8d7700b609941d183c107860ef436a8d791afe35ec3a382f3085216bc19640f181e204ee6b9827110b103c66b7885d1ad635dc13f8d631ae603c41b98cf50d72359a078cd6f1ae61be402b8d8104fe358c0c2807d1aee09940798023005201c47c68419085210846bf8d7d0efe0c9c2fd80f080af01c443080570df235bc3f28d7280af35dc1da885d1ad609fc6b1818500fa016c13289b51db6218c6b7805702761f8467a48639ae235cc3c788619aee0ed442e8d6b0a6a09fc6b1818500fa099407982710d1a1b0e6bb827f1ac603cc011802900e2033c0be80cd1af60eec1dc8d7f0d8635e242ec02f1ae6216e2c181e690b301c41694835906a045a02bc6f90a6a015c6b4849b002a35ea13fcd7300e20b4c13f8d7090ab008c0148071019e05f4428c0cd077a35ea132c265005e079c0e48264823304647418f548b5f0d143c18cf48af31b0c6b142659ad608d46b682311ade35cc11c8d81015203cc017807118020b4c167820304e209946b382d505be15e478c828f0b5e358a1bfc2391b0201c41de837e909b060c3f848419aee14ac42048498b5a1b1a420cd7705de0e9c19b832f1ea61d642ea86c68f1f01c43c7483f81b201aa41cc23715c920a603f82071d911ade03083bb01da01c4226c01b01990cc636d84f4837b01c411987e31add05f60708d6680e335dc0388d63032235ca08ac3390ee901c641481151af6359c1d380e100e233d438d8d67084204546bd8341074e03840de86d10e8e15942b683330eda1534226411582fa35f408a86d11aee06f60de8d7282fb20e40154115907233d408a8d6b1d6e211441c8cf502fa35bc3a38331048a16046ba851706a6156c2e783e2866320e467a81151ad60cdc1b383631afa35dc6ba852f06621074210883f1afd05f66b381151ad605f411880df10820cdc6bb852f0d6e3df2422c52f1aed210641c8cf5017e3adc3348d750a2e0f8c60889c5067a35da41fc1931ac520e641c883b81b2359a41ccd77069635cc0de88359dce4012418c2351ade30bc6b6469b857e1a6a35bc3b30d6d203e6bc87498af6080a36dc6650bed06f60be8191031a06546b18c150e9235fa08ac1150db606f208ac1151ac6203c6b341158bf60452407ccf5101e00f43ff8d68901f036440786ed1aca06346b94115837a0454098482b84ae35ba414c4290d6f1adc6bf481588520cca407c271037b06f40f347ff995a3af21c3cf15070d1ff613881e68fc31a2c0028fbe8fb714ac1a58fbd066500ae2fd8cf4804b06ec6b681b31ad200ac01282371b0202cc3bf8d7f085235da059c22f1ade02cc3fe47158322048a366c1c91efd078613883a701ba1b3434e8f0503c204546b541e1869614bc0f046cd868a037480246b7832a35ca13ec7f51ae507961df8d7e839335c408ac27d1ae5002e005800d03c902ee0c08280816701fc6bb805f019e030405f80bb016633d407687e31af6359c6b783a70bba08bc1038ec9048e1c542b287db0eda35f2059c1ad038a35dc29480cf018200f41a5806b115e1a7434f8d790df602cc23e8d6f040e30340e4855d1b46145a059c0ef1af61f846b380ef1af6033c05f8f151df600f4294807f180235dc1a288790d6e1bac20c80130d46125c36680b3046e35cc6c085370a720a2c6b18429022a35fc1388f911d450a2e145812302023c42366c0590d9a1a2c6b1817f1aca35cc1458c088ffb03bc6bd87e11aee359c0758cf5030201fc02c80ef1af6033c1a2807108523e846bf869d0d4e1a2c2b282371b0222b43af47f585be3a8a3b8c41908521dc23f8c3a91cd91fa613887e58f1e35c23f1c06101d603320eec7c703b91f7e3f187df025235c21bfc231046a35bc1bf8d6c864f0ef419347e39ae60dcc6bb47e1874e35da3efc13704fe35ca3eec6ef18250a066b882811ac51f6e0c081271ac51e4606085ca8f070d0438d47718246358a112c1bb036608940758d710f060b7c6b941bd836606f4136475d9ada35a46b78225040e25ba1b9c3b306e635fa375c0dd00d5038e07185dd079d1b6e1408d708d43353403b45bd846e07dc60d85bc8b0709f46b84387870e35922afc07f1c5913666038d6483c705f40c181811afe358c1dd84e10862136202ec1e30db63c140008fbe802b03b400a83370cd1005637c85d704720ed429a80150f2216f42ae80ed00c208ec7be817d0d42160c6bf86eb07760bcc626805d1af1126e11c8535076a038c2ec855f19ea35c40958d7d0eda0d043ac875d1ea6126c19783330b7a0bb4179841d0fb5005629a83b51ea63dec197801502751c6e6be85fb825635c22afc0e304720d142fd405d9ade35b41da805d1afe359c06f81830abd01761dc805d1ace05fc6b284911f050dce1d683a71af235ec044837280bb14bc03f85d7076a017437cc0df1acd1a861db855f0d0f060c6b345838352) (ReplayFast.packedGroup 6 0x1c400d80cd077a360429582330d0e07e2003c065003e003c67a807100360d7406680151aee001c6c0824907860f040f58d7f1af209c40d58281085204647aa80030e8e1a9c01240159aee14a40078cf506ba007c37c80071b020f0400a401f803e35ba037cf7f1d7a08aa012c3450dd5007e00f8529020e211400fc01f1016007c0328063180a35cc012863b052e0b7c31d8065180a018c14b853f1aee003c67a81e10f5a35ea012cd710f1e35ca00fc0251b02006c038801f017635aa00fc1bd004a360400d800f19ea01c460b8d770c6a0d2c0be8d7b07720eec6bc8d7f05e602ac3a386a7003e3af46b4803d00dd007e0078cf505e602ac3a386a70696006c31d801f00dd05f60078cf50696006c0058c0102fa07246b48ebd036618ec3ee8d75066a00fc3a386a70dd506f60de8107820e35aa0e4c00f19ea0d2c01e83a3001601c4457806b1af21a741df8efb1afe0ccc40a82810ee106f60128d81003601c405dc0cd0472003c67a83a3017635dc0d2c34b0d2102ee007883b19e9009600d800f19ea01c402b8d7b004a033200acd7919be1d1c3538014804b0f046bc8d7719be1d1c353835d02fa005200fc00f19ea002c6008003007e00f46ba8d691d7a06cc3ee8271051215e200ac00f200a33d2007c07100c2006c00a8d81003e14a400780251ade02ec2e180cc804b003c00a8d81003601840388851001e007c2948d77002a360400d806100e20e9c1a180cd078209f46bc875905e63f5a007c01f002a36040d28d6b0a7214dc0758d6f01da35ec6bb8343074e14a40388c01001e358c07187591ea60ccc20c828b1ae5003e0d28d6b01d635bc0768d7b1aee0d0c1d380cf003e14a402f8d6700c2002c0c080e30eb21d547a9832f066a0ccc00782f31aea35cc3458d79009e009456441a5837a35da00fcd77003e35ac0d281bd81d603b46b783d11af506966bb801f1ad614bc00a8d810036359c0308071034a06f46b7805706e635ec0668d79074e0d0c1e182f31afe0cbc73886c6837b00546c0801b00c201c406683bd04ca35ea0d2cd77003e35ac29780151b02006c03080710b9e02ec6b785dd10a102ee6bb80151b02006c6b3806100e2015c1b9825b1af603346bc82d502fa0e9c1a183c305e635fc19781831f2e1d0a00fc0151b02006c6b3806100e207b462081e9186e02ec6b6801f1ad206f40668077077a0cdc6bd8225034a173c2ee882a834b359c00a8d81077a35ec1e18d7f02fa0e8c03f8d7700be0f3c3f8875b045e125c6b781a505aa35620dec07f1aee017c06780eb01da35bc6bd822f040e0e9c7324015802a14ac6bb4015837a35ec75b85fb1afa077400a8d8f1ad100560de8d7b1aee07240ee8d6b01da006c0308071002a35bc6b88d7305be03341e9889883bb126c40681c91aee0ed40de8d7b1d6e35d419e82ef065e1d1c076805f0036359c0388c411ada08dc0f680bb0daa1be46b78c17186e0f4c0f481dd1d9e095a24dc5a900360184005853f093601340d980350a1214ec31d8ebc893716a429f81bd1af63adc6db86cd03b907961198f5683bb06f46bd8eb70a2e35a40e48d77076a35d419e82ef065e1cfc7b580ed003601c46b6875d035a305c1dc83d31af2095c1028838839306f46bd8d771d6e35d419e85fb1afa03b433485170d6e35fc20e8d71024a10f45a28db7168506f638d81c9101a35dc1a185d502fa0ed402f801b0eda1d642b28f53065e0ccc1798419083a10846bc8d7f1ac607741df81bd0da907266bb80071ade03ac1a185d502fa0ed42d4801b00e214fc60b81c9093635d41b28d7d0eda1d647a9832f06660bcc20e81e51af1126e6bb85a90a7e072400d8071000e35bc0758c17068617540be8d67066a21047a98d7f0eb20efc33a8d788393001c6b780eb03921a821e8c231074e0d0c29780e30eb23d4c7bd876086e70f043f141dd9ace01c40c1817f1afe35941df81dd0922134a19ac3a706721c0a13ec3a70f06038a132cd771ad608c40be83a3093636041e18d7f0b5e1a1c2978f7c849336041e18d7f00be05f41d181b3037635a46b6822f0d0e177441441ab83120a02083c1c903d902ae1a58c0a80af03bc7ce40239ace33d405580b5016e015c03280231ad635bc6b88d730fea09c47744057803601c41e88056804701c403280231ad5015e6b78d731ace33d402b8d6b00e2160c169405780e2008e35c82710fb1002e0188d7700ae359400583a307660eb40118d7e8017002c6b34023849235e2005c1ab1b0209f40058d7f020e008c13f8d6304ca03cc79041ab9aee21746b58535001635fc083802304fe358c132802b01e1008e0058d7f020e09fc6b18023005706046b340238832008c13f8d63066a09c46b98d77084235f402d82651eae3b4c015885d1ad6015c6b2827f1ac6016c132802f0abe1b7c6b681ab03fa301c6b48c2f040a0b547658d6e80570cac802802a866b106413f8d6304ca03cc3468023801635fc02b8d65004600a403880811af20efc248847901990a361df824989220e02083c023005201c4067817d019a0eec6bd400b805e002c6b587fd001635ac6b9827f1ac606246bb842900ae3594083810504ca03cc0178c010e1e1b443a382491f1a01fc040800f1ada35e419a852919da07ac2be828d0c35092601786c30a5207a2005c00b06e635ca005cd770492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180e0b08f508bfb167c3c445fb8b3a20422f0c18b1da1171e32886070c1e15042e345df81d223fa2d7c6211a090e5e31083968b071674787457d8b2e29a22bcc5891b2115c62318be08ad30afc15b455f89663baa29cc5a3114514de2ab8d1c820f1244083452581a61d02291c1851f3d0cf619e877c8a2f168c2e188a28a1333cc71744fd8d5609da27bc3f31e89136618b8412893b13fc6e9853a8937188455d41038206104223ec67d096e2fec569444d88c63a7221dc6391a290f9633683e50bbd10b61f88434880f12d46a843d187862e9a032c67b00c90f162c5859914750866164808d0956398410c438780fe1d321bfcebf04ad0d7612f863c86573a9413b430b84ba1c42167c3a707990116022830d093a024215ec4f70bfa320c1bc429f8f323d6a14bc4a71ee50a2e0c0819e851317942f0866685033abc3e48fcd0ede180c15b427f84fe23a415f88e684ff0b1416088fa82ab05540ad818f056109f61d9841d065a3f24225426587720e0212dc3551e9e3be441f42499f023b8c3864239875e3072112c679055233a2103c57118d20ad20fcc5a51b1507a64f88f8483cb074c3328f011715078e20083ff1cd1078633c81aa83bf3c2c292861a83bb117421d41c985ee071e1e085f4837b0b0c4a241bb8b3a20446658d88835719445f141a58cf616944ab417d98c6148a09dc4ff1ba1048e25584388233097c14f8b1c8227090c7da41118952246a083c18f1719019612682e480bb019402e40bd846a157a05ac45315c502ce1318bc2812b0b242cd893680e30b242cd808d095634c2011c095004618e4306860b016a2b3425c80b3153e1ea47e68071085a05d205ac0b50c1602547a28ab7017a03c62ab8ada817b182c04a86331e8a2adc013855915b902d604a860b016a3a742208c2b097e27f205dc693021902d604a80b508822f1205ac02304ba188c54f8cd50f4e16a438b827703b614fa059c4411d3902564f280230176111454f87a71cb23aac25e80b30966182c19481390176183431c8023012a02d44cc844519aa16a454f87a91f9a0fa430e86230c1a09747d38711057a0afc0f78569197237b205ac4b3174a2b6c69e8a9f18561ea425e8fcd065204e47d382bf1ce902ce05d80950c7202cc5d28bc11a7a12fc61540b39e5602ec01180b3016a297c25f8bfc816b008c05989e501762dfc30e86091e760c0428f8587184e341416080b4816702cc05dc63913e5025631c80950f5227cc3118645016711144f2409984f2107c75540958046057c30e86231f9a174c04c89e50166097405d844507d22a7c62c8c2b19aa1c443d38113022212fc27d84fd0e2e09dc11c80950cae102479d830b02161afc37d80b903ee052c15e40959be23e9c0fb8095029502ee01180b304ba18e44f28fcd02be183430580bb176212cc0388fa702720ca405e84bd009102f636980fd0e1502ee30e84a116f6165c2138071857e01c2059c63913ca2b342e9801f1581026604c80b316dd02de0f9825d05820ad2059c0991f9a008c30580b3088a02dc6ab849f15822dfc532813915ae30aa05bc2c1158102d63068e9b155502ce04c863916f502662e9863913e6007c4f240719d362c3200fc445003d00ae25c841106c2365a011c63b1301007e1f48309094e101a007c1d104d9002e06f81e4800f198c0bd400581c21e5a001c13b000a35ac13f8d63001e33d40018007019e002c03880231ade08bc6b68d731aee06ec1a59005003e0e1c34e4023800a35ac001827f1ac6001c6b980231ada02cc6b481b310b5008e6b980051ad609fc6b1800f19ea001c067800b00e206ec00f8d650dda00f46b4821b03f9007e61881fd1d6612cc04c40059ae2007c0078cf5000e033c0028d691ec61a7c23e80031ae608c46b782df04aa08140e3401f801e33d400380cf000a35a47b186a70aca000c05e837f1af602dc2e7835d079d001600182311061000e0018d7704fe358c00783a70766008c6bd400384fe358c0158d73000a35ac00f827f1ac6001c067800f19ea016478e8003007a1a346b482711d79007e003800b00e201fc040807d1ada35e46b281bb186207f4759848d0131001613f8d63000e033c05a82d5000a1a8c24b889b1acd001600380cf001e33d4034801f0002001205acd7300e20b3a00fc27f0056358a002c01f1ade09fc6b18007019e003c67a80590d163d5c78e83c50d3a3dec002900503be0cac6bb401f9ae609fc6b18007019e003c67a8d6703023ba46b8827105be007c03e84d8803f09fc6b180071ace06040778d7b019e003c67a80590d161a7400f405d83661f7200fcd77068a4012003cd77001601c400380b5020e03c420c87df0245001e0038d6b017635ec297800f19ea007c118805d0df21a441a48d7d03c6359a02ec0071ad614bc00f8231001e33d437c800b00e2041c0788419024609c402e40f1820e018c07883ad023235e2078c01f000e35ac11886f90a5e03c208cc0bb1af601c44784107817635ec00f80071ad608c40078cf50df2358c0838529034a0ecc01141079ac602ec6bd801f000e35ac0078cf50a5e0d2c4068b8f0dae008e0118d7e8177007c0038d6b0462003c67a86f9068a0e9c7c5401583e6263a003c06500e2001c6bd88f11af235dc0038d7b00ca01c400a8d7f0776113200ac0071af6019400f800f19ea) (ReplayFast.packedGroup 6 0x1b9e4ac87a90f620edc62c8fcd0d0a3e9c6f882db046e037c37349b5888218ee154817688fb29cc16188f882ef05dc23e863a9237346c5a741118222246c48b49578c5e109c7b987190f9212f413b82790cda076c08789518b521f9249ec4b702ea17840984937956a0afc5754845908a245a48dc4a9094a2cda00ccf8f003124362518b2c882b2f145a643f5923a12ac5964063882a018c1fb83f503a222360e5803488ef11dc4468aa8920b12e40bd4901845e37ca47dcab9057e2bca478c1f30d3521e643c8aa9058a28ba474c4b9089a118c277848f02e9211649184451231006600c88448d230064348406580320192385c0190e1511f600c847c83cb00640f241e38032078a0f4c01903d11d9e00c876691cf006472f41df8032077a14fc019053d1dce00c87729193006447847dd80321f72463c0191d2d015e00c8056918b00644f844878032121a2f4c0190bd122fe00c8ac891730064761435d80320d7245ac0191e1522ce00c8f009163006477b48af8032328a456c019189922a600c8ac49147006449e477f80321dfa3c0c0190f011e6600c8798913f006473d489d803239a2066c01901990f6600c83d8806b006401a489b8032394a44ac0191775224e15389628837106c48482c9146d224625084a71655223615f82c31211222625484a7122914461d884230ec63e242888ae915f2007c57645118a2207cc7278a8d14f6007c53f451196622da400f8b46872f12a448e42af8c4e0fa412e82af0a2214541cb45ff962a17fc4a2488790322afa442c629128917ee1b885fa822312840884883857e09743148f3f0b5e0ad413c46438a92271a159c4fb06ea0fac18484a7057e2c540bc8cef0c860aca43cc2c1057e28da1ffcb3f060e2d821bec01907fe0df401a487588822f1473c486f8cf234d2186c0ef182d0bbe177830c89370fa424d482983a6169c64b480385522b4a29ace311c0214d471c47f38cfa0baa031c06304d91ee613686191b2d120613686190821069e161848083431ee413640a7834e029c0d047b98c3222ca196c3a70659103623a838080c7186420a40618b42199a00cc0190fe6018c030840d025d144e2d487e0881b11b440142af8a262c520e0cc8b1b2d04ce2548f3a81e312d4637406580ca323474d82630c3221bc5d982a901e2105402a80351c1a1ee2078c0650266119c2208e9b0c3203c430682af0c2e184c1548ead10de2ecc332849f097212c4206851f03b2008417d81c114aa1d2c66787c3939a28642a58a1e8e970b0416188cc838307041c083c103fa0de22b8c2450259019674d8bb303a604cc233860d055e019479e886280cb0aa47568bb31d36183464682fb0f86019405f80c11ce61d2a032c2a91d5a2ecc74d860d055e04cc23381d308a619a4032810102590196032886285f7185c30686130c320bea099c2a91d5a04cc3eb857082670184099457197663a6c30c841300aa0aa4131860d055e21bc4148035062615c4431487380aa1ee23f6c2c1058623aa0e0c1c105ed15c602a8c9903b103c615487ed01e215c42318cb690e3263c2ab899a81e321bc0788bb305523a6c30c826310061fb402a803506262b6c4148ab70c1a0abc2ab8ade81e30aa474d861910061fb430682af15be20a455b8871179a03c2438c2a910062ecc74d86190fda20a455b8871108a098c3328035197a140c56d487183ae074402a805115822b6c5188d97060a24040468d9c905313642f4830f105121be1308e9a88cb0c5423286470cc2198c5f3486d8972105a435c6090c16119456548698a0a06cc290486788b213b2431c8631d26221c50b4863944a220c4e645c9877a17222b7c5ab0add218623c84ec86670ed4199485d8c3e18845d7485b8baa037c42648598486233242ac5a50711214623084b5082d211672984149083129c1848fba9077164c7db4831880a09f2415c41d1b8920a67298f6487ff10041ff46918d220fec6854815896e05d21ffc3ff006920461c4866519f5203e22289f290170aa417147fd858e1bc23faca2512ea090c4dc47f197522f520fbc1af046a07da375c6eb17111fa620081088fcb39dc75d47e19caa396c68947df82a6133c5f647d98956129c48b47ad888e112452e479b9a5612a425389308f2f01343dc478f817e06443cd8ef28edb1db40b9478982e605ec2598b108f073eb40ba477d82be17aa3b8c34b1c5d1db666385e08ec301fc1178f568ebb199433084f48913123c24484108e9b183430b853c8e831d045c8859b14d51d062cc859714b51b3e2cc859712c90cae19582dc848f0974314861d0e321cbc13b827905ba0b6c3e080df04621b3c79782470a9a176c39582b48e6f0f041c0471b958e165c570471183de3622387cd8d13611c2e7678dde890312a40a083eb09023e9a140c141094a0a02381c0d10e6d1be61f88bee8ddb113c35b46eb8956254236fcb070952243236bc9d70b222772366c56103ed1b0e67e8b1a8d730fe45f687bf086d1ade26384ee856b3e9c15a85231dda36ea080c1010e291a8630686130c323cca0aac15505ad14960bf85248d2318e40ee468d82fe3c1a12dc03f04b50c9e0ca83268d1703843b6468781b6401226cc46709b118f633e84068c7719f45fb41f98cf607e208ac3a702290dce0448372828b3bfc0a245f9807217e2311c41d1989)) (q (ReplayFast.packedGroup 6 0x76c5ab85a90a7d05c649b8f60813304f44c7817101321f642548b268133097422086290c3a05e40fb8b37095e06ec38c87c901323aac59a84bd0d7106ee0dd8f6083ef0b0c30e8a370377165c59341798586187422281f71ec205e40dd420b8ca612bc48841f784ba18a430e87190f9209e413b85490cda16a415a8f3d0d061b3c21c41bb85863f347b08fa70b2e050459541718586187459d84a9088a2d0c2918fa7165e1a0c21c859b044a291a09ec4410c3a245c48f88fd108a247412e89151112165c2a4892112ae08943f6411182ca18a402482b310c6173c54f87a90f4e3f3438b8171131e09745fe82c319aa316413b8fa71be204f40888b55037606f61cb8b38837706bc1db81890c5218740de89510b1607dc2de86ff09f22c8c1858425022d044654f87a91f9a0b0c6f881ef1f4e050409c825d0f4e1c5c314827703b62ff466a83b718b2062425e8e590c3a06ec08884af06520f9c30586150616150427c84fb16c6167415e4111858618a430e8111166e06f44a882af0b1607dc262857f0e0906ee1618b3b12363ea40bcc653095e161c4884171953e1ea448f88fd19aa16a479e89170fda23ac4448d5682cb218c02482b3150a019447c8a7d09521894539839f11f229f423e8a730c3a11144f88a7f150229ec1f5814102f215245448a8701fb18e40dd40498566218c23b80fd04f601240b28ab708822d5448e8171097a0a0420a417184ba110431481711f4e1c8c3418fcd0d561f3c47d8099168105c609c81410fa62d320b2c477153e2adc3d487a71f9a24b47d3891d02822d32024c27b0c5211dc30e8679096a082c2208409009224240b884bd05022bbc37688748093097422084b50cf218a42ad804905ba13bc25e866f0a921f243e58fcd0d5637c47d3827702ca06146ab858b0d69012612e84410c520cac27784bd0cde336c02485490f921f2c06f86d31f9a1aac0cf8df104ee091c372432b84ba11043148d5b162e312c1958549097a16a4087841f03b624843f289188ab712d433c891f09de12f41408bc5169d102625a867908ee2ae447e84ef097a1024559420b985612f4105427b88ee2a1447c8a8304f61104312861d0cf212d42778a7b097a10262cb84ab1ee509ee61584bd1506082e23181718cf212d427740fd856611dc43180fd088225dc0b8881917362d5448e8b39095224dc30e8f611ee212f447d4171888211dc105825d04f605c42048aeb1cf212a42ad859715d1156e30e854912ae2bd2204c44108122c9c2cb87d90309102622082dd0336066431485cf088a12a40c285970b3221ec43b8b2908123e9c39186831f9a1aac3e7872f1e7e344c75782db04620edc76444098272050465a8b2a85bb097431482dd1ab62c5c625871f06561cbc2a483b7083e1b4c0a08fcd098a37c43bc82479ef636ea0b8c27b0c5211042e78b3b15e611142548b43081206640c28b2f0b36148c7d387230e4e1a0c7e686ab0b761f3c39782471e7e344c75782db02e214b42ad83b70b02225a291c139196a246a204c25d0c52356c58b8c4b065614b425e85a9021e076c3f28b5e84f7110448b891f1212245444485970309082e23b8ab9156a2aa447e84a914ba061633c861d084e39ac7b887c9047612f468984ef0b5219942f740fd856611dc3f086290ac219143d487a70f623f342e987170d0a30ac66a83b7156e09747d38df118b209ec13b807d030a03f40d782350416148c4ac86e705b605840b2868908122ce2291c6290c8a1ea430e89090dbe2bac0de8d57055e1b3439685228ac31f843148477153e30ac66a87a90f4e1ec41db8fcd0e2e1a1452f825d1f4e37c462c827b04ee06140d78235041615844ac86e705b6066c0b28c39037a355c77e86cc8ac304e430e890915d605042548aef055e32d4576420b953e1ec43428c2b19aa0edc3d48b3b123e2bcc7d4895905b61584105819b070d297e23b8ab9156a23f47d48a5d8b2e2aca3f0ca8514e623e453e862509520e7e1cf81bc8f0712dc3c18ad28567218c15987e108821e5e1548bb319321e5c09b47e190c60acc3f0898f04ba316408789b585522ecc64c879702591f863f08a8292a30b046ab47e1856625dc4c789b504ba316408782a9176615c43f942b385661f844a88a5d15e22d5452f844110da3a741fb86190c2a184430584b918ee120402e8ea694bf097425c8e550f523f346dc856894bb218c28887e092a3218c3f08511156d1f863f089c2926f165c59648fb84ba18a438c87c91e7e09e42a4866d03b6043c4a88b568fc3263c43182cd056623ec49b8a5c8dcf097472a8bfd0dce1f8249bc4b70cf218a430e8937057e21e42d288c10356194c0338af715de0b6427d83eb061634da47dc8fb14bb12dc33c817502723e9c39186830f561f3c54f8eaf0882300a159c863150a2a0c53982b30a2319e447442b385662a0a1cfc59714f50ace53e8a77057e187433c84b703562a242c582b30ca60b845158a7b073e129c1b887bd0a210ace2c58a7d0c3a2a041598a7a947732845ae492d9cb23e2475584bd1f4e04e43e94155838a24b4652837102a928de0a084a518b528c67bf853e87ff2cfc1ff8d54945f129c59949f18882070c53f84af098e1ae24e3c7d9164d02f612e86250fc239544ac87a90f4e1ec45fe81831f9a1c5c34283b71be209dc7e980df0179) (ReplayFast.packedGroup 6 0x2e02159c557141109ee03281c2848f395474a87e0842b3a7c10a42138c4a19b20e1c27b1e56070c4de81c3056615644f641c3856609ec00d88750a6622ac12381c50386084c220844505be0fec4dd84a711210fee5a4863907f6222216fc4b7113a05ec0ba88c301fe04ba109c9a50fba32b44b189771376129c61441c3934a32b436d821303862d6a109c8790fba18745d58427087225143d486810c52225c1098a2a848f22ac15988750a661f7413d8cad1b6e375418088870eba0b7c123889085bf21e42ff84a715d229045988a7b05be2aca3aec3010fba2204220875c910f1f745d58879110e070c2ff48ab856621d429989cb11aa12a4448489795162d6c72a48918c3a224c4d24889893a3422299c875056622244e182a9096e1fcc12bc53304ad222643a87e90c3a071415986db0afd1fa665687e8910f292c3ee8b5b0bfe0b0455e48819102129c5cb8a59151e2bfc16f8ac6910317fc44082bf058a28ca440ca3d05822aba43ac559056625cc4d082c110ea129c4ee4875856632b42ac827b131218a443a8449128921de17d826890eb161c7288dd48d6f238c1648972848f129c24f84450882375433082470d6e2ca20e1c64103862d6456c8a45048623c4443475d8eba3c243e347dd8fba2d9c2c78a4a901f32b44bb47dd8b12165452447ad8952129c49742b384f63cac43a827b1ac20c043208027195a1f74407839f0566187422387ad06b224cc6548b6a901f09ec43a87dd0c82009c46c86250c8a1ea443f861d13d63f2c4e747dd90ea09ec6568641073e21dc59e8e7917361124222880e873f36d40e78d61003613fc31c82fb073e0b347b7861b07fa1f7243fc2c9058e2582407ca430b1e203a43dcebd0a7d21de656827b1b6a073c0f381790a7d21d613d8db5195a073c0f38ccd0c1a3a6a422c44708922e72407c441088a29fc521880f16511f864b78a15016e21c216fc1f319fd09ee16f8cad0c8209ea3c1c6790bdd0b7e32088630f0614a416f87e0903319042ab809885d332b44c142df8b4a3264126867b05be0ba2407c2c5094e061213dc27b00911e0e3208cad009218742ab878313ce28544b7899b04ba31943f6c4a713ad1fa617d8fae8fc31c3c6568641009209ec43887830fb30afc05e4783995a25dc2ab89828ec701440bd472d858a0afc4af46958e5a153434a8a208e5b1cb45ee858d17291cb62c4859317251c9e44d8f2c8db71b6c2ac8963002a272236dcf3912e50e3e36d85ab071d1c964f4854d13d91c8e5f5838f0cd91bfe37f854d13d211144fb46ff93da11144fc44f19b6e1bfc1b08dd50cca19845ec849d09e11c7e4e784ab11b11c2e25388d68e0b269c4d48c8713551bfe6ea86650cc22f6424e84ee8df3169c75846e78dce26da376c5a70e151b9e2a689b28db728842a68a1a8da7283c2a68a0a8d9b1b3432088a08d9b15642a88a1c8d670b044b0468988aa0db233fc4b5078613c209ec4c909e1030e09e85510185190e3da85208bf718742a8897111c232a44ec43d587ba0f5439a45d1888a2dea2dec01b115e231428f45bb8b8217d21ecc3d913c916de5298cce8ac30c5423385608b1714dc4e145819a5a08a22bfc96311aa01c44dd42df8cf60b7c4aa8cd48ac3147c30a841288e70194239455b8036149c290831b118914de2a88a0a8a471ffc666436f993e3c7c1b744f5894e24aa23ec3030b362c5223bc01b0b4a22a42fb42af9cba282213fc27f055e0b0c1648a2c889f00cc01081d8885712ac5b84425806607f220ac5370c8614dc4e24409803603321ffc4a1094e274a1ecc4a713a90e8605f8e32873f170c29d43978b3a16fc2f6400980120512198c61500550cae1e983db01990c2e40789e4860f0b2c09742dd8c2a104215ecb43088a2cea159c9bf088a26f2157c2c704fd0a8e33c82db04760cc2140c67911560f7436d84ee84f7155c22489e6848f112444842258cca198c2f742198b8614fa10ac5571769081e1e180cc83ef166c10c41bd895e13d427784c907b106ee236817682a305443f441798b5233520b8c589142905961638fa882ab0fec473413d9112271a04ec5db0ba22f2a04cc86300922a3404c816516ba2d8455f813d124605c45a981f9149a16641f98653096a0b0c48881e11f262da40f98df10e4a02742dc8155042d05c6252814102e2392c5a54171889e0a8c37c413d92462cfc0b88b53095e194c25482c30cf6097409e8911118207847c98307166629345b481f309f637c410387250b5202742db821508560e820b8c2c304ba187c317814107d63e9c39187270d6619fc27c84fb02e2120a0b2c04902ca2d720b8cb650bf62da20b2c09905521e0a04cc04916ba01245b088630cf204f457c8abf057e187c546862f013211040b88923146e2d4c2578111095205920b8c679157e2be415f8a8d0c5e12dc0888a2f11d22cfa088cc031ee502660248b61027a2be455f82bf0c3e2a3443f88810132248c51b811116a6059651d8b3e827b165c599411189520afc30f862f146e1ff47358fb907623dcc0cc819b04660edc3b18e4d060e338204cc8630cf2012457c8abf151a12dc0d58b6911d22d842c582bf04ba187c59f83ff16a6194c1708a4d1666129c6324049809201940b2886300920acc088813d131e02645aa81bd04ba18a430e81710e321f2413b85490cda))) (q (q (ReplayFast.packedGroup 6 0x11fc5854185830a09ea05ec2db0dbd02de00a80bd053e02dc7a183150c2a365a05bc29f017a168c05b801506a60f5c33c886f07122e9c1e18caf1c3d0d4e14f85a3002a006c1ec83d11bce3a6c13681cf0b7a0d4c529830b07fa04741fd89af057e26621fdc30b08823dc425e843686a70a7c00a801b07a232b405b8e9b07b2189432287a71cb21c5c21583fb06a619b42da852d1e7e267a215c3d90b6d0f4630b826104c622bc67542dd933615244ce429f816e02f400a8575055d02f605b80bd002a19e41eb8e8f0cca13cc1e8886e84f710ac49c4103936215244d940bd8206005405e8f43062a18547b24103820602dc13f86250c3a249c52984270f9219b450585b51419040e00a80bd0552168c00d8c9703ae073c13d85bc817b0abc05bc015017a15d465680bd0a2e3a7c25c80b70882241414f8f1f017e040c097429f90da30fc48240b78a2e0054312829f0c8a1ec434287a71cb21ea47e6866d016e16a439682db04760b7229dc1c104d614e618b830f1169145e00a80bd0aea0f6428b40b7995a26344b68a79016e2c6a21fc78f05ce065421f4517817a145c2ba80148a2f0a7c529830d0e5a26341608a38895b1cb4359898c881306540c8843c853f02f400a8cad00360a7c25685171ac236d42048311187e3b9444e450b8a161502256ccad0902005214fc0bf01820b4c14f44818cf63a6c15489b50f2e0b9c22e810087f70fec16282bf144d0fee53882c114510f1631c84ac817b02f400a83c501e20e7a1e2c44701790e7e5c289d4830b12a42538928817b02f40c283fb195a006c1cf80150a2e3cdc24085a9078a033433c8cd508820a040de84da890314e405e43fb995a0e7c00a85a31b6a073c79b8ef303ce0e2429f85a9078b0c2c66a4185817a00546b0831906220aa400d85e882530c2465440bd817a04a424083fb11a60f146678441030a23721e2c2c5119904a600a8129078a0e243328e8e878b04a405e887f002a0f1452a858f05bb119c112841105ba182c29d43c590fe2954186c581199e3dc42d48441061612f421d4129817a09fc2bf80bd195a0b3413f8ef3002a0c342338bc502520564621430d9de6356411d8015061a15f41858ccf153e1ec434282db078a2c622c7c5a90b0318743128c668aff00546a784bd14aa3dc22bec01b0fc63cc2186c01b0bce0c3429f4537995a260205ec2a90179120647988f4817b019433d82eb017a15fc2408015017a0fec52a8536890313d465680bd0036120475e82190f321e3c061857d0aff1d2c468457d817a0fec52a888487f732b446740bd80ca02f416482c312bd02f652a80bd002a187421387a907f614dc1c486651cde2c8229bc3d70c3a109c3d4867b195a006c15484811d7a08643cc82e7032a39bc27643fb87f613d6154867b05d50fee05e8629195a0aa42408ebd003608643cc878f128a030e220830b0c721b642a040bd80ca02f41fd84f50592030c656861d0a6e15f403881f314e914de0e287e889eb32b44bc4481995a21da223c71f09521c2a20dc63919990fee656895c86df348417d83690dde0c8a0e1c2fb023a239a094c92506dd030e656897a817b32b44c34015817a1b3405e8641038602f406188d50836258c16489bb095627241fd8015101e106c4b1861d08721a0c4d287af131d005606189c9017a106c094861d12c6168c1548c97038a00542bf40c3817a106c06186410385106e20a821583a61ed47d940c38aa202f406188e109562762061c0c30aa202f4656821500ca0d4e4b889d9130a26cc2cd8c288187154405e8353018613d449d43538836154405e861d1b6625c447089d9042a0d4c181859b012a355458a837114020fa43de89f6883702f429b435392e20b24470427b806217a210ac35906a617ea0fcc11d0db1070e013841482a316041134129882a02f66568641017a04a47958098825302f40e18cad0c82006c0fc80990fba09ec10a84b907ea120470684411172099c44e880f025205443148463088e21e44a24215817a085405e81f904f618743ee841b101e108c7c489a50db6224c7278abc8a23073c44d4481803622cc6db4447921a2d321fac4b91c1a120420883f7113907e605e81c3195a190400d81f9004e35846da831b07f6073c44d827b083625dc7968641004e18741fa8539084616a476043fb87f629042c68a4887f7163c2cd8b30842b235425589ba83f302f4024ccad0c82012205ec0bd1e5607e205ec0bd0ab2070c10a844707f63a7c4fc43fb817a156431e821587f6085433e81c311d202f42ac85110c7b0d641a9861d0a2727744b98ca911c5144610a867d038623a405e8a570ab2277435b88e30956333a1fdc0bd0ab232b44c486db136e33fc4d04215817a156450741f9817a15642ab8a16817b085479581c3042a0fec29481f901790d1e1a38d40817b155c65682cd0b4a0ba4438870f057e02f41a38cd110ad07e60e184b50b4a006c0fc8f3d034a24441ee82d900ce1dfc31e43fb842a3cac15942479b561dc469f42158386091c10a8cad0cf212d42d18db5039e199c0f386071999091e10a8cad04f6091c223839f13e5091e10a8cad1302144c29c421583860fec28883fb038608542ab824705d10fee13d81c307f60aca299c947094624a21fdc557096a187465080b511be275c4fa89ff10fe295472442df894a) (ReplayFast.packedGroup 6 0x5c479a866518d60c546db800f02f200ac00d813b0762073c44d832308820e7c16e422d80560f64656817105f6003c0bc802b0c52187421387a904da073c322830b03d3079c20d41d98ac2119c3328b5082e3001c369802b84f600546228629001e15340038015195a006c01584b700e60d4c0b88a1b0dce02cc744897081673b3c05988af03d105c625b81750f8e0d4c23681711e5602846048da88057001c015822d0e4a3ea43e4838f1a25065e17d8e9a80e70aa474d8bb31052098413181d70b7a1984332825705d5003e003800f141d018e0cb8639093a13ca007c06318e6018c0038cad0c8201cc13384b7053e3e9431c800f05f609b43b181d90ace142a14fc00704ce018c25b8cad002a11b40b8835304f61c943e384b70c4a18744ee84a71ee6044425e866109da3c340e986f484cf001c312864100563e94015800704f61c9411684a90c3a099c2118e59000e1c8a039c01508da001c320867d10060aa40bb82eb00563e940038cad10520dfa031c01508da001c656801b0c82018c14f84b70f8e05d46048da9025e3e9403982fb04da0dac6c98f451136072c61f436b80c6001c4fc836f13d90a7e0318015000e19047d2802b1942214479683e706d612f432080071f4a00542368cad09da0d8c1fd829e86d7001c4ee82670c3a399c5024063995a189400a846d003609ec03184b707ea05d43e38353181236a41b58f2b01410dae00389f906d61c92031c0070c3a09ec031802b0dfe08b4392864509523f021d8c7b91b2e075c288436f800e22f41b5cc8713b90d4e18c876302f9018e0038015062a05f40e781d70036226c63e86eb195a0c8c2288063088209ec4a24323862a104a13dc0070d2a3cac52b402b8a52001c00a8cad0c3a09ec0158f2b14ae0cc40b8844708721a0c382832312f627ac4b387af13250c8e30e84390d061a642d7897d110626520b8c6390836079c0d984f0805732b400a800704f60cc40158553142a279c46f898302e226c425485af05bf27d4191896f001f003c16f43238c523a22015ccad002a001c13d833100560c8a198c2fb1f5e1ffc29f8dd30b9213ca191c007021214a430e89b7117a10e434c868313da220c4d042df995a053214fc007002a18741b6836b078e0c04289400f995a005417d846d0036003c039812506a61a42007ccad002a0bec31c836b059a1a3c377800f064509ee656827b05f60b7c14f841a85bf001c13d830b1e56295c49382dd8c3a0ec465687ab108e39544be429f83ce073c136413b83ae04ea13dc0c3000e283a127c24f1289099e0038a20849f001c45e422d91c6153447042198a6612ac16f41bf85ba2a420d2c1a511ae128c46d41a5895612944e9402b8f5a00aa0cbc5c91b7905e62c489da82a30b0c51b4109995a2622061c553141102f60038fa2816f2eb42228bbe80df189c3148a9880c7189c3148a9a80572dd4255893e804712e40318317061e01bc45840078056001c05b85a5002a02f4011867910de19fc14f4023802a02dc0158022817b005405b802b07ae008a015c007016e005400d819703a2072c44d8f45002a02dc00381970396074400d802b113617a41878f64805732b405b802b0036005400380bd0b86065c06185a50bca362c454824f03a2072c44d8267184a0f147b2839f061e00d408d8109027227f472589f28187001c05b80150056065c0e8801b0396226c2d285f70cc6357205ec5a5195a006c7ea85ed0cc6030c007826d00df072c02ec89b1ab900ae00380b7002a006c03784b90662018c0158317061e182c308861907ee22c402e854080df02dc00a83db0b4a32b405e85e71faa030c007809f00de14fa061c6190c1a06fc3a640bd87b616940a88f7f0d42003c04f822d03963b3429f4007817a02dc2d28015000e030c0d28219055e0b844378d1f0e39030e00a83d7000e02dc011c219055d001e65680070b8621ec31a826c800f02f400a8575017a02dc01181a5032e072c2d2801b04f622a47e280c3000e05e42f6427b816e008c00a8f2b0b4a17dc2f8865b04f5008e05b8f2b002a32b4240801507b6006c0668197195a0b3401140c3995a079c220830b018618e40c988950869053617d826a804732b405b81cb03ce074400a83d7017a006c2af80230236053434884d08047006c3b380230a81065e65682fb04d905360a6811b032d0b762228a96817b005405e83db016e093c42a80c1017e11dc32d85f10b9a086413dc179088232b4185863906dd02f605b8015017a086600d842a817b32b405b85a5002a02f410c80cb07a6006c13d8441055e19e444f84ec84f702dc00a80bd195a08641e981a50206189432287b10d0a09ec11d8fd305b909ee42a82ae8433169410c81e70e0e01ba05ec0b7002a006c21583fd0c4a02dc00a801b061a02f442a846d1152353c26484bd088e005405b85a510de16a442a823b07ae19b43e487cb0f9e1dbc3d58685153e11fc4d5844504f511fe1518fd3086d02f615783fd016e0c341858cad016e169405e823b19aa16a429f8f7f02a102f646e80bd05860b1c4c64437858e2342186c2a9193102f618586250c8a1ec434280bd05b61b0c18643fd816e005400d83fd0857074c1e8826c87fb005405b85a5195a0f1414f82ae878b117400d83fb078a03321fdc2fb112a0d4e0e5826c853f0f5c33c8ba684f7)) (q (ReplayFast.packedGroup 6 0x1ff47358199033616047b88233076e31c21b5c36b094e12a447644cf823e133a16bc4b105ad159e12f82fa89d719e4275413d8cfa04f2232c86b08c9065e65681968253188409445618c4221022afc0e11099027632a809c8a7f0f5c408453b800e168430e85330416042424e88e313420544502453785521fca299c24d10a914be4b7855312e5145e4b7854912e1032607680c8899f133c66144eb87ae12bc275436f86de1f1a289c5010b3e0bdc2dd8cb88a23047431f450d8cf218da250c6410941142e73e8006856b187421c86830d3218944cd898311be3ee420c825d04ee09e429682b48a1312bc19444a1976609b40fd82b305f6128227ec3fd10c513d62ce85bf10dd1286250800704fe18947d1810309ea127c0f0892689eb3e8c30e8ccf054a1104157837f84760dfa250c6cf12de166c4eb42b383f609b430c8f2d09420acc04c44a18c3212820fdcbd9000d07260fd81c88993168417142ff8cc60bfa175c5a307110b9e2298b78811b23944ef808d12e902862598f1280a3028461f805084433a6c1548bb304c60bac17382210f11014602887b8893b12742648a1689e323741618998886f0afc21b44c98b261b5a256c4ad129a128c49844ad895612945c144a18a723d9224ec5970dad11ce23989730b36277216fc2df094a12a44f1430b86162842240c0ef07c111fe2fe8006807b00f452d859314dd11ce2ca859312c910560bd841502e910d621a891305862ac222ac61f0df910fe02788be844f07ec1134435858e0afc483403d8b3616545cc4025807a009220ac053082910ae11d895485cb141c6914223844628fc11182e487f718bc66e43df87f60f7a1e2c0330789105620a817a86fb131c1be4415814202fc75943fb85820b1455843df946a0afc51f43d59c820d2c6a442698a5a14ac703417782ee09a45ed43c58a1a160a1d8c62f0cda13f43e5437f8cf2319c7b985a9097a089427742e5858e23da134c5910b2e2e62113cc23044d094623484110cc6192a123c32904e619946928d530705088e16482c5122506c62c88ba282ef164c2c88b90824339146a283451c7d046615481b102423d7c3ff811882430484137804d05c904866568121055206c4123845902ed051613781d10bd104d6160872b14c9048665682a90242184c13481b107be311c09a81d31932218a09ac2a90242184c13486070c220f7c33e81b107f60514173843f05a5048609a83df055206c422c8120826b0f7c15487f304461f5c12883df0cfa0aa40d882e708b204d41ea8735099613b2111c3df05521fcc15481b107be311c1d8837f03a619f41118bf1063a0f1417343db911602621e2c09907b60f121d8c3df0362105422c840907610dfe15483df0cfa0dfa20ac80307bd102e32986511d8d0b8e3bd82e287bf0a74123c1b11d32065c20582a907be091c4504413913a140c3328e0c88170a7433d82a905ce3e1c27a824d0fae094415480cd0f1e15c413743e78e6633246eb42e38ca2141c0aa41f58b3a17da0aacd0102aa00d20d8c1b1055207d415481b107ce11cc15481b1053a09bc135824504c60b8c38a813087633d7c16941b1876219dc0d843b1876211cc33e81b087fb16fc5188d8887db0fb469343fb9eda0baa1fac3f50a5a14bc71a43f59bf614ac70243ed9bf60d146ff41b1855206c4173420d9bde36541068df287cf1fcc122826e87c7001c51143db87c60b4a1e9c21b12910b9603b80bf01d60b4c40541f58cee315c13741b184d604040964003807600e40014145828a0b920cec1f5033a0ce40d843c58a120f146e38d3e878b339419c8d3a87630aa409b438f8552326c306826a86ff0bac1bf82e686df30fc37a886086d723bc2558a4e86a72c242228b0e85bf236c25088d885af0fcc16f82f905ad0cc61d485848457021c041822a8647230c6934319896e1f1c18c817485d312d475a82e886333c7c75c42bd908a0af2039c07318ba074c6698bc31c1a0c6c45a42e9896e118c4368da9060d026e25b817b013611342318cb110d90b7e1f9840b0fa5084632984af0421018e03182de838307bc6f84063838231dc189806285bf09bc43981c0827b12bc09e42dd88c604da14fc4150f8502ce07080b2802b0054143cc77076109ee63b853a84cf31dc1fa4257899a219a127c61d10b904061438100839307241bc422d80b23c7204ac4ab012907961da87da82f3061c3bb417186963e2a002c183000904ee76f841081670e9c7ba40178102005a039cc5d03c9018e45c826e802b31dc459400f862e226c612400780c602cc00382a91051001e00a80630166003c003807301871d2c46882c912bd02ce03180150186169c00d81d30a4e0c6405940c3895a003a05ec4551a21018e00386411f4a32b40cb8063001e001c4db82bf1341018e2a9800f195a065c4d882bf133500ae0158903058e2ab2015c2bf0586243a007ccad001e15340158985195a00ac09d80150186001c00780bd02f2018c4bd8979190e25f209dc02b0a6d030e05e81d9002902f6015800f0aa60ba2015c02b017a030c00740bd817a00ac00785530c3a12d465080b5142a27d44ff83ed13ae12fc73340bd8056003c061813b017a00ac0078553000e005465689e7142a0cc422282df136104ee015800f0276154c3f689e6827700ac314824e817b02f4015c22d002a) (q (ReplayFast.packedGroup 6 0x18bc13b8ed71d55045e0e981fa820b12dc0f040d58c323a82001c3450005029611a89b080eb02242d1811b1a1a01d41bd83810bfa2f6406080cb0782144c0e885f1043619ec12940758b46343408d82470be20f042bb83830a4216fc61b85a30236091c2f885770a4233ac02a8d0d07820e0c2df83250ce602240528cad00ea0fcc3e981df113a18fc2198f2680eb32b405285a31a1a046c12385f10aee0f041c185bf036602242d1852119d6015418f83250ce6198c0f181df113a0ca431f87df085e121c03a836c814b32b40d9811b048e0c943318673014a009c2f885a31a1a0f041c185bf0ca615dc2908ceb0926041431f8bcf072a114c35c40a58236091c2f885a31a1a0f041c185bf064a19cc32985770a4233ac24981050c7e10640d983950c0a157404485cf066e07540798cc102a603fc3b980cf03a6029403a845d0506062406a8d471c1636843798e1681ab035408b41899b8634cc4658834822f33dc6c181891069035606a8da51a1e3724020833081ab016c0c48117106a2c8c6a18d2f07520352141cd9f1c3a372c7228e151c8e01ec11781890f4907562d1889d0a4107360ea81cd0069000e001806a848f168c6868f25185e194c123848d051232e41c186670cf6074c6ac42478b46091c2908283048f168c68686150a02373417f82468507046c14185e50b4634341e08383072e362c5e786530512122c675805501120b5c0ef83d11e4e09ac14282ad0a210b5e044889c8507168c6868ceb185e046c04485ed050632e4331867b01820efc16b8329179e1004376825285070e0c2808c348367046c2d186790bda0f042bb8ceb0a1a17d2096c5a30a19046e04485a307720c0c28085fd17b20ba42fa82f902360f5c1ee82a10fa623240a9889c823702241dc85a3060614045ec85fd0bea0be402a811b03c6077a08dc12d0b460c0c2fe8bd9039e0ee42fa8089118e06cc195811b1e4d06ce0a9832a825b168c18185fd17b20ee42fa82e90a02194415083e107e61f4c0768105061606cc46380ff1d7a0a0c096430b995a168c18185fd077219442808bd90bea0a841f982e90fa6041427484b1061618fc23484108617168c18185010bfa0ee42fa82a1096202d2082c61b0372041446343039a4a3e5453642e98bfa06dc32882e90bc63212174cbd90a02168c1bc81d318590b9602f8081075a3d5a167c4b9178a3a7443683f708290a5e3108296857b30b43a842318c42352a0b8c2cd00cd035606a876081b7036c1188170856b0e941c586ca85670ce416742af9e2a3bec21483b30a321d3a01fc03f00d61aec06c8de4854735041a08d4284af0ef42e5423592de090c50b4221888627344ef89ef13f625d41f4847c835f06bc11a8386818f0c5406342199de6356426d42118ca2167c5d04109994204220e8c59d0ee617b20e4c5d116dd06862d08d9309ee3d1418b86150392226a030c65100c1065e06585cc821311846c98e9f062e0dba081c3fd053d030e74f82e8817b01bc05e867b044102f6320850f032e3e92037c50f00de275403785970aa615242ab80c309e202f2061c06f0056030c0e581d100ca190400386510aa6006c0818a9f0f52174c1868fa513da141c2b3801f02aa27e2081c0070c820abc18585670991030e061811900ca155c00385530a92160c015844f00de0e7c3548553000e165c3208ccf08820abc18580fd06d225cc4f683c7025101be03780070aa615242ab89dd137613d44ec406f8b2e01bc2a985490aae02f40038641020613f427a89b7058e238a081c103058e238205ec0070afa15c4084406f8056071408c85530a76154c2a4806f11c6187429781f7047614da037c007023219f430e83d70a660e5c0fa851711c208ec0fb402b83f610dc4eb843703f600ac0378a0880572ecc0fd8437005501be656843703f601bc0c28ca1043101be0fd8437017a01bc2bf8641034216bc00d82b313cd068630e84270f921cbc54c837f05b6344c2eb8bbe80df1e7c037413386e207bc17b406f8b2602f40998257086e001c32881fb094201bc2c382110c8a110415a82a3034202da151c4410b0e195442b82a2856b2a64552844510ae2a4a108c5870f521e9c3d88fcd1cb21a1433782111a522b8433c82b484232a6455284bf04222a8215ac5870caa1e9c3d88e590d0a19b421582da85470af41eb886f054616a466b41339766001c32881fb086e164c2c38b1f0266215c58c4133976607ec21b8593163e02f4587890f0b0e2c241a9813319aa0c0c58c85a910de2bca05ec007017a1e7c21b81fb05ca0ad4639894e85cb07ec21b8185056b2ecc0fd843700560ad205ec0bd04af10dc0fd8a08817b1e7c2c985870c8215fc21b81fb0b1e02f4250825717922a9438d8fa502820b9455385a907f5095e33c83fd053e0f5c43782570b8211da250c01b094102f61fc84c709d602f427e44eb9f4a13ac14f458f886e07ec46f457f976607ec4d884378f3e15fc21b8bb30afe234c161898c8aff001c2bf85530a92155c4ee89d9137613d44ea457f8b2e154c2a485571766001c2b881fb021215fa2b8c4ab0b0504262ae81090b06163c1bf8801100a15c22c7c81b102e15c21bfc629128a110430e84270e5e0dfc16d458391c6238446a84f511b904260848977130a13d44c0457f800e15f608189b7134a13d44d745718c3a) (ReplayFast.packedGroup 6 0xe9c1e742659f32376423a86031bc10516000808905f2051461f423f81d237820f8cdd9051a380a0a5cdc1028637040988dfb1e963d020a1cdaf01ea05a402087130f8103a6074814280670abc01940e9800203a446441439bf636bc6ec80f702c205fc0a18d270076036411f86e50dc63b4c781806b029607c464e423f9bf6050c69380d91b5e37640bf8708828737641dc800106ce3d2c1f08e0309ce050c6ca804b02ea027a11cc0011191087e17c804f06c61a5a0f8c47509a9061e2208130828736bc020807b0766017c07b818702ce378406985250d5e3bc437182051e06052c0a1847503e209942128df2841f188c6f4870c8407370407a874e83ff1074214822d1c01075619282451b59068e6d78193031e37046f08dd902c20a2a0c6c6bb18a20ad20b7ceb71a4d05b62fc80d10f25058e6fd80d90f8a0a241fa410183260332076c0e10dee1d62074c18d1bed039e7ac8dfa8017000400580e59c0a038e3bf8df6819f1bdc69340b39da63eaa036ccf91bfd011606b8563012100961cc8044800300040128d94808706046fb81011b8100e63468dd880671efc6e040019bc200cc693803900020b5c0748dff107e1a7c3518f77092e14946ec80431bf203b41c880e2808700cc693803905ae20fc34f8f7701d237fc1cc80ec806737ec0728d9500f637840758df50066380400080e91bfe033c0368df900860e446fe82f91f320a3423a8dd902c605fc05986031b5d02ce1d3805f0dba298c05c856505261b84345823f0345010e0748dff1bc203940218d9480db37840728d9501d237fc1cc80b30eb21ce47a68dae806737ec0128d95006637e40748dff0732039a019c0331bc203ac6fa80251b2a01ec0748dff1bf60e9c02f8001019e03040b683911bfa0be47cc828d08ea37640bf8daf0c0607fc5318e05052601b4480416d804a36546fd80e79bc203a46ff8043874e0b5c06783cb0eae3ddc0764033804a37ec0008de11b2a349c0748dff074e110416b80cf00661ab43728759008637e41e5852507223764071cf9b1bf9010e2fc869f092a1a7477d8039074e0e643ca87b7022a20841e682ef02da05bc2ca849a804b0b5c07280e71a4e37d434380e91bfe37ec1d382d7019e1a9c2b283cf01ce37d407485dd1bfd00161d581d48003380c6fd80011b2a378403d805f01d237fc1d482d7019e060c002855f1eae00cc69380eb0bba37d2002c00501d237fc1d482d7004a349c0758df5045e37cc17487590eae3d4c62f8f77008637f417983911eaa08e41bb84291bb211d42f08dc0808703a46ff806d008637bc0da874880db0e6430282f91bf100960c180050b5203a46ff83a905ae033c0608c8f007200cc35687590ef20f2c1c8839b073a0e646fe8df905f217d430284751be613143168c67041e05b404740059c0a00946fa80eb1a4e378402f82d701d237fc00285b30d8e1d64019c2d7040500166938de100f603a46ff82d7000a1a742fc402580f6017c0748dff05ae08cc2ec855f1bc100066fd805f1c060b5c0748dff01ce37d46f080011bfa02040128e050466216a012ce031bfa02046f0818301ce37d40728d2700be03a46ff82d7004a37cc117806d0066157a012cdfd01ca349c0748dff01c6009410f8c2c804b349c0128dee81c703a46ff83a905ae033c34e86a71df6159466f83cf006714a42e787908003039c6fa80e91bfe0ea416b80e31bc2039469380e91bfe0b5c067800101ce37d40608233045e38146f9857b070600cc3a4400180b21d643aa8ed3000a000403542e985ae03a40718dfe85c70d6470042d781d237fc1a18dfa854b3f9c0c0822d824e3702076c8211b5d03a607480ed1b2a349c11687028547349c1a58dfa845b03b409b822d1c0a37840748d95019e0a8c6d786a3092e05a40cf42a3830606047018df71b8210c41934289864e37da142c4910bc108b611680ed026d08b66fd83b501de37d411980ed1a4e03a46ca803900f6033c142822d1bc2060c70184e107410a166f082850306060470184311b810a166fd83b501de37d411980ed1a4e03a46ca803900f6033c11641e790d2079a141c6731925097e65680bc82d7074c7d9400980ce002478b816a84a7144c2fe425186ea15ba123c1d30c8508d66598fb6838306ac763866682fb070465c40c7818e009a08dc1c502f9027616384a9142e266c3208cad1306001c12e854d14261f642838445089227d44e286390a82076c08d84bd08b2286404e82a50b02175c6a78a16813b28643128587013a33642d4886f08763e9204ec58704760e2404e8a168453389c710841d1c49086e19b811904be078e16681218242078c15142039da617e20ffc16701ee01f402f83b504660a4c531840d029507ce03f878683c70d6c1a48e3c83ab17541e6419d88ea13420bcc47b02f105266168dac806f00840ea80370292194c3288021006200cc45f82d9033905260ef8066806f00840ea8033006e272c30786070ca2079c2e381ff0a7a229201bc02103aa05ac4c7802103aa00dc5dc868e806f00840ea86530cb619743288031005a00cc2f785f7040605244e489c103e6258c34782291d7e2c443bf8f47006d077e08c82cc83ab01dc0608ebf0815055601682fb02a907462a28cb881ab035412841b397b217f402a859f039e0bec171418988de054e1568e8c8237))))) (q (q (q (ReplayFast.packedGroup 6 0x32440c9800b02fe010c6ec8df701fe30243bf828f1c0a1bbc298803503520e3407c80fb0cb20fba005c083004237f41d6805f0102000400580cd1bea0f0c70281f3186637ca01fc039000a000416540039b5e05a40014039800200e41dd800500c20f8201cc0211bfa37ec1d682f3000a01146fc806100721d5c34f805b065e017c0408dff007e038433a8d27054a173c29485b10ebe3812030cdf9004237f46fd83ad1b5e13846ff80e1071606341e58d270eae1d6c7bb8497104236542f5815f024e0a2c6e0405b808a00140108dfd1bf60eb439f8f530eb200e42708dff01c20e2c1e54039804237f4000806d18be00e2022cdfb004237f402d8dae800b37ec0108dfd1b5e0cdc022846d000a016e20c84311eaa02246e04045866e00846fe8dfb05e60eb46d7800106c20d946ff8d2701c200ec035801b0d3a3bec19780e307e900160108dfd1bf60eb46fc800506ce058c6934039833a1b22002cdf9004237f46ff838b01c20cdc6fd80051bb2063c01c82b30eb21d5c7a98c5f066a1b241fa84751c3100e600d80010baa081c7024005803600846fe8dff071603846d7800100720014072403982c203dc023878c804300846ca8de11b5e05a403480028067016c02c8dc1024e349a010cde1008a37e401c8dff01c200841d183bf078237ec701808b1c0a0ce40c1819f02be17ac69387c501da2122010c0391bfe37840228df9004236bc0198061083210c46fd8dc1074e0ce43ba80899d061f02030c0330042022469385eb1e3e029c27184dd02ea01842488384814f022469385eb0066041c0ba84b309a602460ca8df6811300e46ff80451bf21aec35184970066378407080890002068c06640339bc200e46ff80e1008a37e46d78e030306022c0cf815f02c217ac6ec8d2706a21aec34e80331bf5022e6fd80451bf21b9476986bb1a4e3d4c70181ff022901a6074802080971d3c21486d10e8e1dd2022cdaf028a365401c800302d2378201cc23f004301146ca80690096000404f80211c0638046fd8daf0072376407b80451b2a057c10781451bf101a60108e0306e202aa010cdaf00d237e41df80391bb201146ca8e010116008402583811a4e11d41aa868d1bc1022e0348df9008a3654000809f02be37846d78e010072376407b817f0492022c6ff4069808a05146ca40398072380c248818f00d2057c0ac4069812237fc70080391c060efc24885f51bf236bc0348dc101ea1c3435f8efb01cd01a601c82851c0500e60488dff1c020dc46d780391bc2060c070819f0dca1b843748b230aca1ca46e0818b01761b1c03480890002033201cc0451b2a0dc40488dff0efa349c06e8038812301146ca83710122380c053815f0bd602ae693803901b23782053c0a7092601146ca80911c06380411c814f0bd6177c6f08d2704b637e2053c0911c060ee47008daf0bea0e046fc8dfb05da101419d827c812312440c7828d00623aca022cde1008a380c6d7816900063804045c187032608e2022c371008a36bc70080d3030605a4001819f043e1b946fc8f5300ad011669380d1007338046fe8daf1a4e00ec0228dff06b60ea403585850d3a3bec0348039011501a677d8dfd078237ec702841d0b5a0cca01cce01008a37fc693835b1b5e00ec035869d1e2a1ca46e08089000217d423a80cd1b5e062c01c8de0808b38046d78d27007601a434e8f150e5201146e0408b9bf2015e3118dfa808b380469380891b5e00ec0008dfb083a0794702876b1bed0106125806a8027000c009816e804b0f8425a831c8027000c6d780410bf21af434e869f0d463bec7708497004a004c39e8dd8802737d4102801b1b5e011402b8e05011637ec05582ed00261e14354408b9c0a32e47ca8dfd1bf60bcc05540578002179c12c82d5014e3782022cdf5040a01546d787f907a606d428e851b021636bc07980f5117e370413a818b00ad00961028209185a37ca001cdaf000603d46e080f71bb2022c3b687be800737fc6d780410006380405d80251a4e1b042fc40259bfe00940018e01012202ec6d780411bf6011408686bf0d8a02e42b680d71c06107422540d785f236bc1468264808b37ec0018e01012202240008045083a10847018dc1077e0402022cdff008a024401282f9009e100c18f808b01ae17542ee8e051bea071c1b98899099e04f4663894281af37fc6fd83a70006380405d80d71b5e010456740bb868237ea048c0031c0200946ff8daf008200046fe83910176349c0488337059502466d780411bfe37f41c880d701221ac42b283a5079502ee1ad816c800702ec6938dff01ae36bc020808b1bf61b0400140bb804a37fc06b8daf009e0d946f081271b8202ec6fe82f90082229c6d340bb81ae01041c88ed5012100966ff8daf008237e43ca873b1a4e1ab43498025069a02ea012cdff1bf21cec35686930f2a349c6d78041004a02ee700810b1b5e03d411640258e761ab434980d7080a1c340098024808b37fc06b8daf00820a2470080451bf20d34202873b004a1ab400980ba808b0a2470085cf1bfe36bc0208dfb06820e9c02283911bfa0be46f083a71b5e01041a08045072237f406b868b0eb6125c0cf8525030607c2144cdfb0b9e37fc6d78041074e0a246fc839906720112144c28900020d9416542898b9e37fc06b8d2707da17e435385651bf6) (ReplayFast.packedGroup 6 0x167c4b18cad08fe25dc180804311aa04644d289cd022e258c162859f0a0207ec4c780130882099c016404b8206218a023c5a31fb500460088042808b168c063404380e204cc04a4041840a11cc1218989040a1fd4120823d13ba129c314881710360b1430e82970c9a16046678183076e1124507855f1de204a404e8011195100fe3108e6a80730ab41374031855a0352016cbcf0579005e18a847e8017390c70e8d451c7e38241d680da8013168c286800908c611bc00b84590016168c016800716ee009c1238223044100b600581188013168c00481d71e19002600b8153000e168c01c851f060219e400484ef096a002c25b84ed078e091c0168b3f12462ccc5268621195100b600585a30cf2002427784b5006213b414084b70072147c08c8e8b013e005c181802d059a056c01d402d8b4619e400484ef096a002c01c851f0cbe12dc77782470232088c18f802d093e0d74110403b988600a44ad894d189e24c201cc00b006219e400484ef096a168c77786090c8e146c1f380170067001c4e64031801600242d1867900621484608860f0c2e182402784070f4500c600585a30cf2091402685f707ba01da005cd4f0013002400d85a30cf2002c01880170b4619e4065803900663cac5d34033802e0e140ca806700623d7401940398062005c2d186790bde3cac0cb4031801211e401882190036168c33c85ef0bee0f0c3bf84df038100c60188009003611e43bf86790909002e23c8079113d00262d18679002e006c00584cb174e168c004860f09c900261ee801b0072115c1eb80270146005c1c285a30a4219a400484e4801713344518d611b6a13342d18679113e17dc075800b0d1231cc02a84ff063e2b9c5c38a6702a900e626584cd0b4619e4454803907ba17da01cc4cb099a0332019c4df0cf2338c77940318232168c43740218c120cfa00bc94b002e168c33c85f707ba140428f82eb03c212dc25784b511fe17cc010831e80530d7c1a340218df20f1200bc0170a02168c28f802110de04b40e34021802e168c280851f0ca219e45f982a0802f14042d182f7185e2f62009ca9f19aa1ea42d48fcd02f90046180847e801736d43038522800b0aa401880290bd1000e07b816702f100066f08daf000200140c1800b1bfe000c0708d95002237e447f815f033e1b945918dfb0406002c6ff8dfb00260fb41a08042802700846fe82f31da63d4c0058dff01c236bc196803b1e46349a008c0110016000c6ca8dff004237f40c68322802337ec19b800b000636540028dff030600846fe800105e6005c6fc80131c0210741968743092e00447c04017804237f41798005001637fc07083af071606341e58d270eb200ec7a9832c80270cdc00580031b2a00146ff80e1030600041b280cf0dca00440cf400b800a060c0108dfd1b5e004c6fc8047002e00e4005833706ce349c6fd80d900d63b4c172400b802e004c6fc80211bfa00141d781830102002c6ca8033007e349c02c80b31ead00ce06c8322801700e400b80131bf200846fe8005075e060c0408daf01a60e4c019800a807f00e44618d95024e052a01cce0100721da46d78005002637e4202803f08960cec6fd403f883a37ea01cc0131bf2001477d8056802f005c01c8d271bf600ee0ff80048073004c6fc8357002637e40028dfb1b5e011c054806b0d3a00846fe83af0f8a0abc2948dc1007637d41fa85e704ad005e0548daf002637e402380211bfa005c6938dfb193a010200bc0211bfa004c6fc82f1000a36bc00b833706ce37ec4188e00802f00e46e080131bf2001425e80211b5e005c07b8dd90bc21efc6fd8ef5137e0cec02140178072370401d8df5048a37bc05880a9002637e40028183004237f46d78001007e37cc11b81ad1bee381400b876b092e0214041883d033d00fe01c8dc1007637d40098df9000a36bc6fd803f041e010e0938e00807f36bc0af8169043a365201dc001045e08cc6fb8df31c0a021c3b54039802637e46d780050f8200e469381431b2a230c6d780f5004237f41d78337009637ea01cce810d4602a40098fab1bf1004e0098eb70545004e0098005030636bc0b7803b107e3be460f40139b5e057c0b485df1b2900160108dfd000a0eb46fd4005800a37da008c15f11fd002e7e18fe6800b001409b8daf000a38040088df9080a380c0108dfd0002002c70280930efe36540428393052203dc6ec400b9b5e00446fc80471c060654000800b077622b46f980211bfa08dc0098781010a020c6ec81730f7636543e883930a85004e6fa8df3046e00846fe856b1bf2175c6fd833d0a561d12008c00b02de0014700835f01b236bc01d8e03032a000400583bb115a20fc34f8f77002236540b4808f00260832008c69f1dc21a7437d8daf0076065400083bb115a37cc0108dfd01063c242ef877f040a057c70288390022042a005c0051c0237fc0008e0300063654041877f1c0a0b8c6fd80211bfa0bcc2ea8c0b1ea61d6434540059c060014005803f000600e41f6403f9c0600140008f488073230c6ca400b9c0600140008f491b5e380c01f8d27007603640358ed3007237ec0018d9500a6010c6e081810122002a021ce030072000c6ca80530106001402289bf1bf600846fe83ad05e636bc01f8d2700760364035869d1df60cbc3188ed300be11040408001191e)) (q (ReplayFast.packedGroup 6 0x3e138800700de01f403a823b0106003c2ce85ef0cf22822007c271000e01bc03e807501020b1c3208fa5014a141c50480330bae003c66a408384e2001c037807d010212f403a823b058e19042d48cd5010602167d280a50a0e2824007c64110c63e94220801b04e201bc0158ebd10fa072c00780b7030a01da041c5bf053e14fc5e8407584e20204163862905b6336c66c85a90e621eac72a8271010201bc320807501061674042829f10de2f42042c27107f9020e25e84410c823e9421d808280eb1a14163861d00ea275a041c9f917a602dc25f8ca11791020603788de80fb14a43208fa504e201f4003859d0a5209c40378641053e237c43785a9058e154400985290c52190466c823b1f4a01fe2ce838880fb01bc5044079858a04644dc40778bae176c2c04047995a0ff402340758b26048a038c14904a5011e004858a80430e3c44780790042168c02380751c3e3d9c03881ed1de60b44004801300ee0f5203ac07900423bcc168807517b20084568407b859a01d45684079804219cc2d185ef0e02011c004801d055a193c7158d38804319cc010816a80ef09a45054071848a0bd4293406d8b461484004824501920752006c00d1b9d01a600686d480cf20a412a40319a2e1eca00ecbe90061001600e800480c3152c500405b9bd625aa027c62f19cd00ee31087648007016c001400d995a1fac006807d00fe01a40308625057216a4027872f00ce3f4c11d85d710a6212c2ce8782801b01f403f806900c2189415c804f0e32019c2ae800d015e02b479f803b0d35013e3f58fcd009e01a2035c589084d01a63f7806104be201c034803300122012034c7ef00c201a40358cad0c8a15344068061000e02f408c88070366005c3fd84450fed01ae312806080d31fbc3d4806900da01ac12f806080d73f3442f806b195a213a036c7a9195a018408b8fcd0d4a01b44328009133101b603081fb038a01b4035882680db01f403d807f05820aec10b825d0b36210a034c7ef195a1ea403080bd1f9a01a4427885f00d701f403f890a80d3018408b87a90f16020403f8573102601f414a8061017a01ac41b8069105e020403e87a90ede120c4168bf1106501ae03080bd0f521a9403d807f0b2a2ecc0e28217100e0b243ea8211100901a6105883280cf001c030c8050312208a027c07d00fe2f9201dc7530a5a080200fc01f0a1e206200fc0610076013c05e801f15f90186003806100dd00ee05e803b1356013e037804f000e0186030803500dd018663b81a080bf393c35a8f3e809f00ec02781c913a2211c3d485d307b218744c882bf084e145467089ce809f154c2a4804f003f007c4f2404f93c2165c1ec80070c8218741848995057e10e42ff8683037e1fc47278711176d007e313801f088a2b0a01dc0071cba03f4014403588ce0b3a014c55300650096656806e801739f42d381cd044e00d2001c453009e10f402c8b791f1e3a7c5e283f1195a017c639804f00c2055c20887210016341c0128003087e04da012c0991a2e0304332812503c62a8c1de8275000e00ea005c05916f20fc46568bc5009e10442fa8067024a1c8468882cd0132078c01280ef03d600a4005406796f22f142fa805f009e0184001c05916f23e3c74f8bc502ae32b420c82d31bba389c7118db11b360ebc0014061823e10f2027cbc516f231cc02c8e85009e064c183404f80b231cc5e28e8507e210445bc81b70cca1c847c7805f1d3e32b40ab84d71e36345c02786d904ea001c04c8ec50cd200ea027cbc518e6135c6568d171e363a1474f805916f23e3c0ab8cf907e210440db865f0cca017c21980610642013c090809880c30bf43778275000e0184092821b16b901863dd895280bf3a7c2f58059195a114c17385df07b5016e08c805987e23d9405a8059061e0fc426c8665045622c202cc05900360c3c1f884d900b606e401a811d03b9016e74f845100b6047479384891985016e00d830f07e21364446405988a232b432f840f0ca2194c5e3806708120b4a02bc3790e6e0bda024c2bf0de101064b28243134d00de31981d0801f12d400784168067283c40e8033006e32b44db88e30092289430e806f142e07ec08b81c5039e075c4b9872713da01040fb89dc809301244d0405180a2028a02accad0185014e25c8fb0809b32b418c40498092281401b88e3028212941568c471c9627e2024c03711c632844f684a90c4200cc4db8cad058e0624512806f142e07ec0e98973008211cc7354037995a012423684b7006e2fe4512881d000e09bc13581750ec604c449e826304c20df46044049806e013402489f908b204da024c03717f22894009804913da32b44c485c50f52174c6df89dc809300dc02482dd009b230c3e3404984f600de6568989096e00cc1568175144a04e402482131d5e00dc38c87a9153e013412e89a0809b110425e85a90c5e3a4413c81db021e107c29689f90fca287201bc1750272262401b89b6809326dc4c487c9006f3f3455389a0806700cc2368118806718ec4718065055227b43f98621047627740198a25005607140fb8973022e097c50b4033823211b440e867d037a281403289ed11c63a6472b89f9131212fc0d389a0805b194432980371db1004e00981891385004e0198cad139a004c0e281fb0131004e4e68049139a26ec30e81170a02) (ReplayFast.packedGroup 6 0x158404a83a5001a01a424c8565053632b404c802f08323aac0a884c4801f003c021859b007d004e00285970085003e02185970b1a02bc002400b924a32ea001c45300b2007400580050086004c656802f0c5e012c1f18003007e01e430f8ea900e23f2c65487c90cde0f1c007805a80070074001800b804e006c173851b06260c6c05a865f0016016400e83f1002e027431c8038804f02d433284530a4207e42ad400b85ce114c18d85a30a0631cc02c8ae30cc6028c032851b00da002c31c8f29085a19ac053400b95c6198c02c8c730b46140c18d80a300ca146c036812f00b231cc2d1850306362b8c051801d00ca009c08e80b1081a02cc0058ad08167198c5d384810b9a0892058c0c5082501966d6850503f21b646838e7f023e029a02cc1d900b232b43eb80b080b300742288ea900b202cc032808e816702cc0e2801b0c9214e413640b388a23aa400e8005013a13e402c808307e202cc1808f648167020422a40b188a22b8c32f8b79062e32b41f881c318e902be5cf83e2815b12dc02d40ab82320a74236880305520b4c0c88130804b028c01240a9800e028c2084017802e00ca053c47509ad029623a8eb2802309cc00840a389620042050c4af0021024e1fc8010810b194c008404589460942011cc770045008601080448103024c0428ca10101004e1828012813f097431782bf084e108c7b98fb700921c647c484c30982037c13b81af1c9d00160028a1880f3001403c409d800a287a046c005011902660028220812700142564091800a10d2047c005044500f6002803c811700140bb4089800a0f7a043c0050fe90216002879a810700143a04081800a357a03fc0050fcd01f60028bbc80f700145924077800a2df203ac005160101c600288e480cf001454a405b800a284202bc0051049013e002881e809b00144894047800a268a021c00513bd010600289fa807f00144ba4037800a26e2017c005131500a600289ee803f00144a0400f897a13b2003c3f30021001600f861d007e32b400280070aba22ec01489b11412260c00784b70aea05d40198139005e008c4f389d71336129c15f804f0bae20ea017c01f136218744b78109054e279c01783fe805332b40028029007e00240198c4508da001c2cf81fb039e045c02089610a9a016c0f48037195601341b58301008d010601f80090066311423f859503f6071400385010b3e045c01f861d0602015c223827f084e1cbc020804311a6216416d40418c3a269c0208e6a805307ec6568005000e073c0eb8117003e157445d803f0c3a26bc4b68029054e019c0194005807e001403881fb039e142c457847e80e30aa4656803f003e18744048a09130619f40dd853708da237c5d989d7047607140de81f7002225bc126849d02a2266a02ec1391f9e0042014c49f00ba0f62012c2b10021007e0148025195a001c082801e80af0c442808e7d0b3e073c44e80a103fa015a033c07b17b1011e30e82a700b6106c02381171e76259a02dc11712e1011e30e82a7022e25a2017c3d9000e15742a68e37005e04e402d8eaf097a142430a855d008e16a403381ef06f219842a6805b1d5e12f41ec849f0fb2110427740678bae1a6a02dc6290f921f2c3e78fcd0d561a14089805e808f09742a686570c5219b474383b10f921ad4678402f8cae013c7d38fcd0e5e175c7e94019805e006201fccad000e00fc0098559008e00ca01fc0070c82012a01cc8b50c3500de2cf81e6802300dc08c8011007e00e42358bf5135900fe01c8b131bc6004201cc2d5006f32b400882cd055a00e401f89ff0042019c0e980371c3500fe01f80110066151c2aa8a0100b6004a01fc01117d20d3c00840178a9e004a008c017140e001c0088071040a00fc4ff407180ea004403889fe80eb00445038007002e00fc5304011802e281c65680070b3a19440088ad5003d005e5038075135a00cc03b861d022e25ac153801707fe278a03bc033140e154c4ff407580ea097c503407580ea27fc50380710a02167c23f81fb02320c44616805680eb001c5034071822e281a030c463059d00fe280807080570f2400940178ab2005c0094011807e00446f1803f0022016c01589ff0c3e01dc0308011007e01d44d682df140225ac03e85990ce630f47358a0313fa08ec1eb81f480ef00740084061805627fc03080770066151c500407d8c3e00cc0d88a0080ef004401f807d00ee0ab465f407d8556326203bc0110ce601dc03e81aa80ef004401f807700fb007425d40778b4a223c5ef817105b22f1c6814061802200fc02dcc2113f900460088a06807f004450382ad002600fc2aa80330506018201fc02b13fd00de02d8a04805708540088a07006e00ac6f18033135a016c01b846500ee01d403e8a510b2a00fa03ec05b006e01d42c9803f88ca00fc4f14077916e2db42558934806f00ac0088033006e281a037c2cd196500de08c805b005632b4009847313a625fc1e4862f07ca16a42d585ad140600dc500402b802200845034011834a01d4656806f002227fc46d803300ee01f2008c02b038a01fc30e8cad000e01bc2ce89ff11b625ac4e98501002101fe656811700de27fa03ec11712d607ec0e2861d03ee274a03ac8db0586265a007c07d04e2001c037864101020b1c03a823b001e30ac042808300fe040a041c3fd17a1))) (q (q (ReplayFast.packedGroup 4 0x26c09d818b091e04bc75b84f28033007c008c00d0006018463b84b902ea05ec02880bf0742025c76f80191b2e029439088bf0021007e01a800c803b0034001807d08ce39240544007801e024404580068037003c01b40178106003c0478007801a000c0208081000a187c0068d19000e3cb402d4011800e0092006c00d001f02ac02d400d801a00cc014801700e200dc16386210022157400b8081001e059421c87190f921a0c65682a7008e00bc315862f00bd00460218029008e0f8c00780170c420204048806b007608c43e486830b7200442d58beb0af2011433886010c5a0dc425e82b700ba26aa008c01701020f8c048806b0f9216ac5f58579008a19c4300862d06e212f42b481390022024c0204017995a011c01b802f002e010c2538028802f0b3400680ad001e005c007801b042a093a00dc2bf1b72316a00bc08704aa08d2006c047195a003410a801700360244127800f000a081400e806702a2007a00ec3eb005e020412e81510c5e013403f879d09f6027a00dc00d00b60b3417085750059005e006805b010a19e405088c0801b003c014803f00861884253800d015a011c00b8cad005d005e6dc8134801b00a4310800f006e00fc1628043094e109c3e4804f0b9e0234038804700923edc02d819b033208f400480050612) (ReplayFast.packedGroup 3 0x2e0058c0e800f004401e8301001e021c00380328023003c12a8087195a01ba003c005001e023c04080071cd601d2003c0050102003c047800d00060764015808d194d0016006800303b2003c02b84b90042099c0318015050e021c12a8055025614740ae813e8007000c00c80170007004c00d8011000a187c007800d0006007c0408091000e346403b80f10039007e00680230021006e008800d08ce02a2008c05b003619e400684b5001e32b4166802d1182004404080890106000c54e80050c3e118c088401b8036003400f80068037022c007801b000a187c0088089010e0204735401f8972014c2268463102a)) (q (ReplayFast.packedGroup 2 0x14d422f841f105500165fc8003801a000c0398003000a002402d4005807e010c002808d007a003c12a8087000a023c040800d00060764008802b000e002c735804c802300f40078255010e00140478081001a32b403d8e6b1966303c3d08050800f001c0078255010e0014006800303b200ac005811b03ed) (q (ReplayFast.packedGroup 1 0xc294800b00122fd414c80010b96345c1e182288003002c004800317ea14a40f68001000a38a40a38031000d002e00289f2801311c400140078002) (ReplayFast.packedGroup 0 0x3055a32b4002814d141600040ef852903da1f32000c00308b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30190 : (runProg 6 (evenMask 217) (s30190,get4 s30190 0) p30190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h74 h76 h80 h84 h87 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4161 u20 20) u48 48) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u93 93),(R (R Z5167 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2128 121),(R Z6032 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4507,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,Z5446,Z1375,Z1375⟩,⟨(R Z2318 u61 61),(R Z6368 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3317⟩,⟨⟨(R u65 Z427 65),(R (R Z4972 u48 48) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,(R Z5606 u102 102),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z6731 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3522⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u102 102),(R Z5726 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,(R Z6900 u74 74),Z2767,Z2767⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4182 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5187 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2198,(R Z6108 u74 74),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4582,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1424 90),Z5482,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),(R Z6456 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3353⟩,⟨⟨(R u76 Z529 76),Z4997,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1761 u102 102),Z5644,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6788 u80 80),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3591⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1950,Z5757,Z1950,Z1950⟩,⟨(R u126 Z2807 126),(R Z7006 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4244,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1196,(R Z5247 u102 102),Z1196,Z1196⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3071,(R (R Z7781 u31 31) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R Z4666 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1509 62),(R (R (R Z5535 u48 48) u93 93) u102 102),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2415 63),Z6532,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3413⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨Z1823,(R Z5673 u48 48),Z1823,Z1823⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6849 u31 31) u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3645⟩,⟨⟨(R u65 Z854 65),(R (R Z5130 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),(R Z5817 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,(R Z7217 u28 28),Z2854,Z2854⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5286,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2279,Z6292,Z2279,Z2279⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z4916 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1650,(R Z5574 u93 93),Z1650,Z1650⟩,⟨Z2485,(R Z6632 u99 99),Z2485,Z2485⟩,Z3469⟩,⟨⟨Z653,(R (R Z5060 u20 20) u84 84),Z653,Z653⟩,⟨Z1855,Z5696,Z1855,Z1855⟩,⟨Z2723,Z6875,Z2723,Z2723⟩,Z3708⟩,⟨⟨(R Z941 u20 20),(R (R Z5148 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2078 u102 102),(R Z5918 u31 31),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2908,(R (R Z7413 u28 28) u80 80),Z2908,Z2908⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4168 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1079,(R (R (R Z5172 u20 20) u48 48) u84 84),Z1079,Z1079⟩,⟨Z2159,Z6048,Z2159,Z2159⟩,⟨(R u121 Z2955 121),(R Z7601 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4524 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨Z2325,Z6400,Z2325,Z2325⟩,Z3322⟩,⟨⟨(R Z436 u74 74),Z4979,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1729,Z5611,Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z6743 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3531⟩,⟨⟨(R u7 Z723 7),(R (R Z5099 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,(R (R Z5735 u48 48) u102 102),Z1923,Z1923⟩,⟨(R u62 Z2774 62),(R Z6922 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4200 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),Z5209,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,(R Z6128 u74 74),Z2207,Z2207⟩,⟨(R u57 Z3022 57),(R (R Z7740 u28 28) u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4624 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5509 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2367 62),Z6472,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3372⟩,⟨⟨(R u76 Z582 76),(R Z5006 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1771,(R Z5654 u102 102),Z1771,Z1771⟩,⟨Z2613,Z6810,Z2613,Z2613⟩,Z3596⟩,⟨⟨Z811,(R (R Z5117 u20 20) u84 84),Z811,Z811⟩,⟨(R u7 Z1986 7),(R Z5771 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R (R Z7059 u31 31) u74 74),Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4340,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1207 u20 20),Z5254,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2256,(R Z6236 u80 80),Z2256,Z2256⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7798 u99 99),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4712,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1520 62),(R (R Z5544 u48 48) u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2431,(R Z6552 u28 28),Z2431,Z2431⟩,Z3424⟩,⟨⟨Z620,Z5031,Z620,Z620⟩,⟨Z1827,Z5677,Z1827,Z1827⟩,⟨(R u52 Z2668 52),(R Z6855 u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3663⟩,⟨⟨(R Z887 u20 20),(R (R Z5134 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2042,Z5825,Z2042,Z2042⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7260 u31 31),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4428 u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5299,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),(R Z6308 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u71 Z364 71),Z4924,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5587 u102 102),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2497,Z6656,Z2497,Z2497⟩,Z3475⟩,⟨⟨Z663,(R (R Z5064 u20 20) u84 84),Z663,Z663⟩,⟨(R (R Z1865 u99 99) u116 116),Z5703,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2732,(R Z6887 u74 74),Z2732,Z2732⟩,Z3725⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5152 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R Z5972 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2920,(R (R (R Z7446 u28 28) u80 80) u99 99),Z2920,Z2920⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4173 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R (R Z5176 u20 20) u48 48) u84 84),Z1088,Z1088⟩,⟨(R (R Z2185 u74 74) u122 122),Z6060,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2959 121),Z7637,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4532 u102 102),Z269,Z269⟩,⟨Z1388,(R Z5466 u48 48),Z1388,Z1388⟩,⟨Z2336,(R Z6412 u28 28),Z2336,Z2336⟩,Z3326⟩,⟨⟨Z509,Z4987,Z509,Z509⟩,⟨Z1741,Z5623,Z1741,Z1741⟩,⟨(R u52 Z2561 52),Z6756,(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3548⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,(R Z5741 u102 102),Z1928,Z1928⟩,⟨(R u62 Z2783 62),(R (R Z6937 u31 31) u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R (R Z5228 u48 48) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,Z6180,Z2222,Z2222⟩,⟨(R u57 Z3032 57),(R (R Z7750 u28 28) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4636,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1455,(R Z5519 u93 93),Z1455,Z1455⟩,⟨(R u126 Z2380 126),(R Z6496 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3380⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u80 80),(R Z5010 u102 102),(R (R u76 (R Z595 u74 74) 76) u80 80),(R (R u76 (R Z595 u74 74) 76) u80 80)⟩,⟨Z1789,(R Z5659 u102 102),Z1789,Z1789⟩,⟨Z2625,Z6823,Z2625,Z2625⟩,Z3616⟩,⟨⟨(R u1 Z825 1),(R (R Z5121 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),(R Z5789 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,(R (R (R Z7128 u28 28) u31 31) u74 74),Z2832,Z2832⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4348,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1228,(R Z5260 u102 102),Z1228,Z1228⟩,⟨Z2270,Z6252,Z2270,Z2270⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5557 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2448 u127 127),(R (R Z6576 u31 31) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3430⟩,⟨⟨Z632,(R Z5039 u48 48),Z632,Z632⟩,⟨Z1831,Z5683,Z1831,Z1831⟩,⟨(R u52 Z2674 52),Z6859,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3675⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5139 u20 20) u84 84) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2061,(R Z5838 u48 48),Z2061,Z2061⟩,⟨(R u52 Z2879 52),(R Z7275 u99 99),(R u52 Z2879 52),(R u52 Z2879 52)⟩,Z3898⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4444 u48 48),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1341,(R Z5418 u93 93),Z1341,Z1341⟩,⟨(R u76 Z2288 76),(R Z6328 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z386 u80 80),Z4929,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5591 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u80 80),Z6680,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3500⟩,⟨⟨Z677,(R (R Z5068 u20 20) u84 84),Z677,Z677⟩,⟨Z1871,(R Z5711 u102 102),Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R (R Z6891 u28 28) u74 74),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3739⟩,⟨⟨Z1025,(R (R Z5157 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u121 Z2112 121),(R Z5992 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2927 u116 116),(R Z7502 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4178 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z5181 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u121 Z2963 121),(R Z7659 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4558,Z287,Z287⟩,⟨Z1392,Z5475,Z1392,Z1392⟩,⟨Z2345,Z6432,Z2345,Z2345⟩,Z3339⟩,⟨⟨Z519,Z4993,Z519,Z519⟩,⟨Z1754,(R Z5632 u48 48),Z1754,Z1754⟩,⟨Z2585,Z6774,Z2585,Z2585⟩,Z3574⟩,⟨⟨Z761,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),Z761,Z761⟩,⟨Z1937,(R Z5750 u102 102),Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z6976,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4232,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z5240 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,(R Z6196 u28 28),Z2238,Z2238⟩,⟨(R u121 Z3058 121),(R Z7765 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4656 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5526 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2393 126),Z6512,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3386⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨Z1819,(R Z5665 u48 48),Z1819,Z1819⟩,⟨Z2657,Z6834,Z2657,Z2657⟩,Z3635⟩,⟨⟨(R u65 Z847 65),(R (R Z5125 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),(R Z5798 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2839 63),(R (R Z7154 u74 74) u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1232 u87 87),(R Z5265 u102 102),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2275 76),(R Z6268 u99 99),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4911 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5564 u93 93),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R Z2452 u127 127),(R Z6592 u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3446⟩,⟨⟨(R Z649 u93 93),Z5051,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u52 Z1835 52),(R Z5689 u48 48),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2683 52),(R Z6865 u99 99),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3691⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2074,Z5857,Z2074,Z2074⟩,⟨Z2888,(R Z7322 u28 28),Z2888,Z2888⟩,Z4056⟩⟩,⟨⟨⟨Z194,(R Z4470 u102 102),Z194,Z194⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5436 u48 48),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2308,Z6352,Z2308,Z2308⟩,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z395 1),Z4954,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1692 65),Z5596,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z5091 u20 20) u84 84) u102 102),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1895,(R Z5717 u102 102),Z1895,Z1895⟩,⟨Z2758,(R Z6895 u74 74),Z2758,Z2758⟩,Z3753⟩,⟨⟨Z1047,(R (R Z5162 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z6008,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2933 57),(R Z7589 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4162 u20 20) u48 48) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R Z5168 u20 20) u84 84),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4514 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1376,(R Z5447 u48 48),Z1376,Z1376⟩,⟨(R Z2320 u61 61),(R Z6376 u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3318⟩,⟨⟨(R u65 Z428 65),(R Z4973 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6735 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R (R Z5096 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u102 102),(R Z5730 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2769,(R Z6908 u31 31),Z2769,Z2769⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4183 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R (R Z5188 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2200,(R (R Z6112 u74 74) u80 80),Z2200,Z2200⟩,⟨Z3018,(R (R Z7735 u28 28) u31 31),Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),Z4590,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u76 Z1426 76),(R Z5492 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2356 62),(R Z6460 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3355⟩,⟨⟨Z545,Z5000,Z545,Z545⟩,⟨(R Z1763 u102 102),Z5647,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6790 u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3593⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨(R u126 Z2809 126),(R Z7009 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4327 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z5249,Z1197,Z1197⟩,⟨Z2244,Z6216,Z2244,Z2244⟩,⟨(R u52 Z3079 52),(R Z7783 u31 31),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4679,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1510 62),(R (R Z5537 u93 93) u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2417 63),(R (R Z6536 u28 28) u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3415⟩,⟨⟨Z612,(R Z5022 u48 48),Z612,Z612⟩,⟨(R u52 Z1824 52),Z5674,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6851 u31 31),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3647⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),(R Z5819 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,(R Z7239 u31 31),Z2857,Z2857⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5288,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2281 76),(R Z6296 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z4918 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5577 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2486,(R Z6636 u99 99),Z2486,Z2486⟩,Z3470⟩,⟨⟨Z654,(R (R Z5061 u20 20) u84 84),Z654,Z654⟩,⟨Z1857,Z5698,Z1857,Z1857⟩,⟨Z2726,(R Z6884 u74 74),Z2726,Z2726⟩,Z3710⟩,⟨⟨(R Z942 u20 20),(R (R Z5149 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2079 u102 102),Z5956,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2912,(R (R Z7416 u80 80) u99 99),Z2912,Z2912⟩,(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4170 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1080,(R (R (R Z5173 u20 20) u48 48) u84 84),Z1080,Z1080⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R u121 Z2956 121),(R Z7602 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R (R Z4526 u48 48) u102 102),Z247,Z247⟩,⟨Z1384,Z5451,Z1384,Z1384⟩,⟨Z2326,Z6404,Z2326,Z2326⟩,Z3323⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4983,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1732,Z5613,Z1732,Z1732⟩,⟨(R u121 Z2548 121),(R Z6744 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩,⟨⟨(R u71 Z742 71),(R (R Z5100 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R (R Z5736 u48 48) u102 102),Z1925,Z1925⟩,⟨(R u62 Z2777 62),(R Z6923 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4212 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z5210,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2208,(R (R Z6136 u31 31) u74 74),Z2208,Z2208⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7741 u28 28) u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4630,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1433 90),(R (R Z5514 u48 48) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2368 62),Z6476,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3373⟩,⟨⟨(R u76 Z592 76),(R Z5007 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1773,(R Z5655 u102 102),Z1773,Z1773⟩,⟨(R u52 Z2619 52),Z6812,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5118 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z5772 u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2827 63),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4343 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1208 u20 20),Z5255,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6240,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R Z3120 u122 122),(R Z7799 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4716,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5551 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2432,(R Z6560 u28 28),Z2432,Z2432⟩,Z3425⟩,⟨⟨Z621,Z5032,Z621,Z621⟩,⟨(R u52 Z1828 52),Z5678,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2669 52),(R Z6856 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3665⟩,⟨⟨(R u90 Z895 90),(R (R Z5135 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2052 u48 48),Z5828,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7261 u31 31),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4432,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5301,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2285,(R (R Z6312 u28 28) u80 80),Z2285,Z2285⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4925,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5588,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2501,Z6660,Z2501,Z2501⟩,Z3488⟩,⟨⟨Z664,(R (R Z5065 u20 20) u84 84),Z664,Z664⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5708 u102 102),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2735,(R Z6888 u74 74),Z2735,Z2735⟩,Z3732⟩,⟨⟨(R Z967 u84 84),(R (R Z5153 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2924,(R (R Z7469 u80 80) u99 99),Z2924,Z2924⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4175 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,(R (R Z5178 u20 20) u84 84),Z1098,Z1098⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6064 u28 28),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2960 121),(R Z7654 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R Z4540 u102 102),Z270,Z270⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨Z2339,(R Z6416 u31 31),Z2339,Z2339⟩,Z3328⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨Z1746,(R Z5625 u48 48),Z1746,Z1746⟩,⟨(R u52 Z2563 52),(R Z6757 u99 99),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3550⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z5743 u102 102),Z1931,Z1931⟩,⟨(R u62 Z2786 62),(R (R Z6939 u80 80) u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4227 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5232 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,Z6184,Z2234,Z2234⟩,⟨(R u121 Z3046 121),(R (R Z7751 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4650 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1464,(R (R Z5521 u93 93) u102 102),Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z6497 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z5012,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1790,(R Z5661 u102 102),Z1790,Z1790⟩,⟨Z2630,(R Z6830 u31 31),Z2630,Z2630⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R (R Z5122 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),Z5792,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2834 63),(R (R Z7133 u28 28) u74 74),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5261 u48 48) u102 102),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2272 76),(R Z6256 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4908 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5559 u48 48) u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2449,(R Z6580 u31 31),Z2449,Z2449⟩,Z3441⟩,⟨⟨Z638,(R Z5040 u48 48),Z638,Z638⟩,⟨(R u52 Z1832 52),Z5685,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2677 52),Z6860,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3677⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2062,(R Z5840 u48 48),Z2062,Z2062⟩,⟨Z2882,(R (R Z7297 u28 28) u80 80),Z2882,Z2882⟩,Z3939⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4448,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1355,(R Z5419 u93 93),Z1355,Z1355⟩,⟨Z2289,(R Z6332 u80 80),Z2289,Z2289⟩,(R u126 Z3301 126)⟩,⟨⟨Z387,Z4931,Z387,Z387⟩,⟨(R u1 Z1672 1),Z5592,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u80 80),Z6708,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3501⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z5070 u20 20) u84 84),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1876,(R Z5712 u102 102),Z1876,Z1876⟩,⟨(R Z2743 u61 61),(R (R Z6892 u31 31) u74 74),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3741⟩,⟨⟨Z1032,(R (R (R Z5158 u20 20) u48 48) u84 84),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z5996 u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2928,(R Z7568 u28 28),Z2928,Z2928⟩,(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4179 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R (R Z5183 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2193,Z6084,Z2193,Z2193⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7688 u28 28) u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z290,Z4566,Z290,Z290⟩,⟨Z1393,Z5478,Z1393,Z1393⟩,⟨Z2346,Z6436,Z2346,Z2346⟩,Z3341⟩,⟨⟨(R u76 Z520 76),Z4994,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1758,(R Z5634 u48 48),Z1758,Z1758⟩,⟨Z2596,(R Z6785 u80 80),Z2596,Z2596⟩,Z3575⟩,⟨⟨Z772,(R (R (R Z5109 u20 20) u84 84) u93 93),Z772,Z772⟩,⟨Z1939,(R Z5754 u48 48),Z1939,Z1939⟩,⟨(R u62 Z2792 62),(R (R Z6992 u28 28) u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4236,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5243,Z1182,Z1182⟩,⟨(R Z2239 u99 99),(R Z6200 u31 31),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z3059 121),(R Z7767 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4660 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u61 61),(R Z5528 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2396 u102 102),Z6513,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3388⟩,⟨⟨Z603,Z5016,Z603,Z603⟩,⟨Z1820,Z5666,Z1820,Z1820⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6840 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z5799 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2840 63),(R (R Z7155 u74 74) u99 99),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5266 u102 102),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2276,Z6272,Z2276,Z2276⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4913 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5566 u48 48) u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2453 u127 127),(R Z6600 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3447⟩,⟨⟨(R Z650 u93 93),Z5052,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1836,(R Z5690 u48 48),Z1836,Z1836⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6866 u99 99),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3692⟩,⟨⟨Z917,(R (R (R Z5144 u20 20) u84 84) u102 102),Z917,Z917⟩,⟨Z2075,Z5860,Z2075,Z2075⟩,⟨(R u52 Z2891 52),(R Z7334 u31 31),(R u52 Z2891 52),(R u52 Z2891 52)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4471 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5443 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6356,Z2310,Z2310⟩,(R u126 Z3305 126)⟩,⟨⟨(R u1 Z396 1),(R Z4966 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1694 65),(R Z5598 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z6724 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z5092 u20 20) u84 84),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1897,(R (R Z5718 u48 48) u102 102),Z1897,Z1897⟩,⟨Z2761,(R Z6896 u74 74),Z2761,Z2761⟩,Z3754⟩,⟨⟨Z1056,(R (R Z5163 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u121 Z2123 121),Z6012,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2935 57),(R (R Z7590 u28 28) u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4155 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4163 u20 20) u48 48) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5169 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7596 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4516 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨(R Z2321 u61 61),Z6380,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R Z4975 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,Z5609,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z6740 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3525⟩,⟨⟨(R u7 Z716 7),(R (R Z5097 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u102 102),(R (R Z5732 u48 48) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2770,Z6919,Z2770,Z2770⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4184 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R (R Z5190 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2202,(R Z6120 u74 74),Z2202,Z2202⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7737 u28 28) u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4594 u48 48),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1427,Z5496,Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z6464,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3357⟩,⟨⟨(R u76 Z580 76),(R Z5004 u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1764 u102 102),Z5650,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2611 u122 122),Z6800,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3594⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5115 u20 20) u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u7 Z1981 7),(R Z5768 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),(R (R Z7044 u31 31) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4328 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1203 u20 20),(R Z5251 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7787 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4680,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1515 62),(R (R Z5538 u93 93) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2423 u48 48),(R (R Z6544 u28 28) u99 99),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3420⟩,⟨⟨Z615,(R Z5029 u48 48),Z615,Z615⟩,⟨Z1825,Z5675,Z1825,Z1825⟩,⟨(R Z2665 u99 99),(R Z6852 u31 31),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3649⟩,⟨⟨Z864,(R (R Z5132 u20 20) u84 84),Z864,Z864⟩,⟨(R Z2024 u99 99),(R Z5820 u48 48),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2872 u127 127),(R (R Z7250 u28 28) u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5294 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,(R Z6300 u80 80),Z2282,Z2282⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4919 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1654 u94 94),(R Z5578 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2488,(R Z6644 u99 99),Z2488,Z2488⟩,Z3471⟩,⟨⟨Z656,(R (R (R Z5062 u20 20) u84 84) u102 102),Z656,Z656⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨Z2729,(R Z6885 u74 74),Z2729,Z2729⟩,Z3713⟩,⟨⟨Z943,(R (R (R Z5150 u20 20) u48 48) u84 84),Z943,Z943⟩,⟨(R Z2082 u102 102),Z5964,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2913,(R Z7418 u80 80),Z2913,Z2913⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4171 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R (R (R Z5174 u20 20) u48 48) u84 84),Z1082,Z1082⟩,⟨Z2173,Z6056,Z2173,Z2173⟩,⟨(R u121 Z2957 121),(R Z7633 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R (R Z4528 u48 48) u102 102),Z267,Z267⟩,⟨Z1385,Z5452,Z1385,Z1385⟩,⟨Z2330,Z6408,Z2330,Z2330⟩,Z3324⟩,⟨⟨(R Z462 u12 12),(R Z4984 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1734,(R Z5618 u48 48),Z1734,Z1734⟩,⟨(R u121 Z2550 121),(R Z6745 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1926,(R Z5739 u102 102),Z1926,Z1926⟩,⟨(R u62 Z2780 62),(R Z6925 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z5222 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7743 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4632,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5515 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2370 u48 48),Z6484,(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3375⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u80 80),(R Z5008 u102 102),(R (R u76 (R Z593 u74 74) 76) u80 80),(R (R u76 (R Z593 u74 74) 76) u80 80)⟩,⟨Z1787,(R (R Z5656 u48 48) u102 102),Z1787,Z1787⟩,⟨(R u52 Z2620 52),Z6813,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3614⟩,⟨⟨(R u1 Z817 1),(R (R Z5119 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z5776,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2830 63),(R (R (R Z7073 u31 31) u74 74) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4344 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1223,Z5256,Z1223,Z1223⟩,⟨(R (R Z2267 u12 12) u48 48),Z6244,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7823 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4904 u20 20) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5552 u48 48) u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2434,(R Z6568 u28 28),Z2434,Z2434⟩,Z3427⟩,⟨⟨Z626,Z5034,Z626,Z626⟩,⟨Z1829,(R Z5680 u48 48),Z1829,Z1829⟩,⟨(R u52 Z2671 52),Z6857,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3666⟩,⟨⟨Z897,(R (R Z5136 u20 20) u84 84),Z897,Z897⟩,⟨Z2053,Z5829,Z2053,Z2053⟩,⟨(R (R Z2877 u87 87) u127 127),Z7267,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4436,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5307,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u76 Z2286 76),(R (R Z6316 u31 31) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4926 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1659,Z5589,Z1659,Z1659⟩,⟨(R Z2502 u80 80),Z6664,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3489⟩,⟨⟨Z666,(R (R (R Z5066 u20 20) u48 48) u84 84),Z666,Z666⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5709 u102 102),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2738,(R Z6889 u74 74),Z2738,Z2738⟩,Z3733⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5154 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2925 u116 116),(R (R Z7470 u80 80) u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4176 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1100,(R (R Z5179 u20 20) u84 84),Z1100,Z1100⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6068 u31 31),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),(R Z7656 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R Z4544 u102 102),Z271,Z271⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2342,(R Z6424 u99 99),Z2342,Z2342⟩,Z3333⟩,⟨⟨(R Z514 u12 12),(R Z4991 u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1752,Z5628,Z1752,Z1752⟩,⟨(R u52 Z2572 52),Z6759,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3551⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1933,(R Z5744 u102 102),Z1933,Z1933⟩,⟨(R u62 Z2787 62),(R Z6961 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4228 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z5233 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2236 u99 99),Z6188,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3047 121),(R (R Z7753 u28 28) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4652 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5522 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6500 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5013,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1791,Z5663,Z1791,Z1791⟩,⟨Z2632,Z6831,Z2632,Z2632⟩,Z3620⟩,⟨⟨(R u65 Z843 65),(R (R Z5123 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),(R Z5796 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2836 63),(R (R Z7145 u74 74) u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4360,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5262 u102 102),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2273,(R Z6260 u31 31),Z2273,Z2273⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z337 7),(R (R Z4909 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1606,(R Z5561 u93 93),Z1606,Z1606⟩,⟨(R Z2450 u127 127),(R Z6584 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3443⟩,⟨⟨(R Z646 u93 93),Z5043,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1833,(R Z5687 u48 48),Z1833,Z1833⟩,⟨(R u52 Z2678 52),(R Z6863 u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3689⟩,⟨⟨Z909,(R (R (R (R Z5141 u20 20) u48 48) u84 84) u102 102),Z909,Z909⟩,⟨Z2064,(R Z5850 u48 48),Z2064,Z2064⟩,⟨(R u52 Z2884 52),(R (R Z7298 u31 31) u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4460,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1361,(R Z5425 u93 93),Z1361,Z1361⟩,⟨Z2295,(R Z6340 u80 80),Z2295,Z2295⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z389 1),Z4933,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1677 1),Z5593,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2506 u80 80),(R Z6713 u74 74),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3503⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z5071 u20 20) u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1879,(R Z5714 u102 102),Z1879,Z1879⟩,⟨(R Z2744 u61 61),(R Z6893 u74 74),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3742⟩,⟨⟨Z1038,(R (R Z5159 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z6000,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2929 u116 116),(R Z7578 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R (R Z4148 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4180 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5184 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2194,Z6092,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7701 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,Z4568,Z294,Z294⟩,⟨(R u90 Z1421 90),Z5479,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2347,Z6440,Z2347,Z2347⟩,Z3351⟩,⟨⟨(R u76 Z523 76),(R Z4995 u48 48),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1759 u102 102),(R Z5636 u48 48),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2605,(R (R Z6786 u80 80) u99 99),Z2605,Z2605⟩,Z3579⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1940,Z5755,Z1940,Z1940⟩,⟨(R u126 Z2800 126),(R Z6993 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4239,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1184,Z5244,Z1184,Z1184⟩,⟨(R Z2240 u99 99),Z6204,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z3060 121),(R (R Z7777 u31 31) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4662 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5529 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,Z3390⟩,⟨⟨Z605,Z5017,Z605,Z605⟩,⟨(R u52 Z1821 52),Z5668,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2661 u116 116),(R (R Z6841 u28 28) u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R (R Z5128 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R Z5800 u48 48),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,(R Z7163 u74 74),Z2848,Z2848⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4396 u48 48) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),Z5268,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2277 76),Z6276,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4914 u20 20) u48 48) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5569 u48 48) u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2481,Z6612,Z2481,Z2481⟩,Z3449⟩,⟨⟨(R Z651 u93 93),(R (R Z5058 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u52 Z1837 52),(R Z5691 u48 48),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2719,Z6869,Z2719,Z2719⟩,Z3694⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5145 u20 20) u84 84) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2076,Z5863,Z2076,Z2076⟩,⟨(R u52 Z2897 52),(R (R Z7353 u28 28) u31 31),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4490,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,Z5444,Z1372,Z1372⟩,⟨Z2313,Z6360,Z2313,Z2313⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z398 1),(R Z4967 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),(R (R Z5601 u48 48) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z6725,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3519⟩,⟨⟨Z705,(R (R Z5093 u20 20) u84 84),Z705,Z705⟩,⟨Z1914,(R Z5723 u102 102),Z1914,Z1914⟩,⟨Z2764,(R Z6897 u74 74),Z2764,Z2764⟩,Z3756⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z5165 u20 20) u48 48) u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2125 121),Z6020,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4156 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4167 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5170 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2157,(R Z6044 u80 80),Z2157,Z2157⟩,⟨(R u121 Z2954 121),(R (R Z7598 u31 31) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4518 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨Z2323,Z6392,Z2323,Z2323⟩,Z3320⟩,⟨⟨(R u65 Z431 65),(R Z4977 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1726,(R Z5610 u48 48),Z1726,Z1726⟩,⟨(R u121 Z2544 121),(R (R Z6741 u74 74) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3528⟩,⟨⟨(R u7 Z720 7),(R (R Z5098 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1922 u102 102),(R (R Z5734 u48 48) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2772,Z6920,Z2772,Z2772⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4195,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),(R Z5208 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2206,(R Z6124 u74 74),Z2206,Z2206⟩,⟨(R u57 Z3021 57),(R (R Z7738 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4614,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1430 76),Z5504,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2365 62),(R Z6468 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3359⟩,⟨⟨(R u76 Z581 76),(R (R Z5005 u48 48) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1770,(R Z5653 u102 102),Z1770,Z1770⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6808 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3595⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R (R Z5116 u20 20) u84 84) u102 102),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u7 Z1984 7),(R Z5770 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),(R (R Z7058 u28 28) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1205 u20 20),Z5252,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z6232,Z2250,Z2250⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7791 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z4684,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1516 62),(R (R Z5539 u93 93) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2428,(R Z6548 u28 28),Z2428,Z2428⟩,Z3422⟩,⟨⟨Z618,Z5030,Z618,Z618⟩,⟨(R u52 Z1826 52),Z5676,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2667 52),(R Z6853 u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3651⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5133 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2030,(R Z5821 u48 48),Z2030,Z2030⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7254 u28 28),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4412 u93 93),Z141,Z141⟩,⟨(R u90 Z1316 90),(R Z5296 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u76 Z2283 76),(R Z6304 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u71 Z363 71),(R Z4923 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5581 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2491,(R Z6652 u99 99),Z2491,Z2491⟩,Z3472⟩,⟨⟨Z657,(R (R Z5063 u20 20) u84 84),Z657,Z657⟩,⟨Z1862,Z5702,Z1862,Z1862⟩,⟨Z2731,(R (R Z6886 u74 74) u80 80),Z2731,Z2731⟩,Z3722⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5151 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z2914,(R (R Z7437 u80 80) u99 99),Z2914,Z2914⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4172 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1084,(R (R (R Z5175 u20 20) u48 48) u84 84),Z1084,Z1084⟩,⟨(R Z2183 u122 122),Z6057,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2958 121),(R Z7634 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4530 u102 102),Z268,Z268⟩,⟨Z1386,(R Z5461 u102 102),Z1386,Z1386⟩,⟨Z2334,(R Z6409 u28 28),Z2334,Z2334⟩,Z3325⟩,⟨⟨Z493,Z4985,Z493,Z493⟩,⟨Z1740,Z5619,Z1740,Z1740⟩,⟨Z2560,(R Z6755 u31 31),Z2560,Z2560⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1927,(R Z5740 u102 102),Z1927,Z1927⟩,⟨(R u62 Z2781 62),(R (R Z6936 u28 28) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4223,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z5223 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2221,(R Z6176 u80 80),Z2221,Z2221⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7749 u28 28) u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4633,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u76 Z1439 76),(R Z5518 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),Z6492,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3376⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u80 80),(R Z5009 u102 102),(R (R u76 (R Z594 u74 74) 76) u80 80),(R (R u76 (R Z594 u74 74) 76) u80 80)⟩,⟨Z1788,(R Z5657 u102 102),Z1788,Z1788⟩,⟨(R u52 Z2623 52),(R Z6820 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2831,(R (R Z7097 u28 28) u74 74),Z2831,Z2831⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4347,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1224,(R Z5258 u102 102),Z1224,Z1224⟩,⟨Z2269,Z6248,Z2269,Z2269⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z334,(R (R Z4906 u20 20) u84 84),Z334,Z334⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5555 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2440,(R Z6572 u31 31),Z2440,Z2440⟩,Z3428⟩,⟨⟨Z629,(R Z5036 u48 48),Z629,Z629⟩,⟨(R u52 Z1830 52),Z5681,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2672 52),Z6858,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3668⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2055 u48 48),Z5832,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2878,(R Z7273 u99 99),Z2878,Z2878⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4440,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5310,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u76 Z2287 76),(R (R Z6324 u80 80) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4927,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),Z5590,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u80 80),Z6672,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3498⟩,⟨⟨Z667,(R (R Z5067 u20 20) u84 84),Z667,Z667⟩,⟨(R Z1870 u116 116),(R (R Z5710 u48 48) u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2740 u61 61),(R Z6890 u74 74),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3735⟩,⟨⟨Z1023,(R (R Z5155 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u57 Z2099 57),Z5988,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2926 u116 116),(R Z7491 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4177 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z5180 u20 20) u84 84),Z1101,Z1101⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6076 u99 99),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2962 121),(R Z7657 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,Z4554,Z284,Z284⟩,⟨Z1391,(R Z5474 u48 48),Z1391,Z1391⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,Z3337⟩,⟨⟨(R Z515 u12 12),Z4992,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1753,Z5630,Z1753,Z1753⟩,⟨(R u52 Z2576 52),(R Z6772 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3572⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1934,(R Z5747 u102 102),Z1934,Z1934⟩,⟨(R u62 Z2789 62),(R Z6972 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3825⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2237 u99 99),Z6192,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z3048 121),(R Z7763 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4654 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5525 u48 48) u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 Z2390 126),(R Z6508 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u80 80),(R Z5014 u48 48),(R (R u76 (R Z598 u74 74) 76) u80 80),(R (R u76 (R Z598 u74 74) 76) u80 80)⟩,⟨Z1818,Z5664,Z1818,Z1818⟩,⟨Z2652,Z6833,Z2652,Z2652⟩,Z3633⟩,⟨⟨(R u65 Z845 65),(R (R Z5124 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),(R Z5797 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2837,(R (R Z7153 u74 74) u99 99),Z2837,Z2837⟩,Z3873⟩⟩,⟨⟨⟨Z88,(R Z4372 u93 93),Z88,Z88⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5264 u102 102),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2274,Z6264,Z2274,Z2274⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1620,(R Z5562 u93 93),Z1620,Z1620⟩,⟨(R Z2451 u127 127),(R Z6588 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3445⟩,⟨⟨Z647,Z5047,Z647,Z647⟩,⟨(R u52 Z1834 52),(R Z5688 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2680 52),(R Z6864 u99 99),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3690⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2073,Z5853,Z2073,Z2073⟩,⟨(R u52 Z2885 52),(R (R Z7300 u80 80) u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4469 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5431,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2304,(R Z6348 u80 80),Z2304,Z2304⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1678 1),Z5594,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,(R Z6722 u31 31),Z2507,Z2507⟩,Z3505⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5090 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1893,(R Z5715 u102 102),Z1893,Z1893⟩,⟨Z2757,(R (R Z6894 u74 74) u99 99),Z2757,Z2757⟩,Z3752⟩,⟨⟨Z1046,(R (R Z5160 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z6004 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2930 u116 116),(R (R Z7588 u28 28) u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4181 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R (R Z5185 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2196,Z6100,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7702 u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4580,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5481 u48 48),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2348,Z6452,Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u76 Z526 76),Z4996,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1760 u102 102),Z5640,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6787 u80 80),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3589⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z5111 u20 20) u84 84) u93 93),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1949,Z5756,Z1949,Z1949⟩,⟨(R u126 Z2803 126),(R Z7005 u31 31),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4240,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,Z5245,Z1191,Z1191⟩,⟨(R Z2241 u99 99),(R Z6208 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3069 u127 127),(R (R Z7778 u31 31) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4664 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1504 62),(R Z5530 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2413 63),Z6524,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3412⟩,⟨⟨Z606,Z5018,Z606,Z606⟩,⟨Z1822,Z5670,Z1822,Z1822⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6843 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3644⟩,⟨⟨(R u65 Z853 65),(R (R Z5129 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z5804,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R (R Z7195 u80 80) u99 99),Z2852,Z2852⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5285 u48 48),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2278 76),Z6284,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4915 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1637,(R (R Z5570 u48 48) u93 93),Z1637,Z1637⟩,⟨Z2482,Z6620,Z2482,Z2482⟩,Z3456⟩,⟨⟨Z652,(R (R (R Z5059 u20 20) u84 84) u93 93),Z652,Z652⟩,⟨(R u52 Z1838 52),Z5693,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2722,Z6874,Z2722,Z2722⟩,Z3696⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2077 u102 102),Z5886,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2902 u64 64),(R Z7378 u99 99),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4505,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,Z5445,Z1373,Z1373⟩,⟨(R Z2316 u61 61),(R Z6364 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z4971 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R Z5605 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3521⟩,⟨⟨(R u7 Z707 7),(R (R Z5094 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1918 u102 102),(R (R Z5725 u48 48) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2766,(R Z6898 u74 74),Z2766,Z2766⟩,Z3757⟩,⟨⟨(R (R Z1073 u87 87) u93 93),(R (R Z5166 u20 20) u84 84),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30190 ok30190)
