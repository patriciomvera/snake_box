import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486322028001467220020) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 1103475377126588436) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 122058139484240) (lf 121509793849541) (lf 121509793849541)) (lf 1728691)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 828747003226963980) (lf 12148170915) (lf 12148170915)) (lf 9002984002601856041108) (lf 3162391)) (node (node (lf 18143888236565) (lf 1035940071326974024) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 891813891356016662) (lf 855787295844155546) (lf 855787295844155546)) (lf 123160269373598) (lf 3187075)) (node (node (lf 3422871587) (lf 9150566961834990714964) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 999900283352629284) (lf 55531042086981) (lf 55531042086981)) (lf 1108012517094375590) (lf 9150422815860589019164))) (node (node (node (lf 2483134469) (lf 8265096207105371308084) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1103490771363348516) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 891817186803892286) (lf 7449731147) (lf 7449731147)) (lf 66528373178456)) (node (node (lf 14295474325) (lf 1116994970222919738) (lf 14295474325) (lf 14295474325)) (node (lf 103915996881045) (lf 8781397853597086302220) (lf 103915996881045) (lf 103915996881045)) (lf 66526426882121) (lf 3227943)) (node (node (lf 6936696433977169445004) (lf 704584) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244511) (lf 828750302701420570) (lf 35738356244511) (lf 35738356244511)) (lf 123710025179297) (lf 864790088797028363)) (node (node (lf 15369281699) (lf 14630469718) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 7305766428382346068006) (lf 47834058006599) (lf 47834058006599)) (lf 16040681643) (lf 116558702215196))) (node (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 134703463465030) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 972886377069412422) (lf 62128917192777) (lf 62128917192777)) (lf 140753864720572)) (node (node (lf 14563942551) (lf 9150593969139103825978) (lf 14563942551) (lf 14563942551)) (node (lf 12416639157) (lf 882782499758440460) (lf 12416639157) (lf 12416639157)) (lf 50033282596890) (lf 3195205)) (node (node (lf 6375858207) (lf 1117024657037197384) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 7231979445490303877146) (lf 35738356162593) (lf 35738356162593)) (lf 15504007331) (lf 13690830859)) (node (node (lf 15503581351) (lf 125358956118106) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 909828291610361904) (lf 57729259987013) (lf 57729259987013)) (lf 16040911055) (lf 9150395803058917769260))) (node (node (node (lf 3288473613) (lf 8486421108292781178934) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 134706147213416) (lf 132503030849709) (lf 132503030849709)) (lf 14698569923) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 12885606464) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 828753600833699860) (lf 16711688377) (lf 16711688377)) (lf 15101305037) (lf 3260753)) (node (node (lf 10625756950164884652048) (lf 123158993305676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 999900283084193824) (lf 5033746499) (lf 5033746499)) (lf 57731273482311) (lf 15435874315)) (node (node (lf 10994466657705893576714) (lf 131956697071716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 104465953521726) (lf 120410282221763) (lf 120410282221763)) (lf 17181843632) (lf 9150539918246993887276)))) (node (node (node (node (lf 155659) (lf 98961818452020) (lf 155659) (lf 155659)) (node (lf 26391299260428) (lf 1103490770289606676) (lf 26391299260428) (lf 26391299260428)) (node (lf 120960038027460) (lf 118759604682840) (lf 120960038027460) (lf 120960038027460)) (lf 2007253)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 828750301761896460) (lf 12282388627) (lf 12282388627)) (lf 52232775720983) (lf 3326231)) (node (node (lf 17594132414484) (lf 116554004594760) (lf 17594132414484) (lf 17594132414484)) (node (lf 12685107373) (lf 101165136936982) (lf 12685107373) (lf 12685107373)) (lf 1843297) (lf 918820090991050763)) (node (node (lf 11476983971) (lf 9150593983432754987092) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 855774096133701668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500755045) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 1080962874132316212) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1103490771497566246) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 104460584615998) (lf 13893198023) (lf 13893198023)) (lf 141303956299993)) (node (node (lf 10256632915856606773254) (lf 8265060181606887161914) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 828759097855049740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 66526963769417) (lf 3162411)) (node (node (lf 8117414155484147122316) (lf 1026943867054456904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405487) (lf 828753601236353050) (lf 106115691405487) (lf 106115691405487)) (lf 9445746397716005191840) (lf 98961818288139)) (node (node (lf 15369412773) (lf 1117015860944044118) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8191246172719034187814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15973564586) (lf 119857237147676))) (node (node (node (lf 112161730035853) (lf 837769591081353270) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450033) (lf 16443179112) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 8781623065464292442182) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17248952545)) (node (node (lf 12416458901) (lf 126456320278586) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 7969903243938975268876) (lf 12953526455) (lf 12953526455)) (lf 122610245001371) (lf 3162439)) (node (node (lf 10671579287) (lf 8486457149184428113996) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 828753601639006240) (lf 106115691421873) (lf 106115691421873)) (lf 57731139264549) (lf 123151745466379)) (node (node (lf 11879637157) (lf 8486529217773582450784) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 1071957878195994672) (lf 48933703852101) (lf 48933703852101)) (lf 62129856913489) (lf 8264979109117012951084))) (node (node (node (lf 5436219409) (lf 8265096208204882935862) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 6124985642184786214924) (lf 16174686381) (lf 16174686381)) (lf 48933972369477) (lf 3162383)) (node (node (lf 120407060603027) (lf 9150593972437638709312) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820293674) (lf 7231979442191768993812) (lf 34088820293674) (lf 34088820293674)) (lf 14832738461) (lf 3211609)) (node (node (lf 106113677910173) (lf 8855473095452583051340) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 8191210140623480274976) (lf 15235326147) (lf 15235326147)) (lf 57731273252903) (lf 8855211860285916020764)) (node (node (lf 11745468587) (lf 136354877866086) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 972885284000301124) (lf 14698537163) (lf 14698537163)) (lf 811091) (lf 11543429164)))) (node (node (node (node (lf 548883) (lf 1116991671688036404) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 134700241584150) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960037978252) (lf 7305793463174249873470) (lf 120960037978252) (lf 120960037978252)) (lf 8121147447)) (node (node (lf 10182981046450943836164) (lf 9150449853951027707962) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 7969714092754625363980) (lf 1482805) (lf 1482805)) (lf 4353854988144777773126) (lf 3178785)) (node (node (lf 88521223397517) (lf 1080980466318344264) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559197) (lf 8191210135125922136086) (lf 12953559197) (lf 12953559197)) (lf 53332287299617) (lf 10469212171)) (node (node (lf 1351717) (lf 9150611997831264501844) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 882806693175001126) (lf 125908377247941) (lf 125908377247941)) (lf 66527500755017) (lf 1035913683047874588))) (node (node (node (lf 106507) (lf 8855446060660679245876) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1103489672254357546) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1071961172301643838) (lf 16040714439) (lf 16040714439)) (lf 1121531563521802424)) (node (node (lf 12282159251) (lf 8412670162993851039802) (lf 12282159251) (lf 12282159251)) (node (lf 531458844581576726) (lf 999900281742016524) (lf 531458844581576726) (lf 531458844581576726)) (lf 15101272277) (lf 3211569)) (node (node (lf 2214846487) (lf 15033172040) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 8191120065332397817882) (lf 105015911309471) (lf 105015911309471)) (lf 1859683) (lf 100061329932299)) (node (node (lf 30239724199971) (lf 15301640278) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486173379) (lf 8781650069469870669862) (lf 127007486173379) (lf 127007486173379)) (lf 62129856897071) (lf 8855464061865049227292))) (node (node (node (lf 647185) (lf 954863182198407222) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 134703328395332) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 999917870841004112) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 1515681) (lf 1116998268757803072) (lf 1515681) (lf 1515681)) (node (lf 16711622839) (lf 828747003763834900) (lf 16711622839) (lf 16711622839)) (lf 999920078253801626) (lf 3293511)) (node (node (lf 14966579351) (lf 1008918473160179788) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 792721500716531744) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 57181383442468) (lf 1008926169741606923)) (node (node (lf 1515687) (lf 126458870415456) (lf 1515687) (lf 1515687)) (node (lf 3837319128084159971396) (lf 8191327243009885143088) (lf 3837319128084159971396) (lf 3837319128084159971396)) (lf 62129789796432) (lf 9150449846254446313516))) (node (node (node (lf 1812127763) (lf 1026920777310191670) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 7231790286609372577804) (lf 1466419) (lf 1466419)) (lf 48384216547396) (lf 3293455)) (node (node (lf 120409073901723) (lf 125357211287616) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559979) (lf 5903651740395191353366) (lf 105016045559979) (lf 105016045559979)) (lf 53332690001999) (lf 3318163)) (node (node (lf 15100813469) (lf 131955086458956) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 972865487422292000) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 9150395794262824747036)) (node (node (lf 11745452195) (lf 1103472078054785036) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 108863999836230) (lf 44535388921925) (lf 44535388921925)) (lf 2023669) (lf 8486529189186280128556)))) (node (node (node (node (lf 1597587) (lf 8855355988668131672116) (lf 1597587) (lf 1597587)) (node (lf 846773498580123788) (lf 134700912672800) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376005711) (lf 882809987549134910) (lf 6376005711) (lf 6376005711)) (lf 16712130743)) (node (node (lf 99516339626131) (lf 1008908577555415098) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 7010510422517748121612) (lf 29140413874196) (lf 29140413874196)) (lf 48934106603593) (lf 3326241)) (node (node (lf 121506572230797) (lf 125351037157448) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084401006900703232156) (lf 972859988790345750) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332220182560) (lf 1080958476085461003)) (node (node (lf 10773132750418740527108) (lf 9150666041026793046100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839618) (lf 972878685722574886) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66528037642313) (lf 8855355975473992138780))) (node (node (node (lf 1155085) (lf 9150611980239078457396) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1103500667773452336) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 972885277557784644) (lf 53331750395977) (lf 53331750395977)) (lf 2105533)) (node (node (lf 10805764245) (lf 1116994970223034426) (lf 10805764245) (lf 10805764245)) (node (lf 9076626847213796245654) (lf 7969849200743446724620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1794139) (lf 3162431)) (node (node (lf 4228112411) (lf 15301640264) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 909828290133966874) (lf 864796144299262110) (lf 864796144299262110)) (lf 15369789635) (lf 12482723851)) (node (node (lf 10847144912193109417990) (lf 16643981398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15436726471) (lf 999900283755282474) (lf 15436726471) (lf 15436726471)) (lf 16175194343) (lf 126454307012636))) (node (node (node (lf 1695903) (lf 12214403126) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 1103512763877933126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586579) (lf 999917871512141912) (lf 6107586579) (lf 6107586579)) (lf 3293443)) (node (node (lf 1269787) (lf 112163071557696) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 828750302298767380) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 3244363)) (node (node (lf 35736342732817) (lf 13690912844) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602263833815416992) (lf 891813892027105312) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 134155788370084) (lf 1080987063388209163)) (node (node (lf 1515697) (lf 8855473108646722584676) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 891817192172601406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17181843694) (lf 8265060173910305767468))) (node (node (node (lf 14161191059) (lf 8412724203990356328502) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 8191020978444014092300) (lf 3557187603) (lf 3557187603)) (lf 119311307530437) (lf 3227925)) (node (node (lf 981886983952629915) (lf 954875276826345544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911211163) (lf 7010483406417541988374) (lf 105015911211163) (lf 105015911211163)) (lf 123710025195727) (lf 3285391)) (node (node (lf 1335331) (lf 1080980466318360660) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 828755800930730020) (lf 55531042021443) (lf 55531042021443)) (lf 135805189808295) (lf 100066027552796)) (node (node (lf 1417261) (lf 134699570298892) (lf 1417261) (lf 1417261)) (node (lf 43985633099844) (lf 1071965575314260038) (lf 43985633099844) (lf 43985633099844)) (lf 2023635) (lf 9150666019036560490540))))) (node (node (node (node (node (lf 155653) (lf 8855256909476329340980) (lf 155653) (lf 155653)) (node (lf 26391299309604) (lf 1103478675661520916) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 12348883024) (lf 112713566560397) (lf 112713566560397)) (lf 1108019663920054450)) (node (node (lf 7748434236364146507923) (lf 8855464076158700388406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7010456379322219577356) (lf 12148170899) (lf 12148170899)) (lf 9003002017000365523092) (lf 3211543)) (node (node (lf 18143888236557) (lf 1080976068271767624) (lf 18143888236557) (lf 18143888236557)) (node (lf 846779546229620890) (lf 101165136740374) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008928926708908190) (lf 3219847)) (node (node (lf 11476967587) (lf 119860995244116) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 101166076461092) (lf 55531042021381) (lf 55531042021381)) (lf 1108016365720617126) (lf 102265050841116))) (node (node (node (lf 4630618117) (lf 8855392017465150701620) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1103500666968145956) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8781541996272953114686) (lf 6375989319) (lf 6375989319)) (lf 8121139304)) (node (node (lf 14295670933) (lf 12482838586) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 828755799320117260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332287332425) (lf 3260711)) (node (node (lf 8117288054694580748428) (lf 1008926169741606984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356211759) (lf 7010483408616565243930) (lf 35738356211759) (lf 35738356211759)) (lf 141302345490593) (lf 98960878764043)) (node (node (lf 125905692565667) (lf 1026943867054456918) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 855775195645329446) (lf 56630687899719) (lf 56630687899719)) (lf 15235375275) (lf 1008892084881113116))) (node (node (node (lf 11544002701) (lf 9150666023434607001652) (lf 11544002701) (lf 11544002701)) (node (lf 12819226791) (lf 16443179088) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 108858631127110) (lf 53331750363153) (lf 53331750363153)) (lf 17249018097)) (node (node (lf 1515671) (lf 123157785346106) (lf 1515671) (lf 1515671)) (node (lf 12416639157) (lf 7453376395475658784780) (lf 12416639157) (lf 12416639157)) (lf 122610379350219) (lf 3227973)) (node (node (lf 10805829787) (lf 16107044936) (lf 10805829787) (lf 10805829787)) (node (lf 4362584112) (lf 7969849208440028119066) (lf 4362584112) (lf 4362584112)) (lf 1859779) (lf 116554004594699)) (node (node (lf 15503646887) (lf 126458467762266) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 101166881570864) (lf 48933703852103) (lf 48933703852103)) (lf 16040911023) (lf 98967589650476))) (node (node (node (lf 5435957261) (lf 8855355989767643299894) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 5534689831825006821388) (lf 12953460911) (lf 12953460911)) (lf 14698569875) (lf 3244301)) (node (node (lf 87421711769747) (lf 119859653066816) (lf 87421711769747) (lf 87421711769747)) (node (lf 2039993) (lf 882806691967041556) (lf 2039993) (lf 2039993)) (lf 15101304989) (lf 3293521)) (node (node (lf 10625756967207516225552) (lf 8486529206778466173004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 1071957877122252832) (lf 13356277955) (lf 13356277955)) (lf 61029942616135) (lf 16107044875)) (node (node (lf 10994520702001000833034) (lf 136354743648356) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13758980291) (lf 891820490707484740) (lf 13758980291) (lf 13758980291)) (lf 974947) (lf 116559775957036)))) (node (node (node (node (lf 286731) (lf 1008905279020531764) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1103500665894404116) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713499443340) (lf 122058139566174) (lf 112713499443340) (lf 112713499443340)) (lf 2007221)) (node (node (lf 46732801187861) (lf 131953610063926) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 7010483400919983849484) (lf 12550824099) (lf 12550824099)) (lf 48934106488855) (lf 3162395)) (node (node (lf 17594132414476) (lf 1008922871206674504) (lf 17594132414476) (lf 17594132414476)) (node (lf 12685107357) (lf 1071957876451164182) (lf 12685107357) (lf 12685107357)) (lf 53332690018385) (lf 954848888546885643)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 828755801064947750) (lf 117111747289283) (lf 117111747289283)) (lf 57731273498697) (lf 918820090991411228))) (node (node (node (lf 188423) (lf 1116991671688151092) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1103500667102363686) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8191327250706466537534) (lf 14966972619) (lf 14966972619)) (lf 141303956054201)) (node (node (lf 10256777031044682629126) (lf 8412634134196832010298) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 882806691430170636) (lf 1499191) (lf 1499191)) (lf 12691792317210438565960) (lf 3195179)) (node (node (lf 8117414157133615890572) (lf 1035951066443415624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691405471) (lf 828755800259641370) (lf 106115691405471) (lf 106115691405471)) (lf 1153045214564941984) (lf 1026919677798285323)) (node (node (lf 125906229502117) (lf 15033172054) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8191327237512327004198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15168258218) (lf 8412724189696705167388))) (node (node (node (lf 112161730035853) (lf 9150422830154240180278) (lf 112161730035853) (lf 112161730035853)) (node (lf 35737416622125) (lf 134706147819630) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 999907975907491910) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248952513)) (node (node (lf 14563942549) (lf 9150666026733141884986) (lf 14563942549) (lf 14563942549)) (node (lf 136902151184567) (lf 909804097522712588) (lf 136902151184567) (lf 136902151184567)) (lf 120410684874907) (lf 3211591)) (node (node (lf 12819095707) (lf 8855392030659290234956) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 828755800662294560) (lf 106115691323553) (lf 106115691323553)) (lf 55531981545509) (lf 136347495612423)) (node (node (lf 12416508069) (lf 8855464099248444571744) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 855780693203468336) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913457) (lf 8412553061706957799468))) (node (node (node (lf 1204243) (lf 9150539923744552026166) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 6493920523659648335884) (lf 132504104607917) (lf 132504104607917)) (lf 48933972369429) (lf 3211535)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293658) (lf 8191210134026410508308) (lf 34088820293658) (lf 34088820293658)) (lf 8265136760400524181660) (lf 3227993)) (node (node (lf 12953329823) (lf 9150621000632472748108) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 855771897110446112) (lf 13624729795) (lf 13624729795)) (lf 65428391780423) (lf 9150359765465805717532)) (node (node (lf 102815948431523) (lf 136355548954736) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698504387) (lf 999906881764573252) (lf 14698504387) (lf 14698504387)) (lf 811059) (lf 119858310889516)))) (node (node (node (node (lf 548899) (lf 12080185396) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 1103469879971020826) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 882809985938522174) (lf 1695823) (lf 1695823)) (lf 7986798679)) (node (node (lf 10537312403) (lf 918836583665827898) (lf 10537312403) (lf 10537312403)) (node (lf 29140413874196) (lf 828752500785184780) (lf 29140413874196) (lf 29140413874196)) (lf 4353827965996922093590) (lf 3211553)) (node (node (lf 121506840682651) (lf 1117009263874179144) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685058221) (lf 7969885235038023893014) (lf 12685058221) (lf 12685058221)) (lf 53332622901328) (lf 810742494416699403)) (node (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561924366530) (lf 891813892429758502) (lf 116561924366530) (lf 116561924366530)) (lf 66528037642341) (lf 1116978477548503068))) (node (node (node (lf 221195) (lf 9150593965840568942644) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1103490771766001706) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 891820483728162884) (lf 16040845519) (lf 16040845519)) (lf 1153058410180837560)) (node (node (lf 12282224791) (lf 9150539925943575281722) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 7231979437793722482700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885013) (lf 3244337)) (node (node (lf 4228128799) (lf 1035953265466703944) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 828759098794573850) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6913040483) (lf 1008906378532012043)) (node (node (lf 10846928735012479320070) (lf 15435874390) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13826056386) (lf 828759099868315690) (lf 13826056386) (lf 13826056386)) (lf 13503521126143398363182) (lf 9150611967044938924060))) (node (node (node (lf 647199) (lf 100061330079798) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 134703328591940) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 118754235842640) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 1777825) (lf 12885491776) (lf 1777825) (lf 1777825)) (node (lf 12953526453) (lf 7010456383720266088468) (lf 12953526453) (lf 12953526453)) (lf 990912328639266970) (lf 3342663)) (node (node (lf 14966841503) (lf 1035940071327055948) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545760) (lf 792721502327144480) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 55531914428452) (lf 1117012562409111563)) (node (node (lf 12416589989) (lf 9150666047623862812768) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 972874283515314224) (lf 1663051) (lf 1663051)) (lf 62129789796400) (lf 105564659515436))) (node (node (node (lf 10134659219) (lf 1080963973643943990) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7305577262904345001996) (lf 3691421747) (lf 3691421747)) (lf 48384216547348) (lf 3326223)) (node (node (lf 120409073868947) (lf 8855473088855513284672) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 828747003898052630) (lf 105016045559963) (lf 105016045559963)) (lf 52232909938767) (lf 3342687)) (node (node (lf 123708011454621) (lf 136353133035596) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 999887085186564128) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 98966515908636)) (node (node (lf 12550791339) (lf 1103475376589717516) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 972886383511928902) (lf 44535388921869) (lf 44535388921869)) (lf 2007267) (lf 9150611975841031946284)))) (node (node (node (node (lf 1597603) (lf 9150503893848021368884) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 1103475378200330276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 891817185193279550) (lf 7449747535) (lf 7449747535)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 1026922976333332538) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 7305658327697637818380) (lf 3557064724) (lf 3557064724)) (lf 66526426882133) (lf 3227941)) (node (node (lf 88521223348365) (lf 126450683002952) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 972859989864153110) (lf 1564735) (lf 1564735)) (lf 123710025212121) (lf 11543085067)) (node (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125358554316997) (lf 999900283486847014) (lf 125358554316997) (lf 125358554316997)) (lf 13282160193960349040712) (lf 8486457122796149047324))) (node (node (node (lf 42334217805837) (lf 125356405981236) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 134701986414640) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 107759119499332) (lf 62127843418185) (lf 62127843418185)) (lf 2007261)) (node (node (lf 1237141) (lf 12482953274) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651826838) (lf 8191210129628363997196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 52232909840411) (lf 3326271)) (node (node (lf 6375596059) (lf 1080990361923141704) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 101165405175834) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789603) (lf 1116998268757737483)) (node (node (lf 12282290339) (lf 123159932829786) (lf 12282290339) (lf 12282290339)) (node (lf 126457663250626) (lf 855777394668585002) (lf 126457663250626) (lf 126457663250626)) (lf 16175194319) (lf 9150666010240467468316))) (node (node (node (lf 1695919) (lf 7822338321638029361206) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 134704670638160) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698586323) (lf 1071975465952804952) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 50031738724379) (lf 9150539929242110165056) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 7010483405318030360596) (lf 16711622837) (lf 16711622837)) (lf 14832853197) (lf 3178833)) (node (node (lf 53330676293661) (lf 119860458373196) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 909828290536620064) (lf 1597507) (lf 1597507)) (lf 1099004218327990436) (lf 1117015860944044043)) (node (node (lf 101166882275492) (lf 9150621013826612281444) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 909831590682116158) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140753663541424) (lf 8855355984270085161004))) (node (node (node (lf 10403111059) (lf 8486511180285328752694) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 666609717644263436) (lf 3959873587) (lf 3959873587)) (lf 119311307415701) (lf 3277077)) (node (node (lf 981886983818403986) (lf 112155958018120) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 102816351084699) (lf 828753600967917590) (lf 102816351084699) (lf 102816351084699)) (lf 123710025195679) (lf 3309935)) (node (node (lf 2617548835) (lf 1117009263874195540) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 828759099465662500) (lf 46734412161093) (lf 46734412161093)) (lf 1108016365720846534) (lf 8264979100320919928860)) (node (node (lf 26941055131685) (lf 134699570495500) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633099788) (lf 111063023091786) (lf 43985633099788) (lf 43985633099788)) (lf 2023603) (lf 136350985551916))))) (node (node (node (node (node (lf 548869) (lf 100067638165556) (lf 548869) (lf 548869)) (node (lf 26391299309580) (lf 1103486372243030036) (lf 26391299309580) (lf 26391299309580)) (node (lf 121509793849485) (lf 130854232637520) (lf 121509793849485) (lf 121509793849485)) (lf 2040053)) (node (node (lf 1220629) (lf 9150611981338590085174) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 7231817308207136849932) (lf 12550856883) (lf 12550856883)) (lf 9003002018649834291348) (lf 3227927)) (node (node (lf 15944730714125) (lf 1117004865827602504) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 972878684648833046) (lf 12953559227) (lf 12953559227)) (lf 123160269275294) (lf 810733698323546123)) (node (node (lf 12013838499) (lf 8412724220483030745172) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 855774094523088932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870067985174806694) (lf 864776895194464284))) (node (node (node (lf 2483200005) (lf 9150539922645040398388) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 134701181108260) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 972881979022901310) (lf 7449731143) (lf 7449731143)) (lf 8121139288)) (node (node (lf 117110136348821) (lf 7822338323837052616762) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 7305676342096147333132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 66526963769429) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 1026940568519524424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732412989545260630046) (lf 7231844337501482516506) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1153045214564942040) (lf 918833285130780683)) (node (node (lf 12148121765) (lf 1035951066443415638) (lf 12148121765) (lf 12148121765)) (node (lf 56630687883331) (lf 8781505954281794551846) (lf 56630687883331) (lf 56630687883331)) (lf 15973761226) (lf 1116978477548617756))) (node (node (node (lf 13691486349) (lf 131953475846196) (lf 13691486349) (lf 13691486349)) (node (lf 16040452263) (lf 134704671424600) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487368) (lf 8191327255104513048646) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 17249018081)) (node (node (lf 1777815) (lf 9150611983537613340730) (lf 1777815) (lf 1777815)) (node (lf 136901614297269) (lf 891789699013197836) (lf 136901614297269) (lf 136901614297269)) (lf 122610379350171) (lf 3260741)) (node (node (lf 12819112095) (lf 16643981384) (lf 12819112095) (lf 12819112095)) (node (lf 4362584096) (lf 8191210137324945391642) (lf 4362584096) (lf 4362584096)) (lf 1859747) (lf 1117009263874179083)) (node (node (lf 127005875298467) (lf 131956025983066) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 999900284157935664) (lf 57729796874311) (lf 57729796874311)) (lf 1080995317645164718) (lf 819749695953223724))) (node (node (node (lf 3288604689) (lf 9150503894947532996662) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 5903624713299868942348) (lf 16174686383) (lf 16174686383)) (lf 981901281160872082) (lf 3260685)) (node (node (lf 102815008792731) (lf 8486511185782886891584) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 101165002522644) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3342673)) (node (node (lf 10625756967207516209168) (lf 8855464088253328293964) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624713411) (lf 7231979448788838760480) (lf 13624713411) (lf 13624713411)) (lf 61029942616103) (lf 16643981319)) (node (node (lf 10994520702000933650442) (lf 9150666050922397696102) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698520779) (lf 909834889216999492) (lf 14698520779) (lf 14698520779)) (lf 974931) (lf 1080958476085805100)))) (node (node (node (node (lf 548875) (lf 1035926877187407924) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 134700107366420) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960038027404) (lf 1071978769453793374) (lf 120960038027404) (lf 120960038027404)) (lf 8121147495)) (node (node (lf 46732801122309) (lf 136351656640566) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 7231844329804901122060) (lf 12550824083) (lf 12550824083)) (lf 47834326425623) (lf 3195163)) (node (node (lf 15944663597068) (lf 1026937269984591944) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953559221) (lf 7305766419586253045782) (lf 12953559221) (lf 12953559221)) (lf 53332690018337) (lf 85767678558219)) (node (node (lf 15235113123) (lf 8486529211176512684116) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 828759099599880230) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642343) (lf 954848888547246108))) (node (node (node (lf 319495) (lf 12080300084) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1103512761730449446) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 972881980096708670) (lf 16040714443) (lf 16040714443)) (lf 1153058410315284664)) (node (node (lf 84023517546408279781031942) (lf 9150503897146556252218) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 909828289194442764) (lf 34638307581975) (lf 34638307581975)) (lf 12691900407449987498056) (lf 3260715)) (node (node (lf 1302559) (lf 1080987063388209224) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 765696604417376282) (lf 106115691372703) (lf 106115691372703)) (lf 1153045214564909216) (lf 1116991671687872523)) (node (node (lf 1026919682631049378) (lf 1080989262411497558) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768226848774) (lf 972868785957175334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130857051963562) (lf 9150593952646429409308))) (node (node (node (lf 139275) (lf 864791188845625398) (lf 139275) (lf 139275)) (node (lf 62126769446959) (lf 1103500668712976446) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 8781650087062056714310) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248821441)) (node (node (lf 1515669) (lf 131953878499386) (lf 1515669) (lf 1515669)) (node (lf 1515703) (lf 972854492306014220) (lf 1515703) (lf 1515703)) (lf 999920078253867210) (lf 3227975)) (node (node (lf 14966579355) (lf 9150539935839179931724) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 828759099197227040) (lf 141300197744817) (lf 141300197744817)) (lf 57731139018789) (lf 136347495612427)) (node (node (lf 1368229) (lf 9150612004428334268512) (lf 1368229) (lf 1368229)) (node (lf 57730333745221) (lf 7969885249331675054128) (lf 57730333745221) (lf 57730333745221)) (lf 62129856716849) (lf 9150422824656682041388))) (node (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 828743704692031500) (lf 16174817457) (lf 16174817457)) (lf 46734814781461) (lf 3244303)) (node (node (lf 102815008776339) (lf 8855464081656258527296) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820228122) (lf 7969885233938512265236) (lf 34088820228122) (lf 34088820228122)) (lf 1826911) (lf 3342681)) (node (node (lf 15100813471) (lf 126457528238156) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 87967910199328) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 94568469331996)) (node (node (lf 11611234467) (lf 1103466580496564236) (lf 11611234467) (lf 11611234467)) (node (lf 981897982156300482) (lf 107764488405060) (lf 981897982156300482) (lf 981897982156300482)) (lf 679987) (lf 9150593961442522431532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822338320538517733428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123812) (lf 1103472079396962336) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465227) (lf 7969876249829001691198) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 12147925139) (lf 102260353335354) (lf 12147925139) (lf 12147925139)) (node (lf 3557179428) (lf 6272640659568023879692) (lf 3557179428) (lf 3557179428)) (lf 1777753) (lf 3244321)) (node (node (lf 86322065875085) (lf 14227767368) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 891795196571336726) (lf 12685058205) (lf 12685058205)) (lf 53332622901280) (lf 918828887084204043)) (node (node (lf 55528894341157) (lf 9150621005030519259220) (lf 55528894341157) (lf 55528894341157)) (node (lf 125358017388738) (lf 909828290939273254) (lf 125358017388738) (lf 125358017388738)) (lf 62129454227529) (lf 10469572636))) (node (node (node (lf 352267) (lf 123157382692916) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1103500667370799146) (lf 11879702699) (lf 11879702699)) (node (lf 1071978770998051014) (lf 7969885260326791331908) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105589)) (node (node (lf 100615985488019) (lf 116560715481146) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 7305766414088694906892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16711950553) (lf 3309873)) (node (node (lf 6375612447) (lf 1080989262411497544) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327662) (lf 855785094605422618) (lf 864796144299327662) (lf 864796144299327662)) (lf 15504023779) (lf 12214255627)) (node (node (lf 10847144907794593103878) (lf 1117024657037197398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663250626) (lf 909828291207708714) (lf 126457663250626) (lf 126457663250626)) (lf 1648379043718479918) (lf 125354795368476))) (node (node (node (lf 81605370723245044590002182) (lf 1008906378532159542) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 134703462613062) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 1071975465952673872) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 1777849) (lf 7822338327135587500096) (lf 1777849) (lf 1777849)) (node (lf 12953526453) (lf 7231817312605183361044) (lf 12953526453) (lf 12953526453)) (lf 999919527894007962) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 1080976068271849548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595480224) (lf 8781442900588476366880) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 57181383196708) (lf 14630469643)) (node (node (lf 1450149) (lf 131956428636256) (lf 1450149) (lf 1450149)) (node (lf 50033081294923) (lf 8781623053369664536624) (lf 50033081294923) (lf 50033081294923)) (lf 62129789599792) (lf 1116987273641525292))) (node (node (node (lf 10403094675) (lf 12214517814) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 7453151215494289850380) (lf 3959857203) (lf 3959857203)) (lf 46734747664404) (lf 3178773)) (node (node (lf 837756402579759250) (lf 126456722931776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276715) (lf 7010456384819777716246) (lf 105015911276715) (lf 105015911276715)) (lf 105784551419033653416149022) (lf 3228009)) (node (node (lf 15101075617) (lf 1008922871206690900) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 1071944679627227168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941383) (lf 819740899860201500)) (node (node (lf 12550758563) (lf 1103478675124649996) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 999907981276201030) (lf 42336231399437) (lf 42336231399437)) (lf 2007251) (lf 9150620983040286703660)))) (node (node (node (node (lf 13020446866) (lf 112162266251316) (lf 13020446866) (lf 13020446866)) (node (lf 846773498580074636) (lf 1103478676735262756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 7969885257028256448574) (lf 5302214727) (lf 5302214727)) (lf 136356019617974)) (node (node (lf 117110136283283) (lf 1035930175722291258) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 7453232280287582666764) (lf 103915996995749) (lf 103915996995749)) (lf 53332287348809) (lf 3309861)) (node (node (lf 103914654638221) (lf 131948912230472) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 8781623039076013375510) (lf 35738356244535) (lf 35738356244535)) (lf 123710025212065) (lf 819754091852234763)) (node (node (lf 11611185315) (lf 136353669906516) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 101166210678822) (lf 1630279) (lf 1630279)) (lf 13282196226605860028488) (lf 8855392004271011168284))) (node (node (node (lf 80999653353768227677749252) (lf 8855473082258443518004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 134702926594110) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 8191327254005001420868) (lf 62128917192781) (lf 62128917192781)) (lf 2007229)) (node (node (lf 14563860629) (lf 8412697184591615311930) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 855760901994168332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 51683154083914) (lf 3350935)) (node (node (lf 4228112407) (lf 1117019159478976584) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 999900282681540634) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892579) (lf 12885426187)) (node (node (lf 15503515811) (lf 8855464095949909688410) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 882806693846089776) (lf 44535120453701) (lf 44535120453701)) (lf 16175194287) (lf 131951865233436))) (node (node (node (lf 13825851550) (lf 918834385313693750) (lf 13825851550) (lf 13825851550)) (node (lf 11879702701) (lf 16442523728) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 1071978764487688286) (lf 14295916739) (lf 14295916739)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 116561118134336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581241) (lf 7231844334202947633172) (lf 1581241) (lf 1581241)) (lf 14832853149) (lf 3211601)) (node (node (lf 53330676293649) (lf 8412724216084984234060) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 101165807829024) (lf 4765294659) (lf 4765294659)) (lf 134155788124324) (lf 15033171979)) (node (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 104465953325118) (lf 120410416455883) (lf 120410416455883)) (lf 16175186096) (lf 9150503889449974857772))) (node (node (node (lf 14161207443) (lf 8855446061760190873654) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 8781316788803793485836) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834406084) (lf 3293461)) (node (node (lf 981886983952621714) (lf 981896874993221704) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855787295844221098) (lf 7305658333195195957270) (lf 855787295844221098) (lf 855787295844221098)) (lf 123160269373646) (lf 3342703)) (node (node (lf 2885984291) (lf 14227783764) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 891813892295540772) (lf 55530505183301) (lf 55530505183301)) (lf 1108016365720846502) (lf 8412553052910864777244)) (node (node (lf 26941055131661) (lf 1103469879568367636) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336164282380) (lf 999910180299456586) (lf 42336164282380) (lf 42336164282380)) (lf 1859795) (lf 819754093999734836))))) (node (node (node (node (node (lf 155655) (lf 9150449850652492824628) (lf 155655) (lf 155655)) (node (lf 24741830492172) (lf 1103489670777962516) (lf 24741830492172) (lf 24741830492172)) (node (lf 121509793800333) (lf 999917876880851032) (lf 121509793800333) (lf 121509793800333)) (lf 2007269)) (node (node (lf 29139004465171) (lf 125356540198966) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 7305604284502109274124) (lf 12282388643) (lf 12282388643)) (lf 52232775721031) (lf 3277079)) (node (node (lf 18143888187405) (lf 13690830920) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 999900282413105174) (lf 12685107381) (lf 12685107381)) (lf 122610177917086) (lf 85766739034123)) (node (node (lf 15235063971) (lf 8855446078252865290324) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 7969849213937586257956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454243941) (lf 9150449837458353291292))) (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 134702523793446) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 999903577189777470) (lf 7449862223) (lf 7449862223)) (lf 8121024600)) (node (node (lf 954862087519248530) (lf 918836584336949306) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 765688909446594572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 66526426865737) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 14630469704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405495) (lf 7305631313796454940698) (lf 106115691405495) (lf 106115691405495)) (lf 1013431976714764448) (lf 954862082686615563)) (node (node (lf 15369347237) (lf 1080987063388209238) (lf 15369347237) (lf 15369347237)) (node (lf 56630687948871) (lf 7969885243834116915238) (lf 56630687948871) (lf 56630687948871)) (lf 15973761194) (lf 10469687324))) (node (node (node (lf 13691617421) (lf 136351522422836) (lf 13691617421) (lf 13691617421)) (node (lf 16040583343) (lf 134705074077790) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 972886378143219782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018049)) (node (node (lf 1319061) (lf 125356808634426) (lf 1319061) (lf 1319061)) (node (lf 12953526455) (lf 8781541968785162420236) (lf 12953526455) (lf 12953526455)) (lf 122610245066955) (lf 3342661)) (node (node (lf 14966595743) (lf 954875276960628812) (lf 14966595743) (lf 14966595743)) (node (lf 4362469408) (lf 855768598575562778) (lf 4362469408) (lf 4362469408)) (lf 1876069) (lf 14227767307)) (node (node (lf 1035927981531652258) (lf 136354072559706) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 101166881767472) (lf 57730333745223) (lf 57730333745223)) (lf 1974385) (lf 8264961094718503436332))) (node (node (node (lf 5436088337) (lf 112162400469046) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 6051198665889813790732) (lf 12953460909) (lf 12953460909)) (lf 1744981) (lf 3326221)) (node (node (lf 102814874558611) (lf 8855446067257749012544) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1071957876316946452) (lf 34638576050203) (lf 34638576050203)) (lf 14832803997) (lf 3178841)) (node (node (lf 10805829789) (lf 9150611993433217990732) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 7969849211738563002400) (lf 14161584323) (lf 14161584323)) (lf 65427989127239) (lf 16643981323)) (node (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198019) (lf 107764488208452) (lf 13893198019) (lf 13893198019)) (lf 974899) (lf 1116987273641639980)))) (node (node (node (node (lf 286739) (lf 1080962874132201524) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1103500666028621846) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 130854232637544) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147479)) (node (node (lf 10182836931262867980292) (lf 864793387868880954) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 7305631306099873546252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 52232641372183) (lf 3244315)) (node (node (lf 17594132365324) (lf 1035944469373550664) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953559213) (lf 7969849206241004863510) (lf 12953559213) (lf 12953559213)) (lf 53332689952801) (lf 1116978477548142603)) (node (node (lf 8338730055520019054755) (lf 8855464092651374805076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 855785095410728998) (lf 125908377182403) (lf 125908377182403)) (lf 62129454243913) (lf 85767678918684))) (node (node (node (lf 581639) (lf 119858847760436) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1103478677137915946) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 999903577860980798) (lf 14966972615) (lf 14966972615)) (lf 9445854497302812229816)) (node (node (lf 10671546515) (lf 112162668904506) (lf 10671546515) (lf 10671546515)) (node (lf 531458844581576742) (lf 101164465651724) (lf 531458844581576742) (lf 531458844581576742)) (lf 12691900407449987481672) (lf 3178801)) (node (node (lf 2214846491) (lf 1117015860944044104) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 7969759136447480545306) (lf 105015911309487) (lf 105015911309487)) (lf 1153045214430691488) (lf 12080021515)) (node (node (lf 1368103) (lf 1117018059967332438) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 999890383721447462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 139271) (lf 8265006136212335362102) (lf 139271) (lf 139271)) (node (lf 35737416605713) (lf 1103490773510832196) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 972888577166475338) (lf 1728595) (lf 1728595)) (lf 1157561459784024256)) (node (node (lf 1777813) (lf 136351925076026) (lf 1777813) (lf 1777813)) (node (lf 16711622839) (lf 1071933684510949388) (lf 16711622839) (lf 16711622839)) (lf 999920078253867162) (lf 3260743)) (node (node (lf 12819095703) (lf 116561923440716) (lf 12819095703) (lf 12819095703)) (node (lf 7121298999747529801888) (lf 7305703374689027883040) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 57181383442500) (lf 704523)) (node (node (lf 1450151) (lf 125359358771296) (lf 1450151) (lf 1450151)) (node (lf 57730333810761) (lf 972874282441506864) (lf 57730333810761) (lf 57730333810761)) (lf 62129454063665) (lf 102266124582956))) (node (node (node (lf 1812111379) (lf 1008906378532274230) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880044) (lf 7010429357724455305228) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 48933972254741) (lf 3260687)) (node (node (lf 120407194820755) (lf 9150611986836148224064) (lf 120407194820755) (lf 120407194820755)) (node (lf 32438948806682) (lf 891794097059708948) (lf 32438948806682) (lf 32438948806682)) (lf 53332690034775) (lf 3211615)) (node (node (lf 12953329821) (lf 9150666036628746534988) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1071944679627030560) (lf 15235342531) (lf 15235342531)) (lf 4353927054535982596166) (lf 7527082315773431414812)) (node (node (lf 12550774955) (lf 1103469879031496716) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1071964475802632260) (lf 1679437) (lf 1679437)) (lf 64877763379250) (lf 123156845821996)))) (node (node (node (node (lf 1335443) (lf 918833285802065972) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 1103500666699710496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 8191237178713918963774) (lf 5436465223) (lf 5436465223)) (lf 16712130791)) (node (node (lf 14295408787) (lf 981886979388538938) (lf 14295408787) (lf 14295408787)) (node (lf 3557179412) (lf 828753600296828940) (lf 3557179412) (lf 3557179412)) (lf 53332287348821) (lf 3277089)) (node (node (lf 103914386186381) (lf 123151745466440) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 8781541974282720559126) (lf 12684992669) (lf 12684992669)) (lf 53332622835744) (lf 1008900880973791243)) (node (node (lf 55528894275589) (lf 126458065109076) (lf 55528894275589) (lf 55528894275589)) (node (lf 125358554259650) (lf 101166210482214) (lf 125358554259650) (lf 125358554259650)) (lf 66527500738633) (lf 7822338307344378200092))) (node (node (node (lf 614411) (lf 8855464075059188760628) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 134701583761450) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 891820485338775620) (lf 62128917192783) (lf 62128917192783)) (lf 2105565)) (node (node (lf 100066162565266) (lf 1026922976333447226) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076653869361651925142) (lf 855760900383555596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136354476007636) (lf 3326257)) (node (node (lf 2080595991) (lf 1117018059967332424) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 882806692369694746) (lf 864796144299327646) (lf 864796144299327646)) (lf 1876195) (lf 864793387331960843)) (node (node (lf 10847144912192639614982) (lf 16107044950) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15436669122) (lf 101166478917674) (lf 15436669122) (lf 15436669122)) (lf 13503521126143398363182) (lf 9150620974244193681436))) (node (node (node (lf 1433759) (lf 1116992771199664182) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 134703462809670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 122052770775120) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 972878685320429716) (lf 9150503900445091135552) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1515701) (lf 7305604288900155785236) (lf 1515701) (lf 1515701)) (lf 15101305051) (lf 3195211)) (node (node (lf 1318945) (lf 1117004865827684428) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 882806692772347936) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 134155788370116) (lf 1026943867054456843)) (node (node (lf 1515685) (lf 136354475212896) (lf 1515685) (lf 1515685)) (node (lf 50032947060803) (lf 882809992917844030) (lf 50032947060803) (lf 50032947060803)) (lf 62129386946608) (lf 11543314476))) (node (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 666609716033650700) (lf 3557187619) (lf 3557187619)) (lf 48384216432660) (lf 3195157)) (node (node (lf 981871590655615122) (lf 136352327729216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911276699) (lf 828750302432985110) (lf 105015911276699) (lf 105015911276699)) (lf 12913153249393488019486) (lf 3309929)) (node (node (lf 1008911880453079196) (lf 1026937269984608340) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 828753601907441700) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 8412535038512355262492)) (node (node (lf 837765199746654370) (lf 1103489670241091596) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535388872717) (lf 108864000032838) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 126455380754476)))) (node (node (node (node (lf 1409392645) (lf 954862082821095476) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1103489671851704356) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8191246185913173721150) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 12147990677) (lf 1080966172667084858) (lf 12147990677) (lf 12147990677)) (node (lf 103915996995733) (lf 747674510937079820) (lf 103915996995733) (lf 103915996995733)) (lf 66526963769431) (lf 3211559)) (node (node (lf 121506840682637) (lf 136347495612488) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244527) (lf 6272613645666841002010) (lf 35738356244527) (lf 35738356244527)) (lf 141302345490649) (lf 837768490630152203)) (node (node (lf 12148056227) (lf 1117012562409111638) (lf 12148056227) (lf 12148056227)) (node (lf 47833655337027) (lf 1071957877524906022) (lf 47833655337027) (lf 47833655337027)) (lf 16040878283) (lf 9150539909450900865052))) (node (node (node (lf 81000833945388945089052676) (lf 9150620987438333214772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 134703329247300) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418129) (lf 972885278631592004) (lf 62127843418129) (lf 62127843418129)) (lf 1810621)) (node (node (lf 1319063) (lf 8412724206189379584058) (lf 1319063) (lf 1319063)) (node (lf 106115288719541) (lf 882782498147827724) (lf 106115288719541) (lf 106115288719541)) (lf 51683154083866) (lf 3178821)) (node (node (lf 6375596055) (lf 15435874376) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1071957876719599642) (lf 1581121) (lf 1581121)) (lf 15504007363) (lf 123151745351687)) (node (node (lf 12282355879) (lf 9150612001129799385178) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 891813893100847152) (lf 48933166964805) (lf 48933166964805)) (lf 132507192058063) (lf 136349911810076))) (node (node (node (lf 2214731789) (lf 8412634131997808754742) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 134704670769240) (lf 106114751783085) (lf 106114751783085)) (lf 14295916691) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 1080969471202082880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 7305631310497920057364) (lf 16711688377) (lf 16711688377)) (lf 15101305045) (lf 3244369)) (node (node (lf 10625612834976808796176) (lf 9150593979034708475980) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 972878685319921696) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 15301640203)) (node (node (lf 90067113590792198824411146) (lf 9150666049822886068324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 972881985465417790) (lf 13893214411) (lf 13893214411)) (lf 140753663541424) (lf 954857684774584364))) (node (node (node (lf 12013756563) (lf 9150593966940080570422) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 6272586616372495335436) (lf 12550840499) (lf 12550840499)) (lf 9003002018649834406036) (lf 3326229)) (node (node (lf 1286173) (lf 1008918473160097864) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 882806692101259286) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008928926708908190) (lf 3252619)) (node (node (lf 2886000675) (lf 8412697198885266473044) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 101166076264484) (lf 55531042054213) (lf 55531042054213)) (lf 1071983720075411622) (lf 8855274910680699322396)) (node (node (lf 24741897609229) (lf 1103472078591655956) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633050636) (lf 118759604551760) (lf 43985633050636) (lf 43985633050636)) (lf 1859763) (lf 8264961099116549947444))))))
set_option maxRecDepth 524288 in
private def p24696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e41374d6b86de0db43014cd3806a08ac6694d69862a0a8a6b3c4e10811359666b83929ac717dc3164d6184fa0a8a6afc4190cd135760a7805c9ab714dc2ab4d5186720cec1858d509ab314cc2a94d57845a19b26aac4e50c810b9e173822b0d161aa46a9800f03c9354e173813901b9354614283029a9f0cac02e4c9b82a6326a6a6c511088d352e1ae83a89a9316ec02e4d4780320eca6a2c161007e350e33086929a83335c1cb4d3f8866348a64dc247193534f621783b89a7714dc2d54d398cf2198a69bc53d0b0134d61b18d33885e0eca565c3f7007d2b0e5618569159534c628881608caf02ac64f86569a5f09d4174421384261902696c363076534ae1b183929a53006c1ca4d2784f60baa666c669199934263348d089a4b11bc0484d23848e171215dc1f9057534762af83ba9a0b0d741d54cdf848e0ce266dc363072d335e1b483670c053326123833a8d6309cc14a40618c86323a010c06100420804358470388760fe215dc0ff00850ace15985fb05751c0666d83aa8d6300c435846ff805a332237ec02d19ad116602f8cde88af115c22c41df806a077a37dc4191a091be60988d1c81bb00cc06e41b3805a06ca0f0c03503c1037e01980de81c300cc07043ab805e0eaa01ec03100790f6e01b83da875300bc1d443af805e0eba1d6c02f075906de01681b6837300b40dc40ab805602aa054c02b01510f6601b83d8807f00c401f46f7887a0fe20f2c03503c9078e01a81e28cab1bfc32a46f58dfe1bd2375c6ff0dd51a6e37f869a8cf31bfc33c46698e0219a2328c7010ca11b5638086d48d7b1af437e46f38d7a1bca376c6bd0dd91b9635e86e48d8f1af436346f18de21bea360c6f10ded1a76378869c8d2f1be434b46538e06194a32cc7030d81005632c80148caf195c00a46558caa0052329c65300291946328801499ab01c40158cd49a4304bc6904cab860e32aa319c6050c6532563028c94992f181464b45598c0e1562153c60b054d11fe304847e8abb181c2ae455b8c0e156a242c60909091206304848088fb182423e44838c12120a152c60b05490aa630582a88547182c151462d8c0a18b2318c6050c6118be302862e830f182c0c34c9d86d63272690c03300de040406e4d1f8a860072091c6490bc10486091863f02410956112806506820952290c52119eb051c28243578c6e18fc1a8434f86ae18e41a7468b8e021a2a352c01519ea1a9268ec06d0151346e00c83989a3301d400e43378162020a02ac0550b9a0cda0dac02d036919be33780549a2f15944f34d1584c60172689c26500b919ee37c867a9a230d040af4cd799ae0152687c6cb0daf1c0c36b4d0d846a017266cc05519b202aa11bc23700b91e161a087849a1710cc2834d098db61122351c6a300a919ce33980549a0f0c740af46698cd2015219bc33704b5332666481b49a0b143c2264cd799ae06e2668c01500aa334432946c38dfe1b0a369c6bd0da519ae335805499a70b9c02a8cd301b9340e11d85d883bf0b9c0ef4d0188aa13bc25f4cff89de273a67ec239067133ee01a81de99f31b9435e866699ef083c021465d8cba1b9267ac6f10cb119c6338805499e709d414b4cf1859a0ad2677c14b067933b62c4862299d709d41754ce984ea0a52355c1e100aa334435546a98e021aa2350c6ff0d4102b6015805519b202b2673c0590679198638186608d5f1abc12b4ce58e061aaa66bccd70d41338e0b9835882ff00b40bf4ce186fa155266fc12f0206015401f86690e02197a32ec0550cba19ca336c66d00a9337602a83ab0cda1b3637f86cc99b71a9437886d082ff05fc0da425984b20152358c03d04aa198438186b08d6b1ad402a46858dfe1a1266cc68519af1bfc33646b58cde327c05442598ce2096432dc65b0d691a06380868099ab04dc054468d8e061a32364c7010d91334e3468cd18e0619aa666c69102c11a8e66686708d0f1a1c37c86a2999f1a4c33bc7030ced33360d98ccb8cb61a92664c6a500aa196c3384cc780f603f2662c2550d5f015419bc6af0e0219a219ac33700ae0cd2661c0590671330613685e0962f16643104b15962e2bf42b28b14852702140c88292997f18342c88620996f182c65b4cbd84920d0a65dc49f0c4932e62288472996f09f41524cb582a632bc19c4cb38c0a190c3164cb18c0a0b443184caf80b61412656c15b068932ae304827f01460a92654c3110c81329e11f81f688b3114c22c8385002a1afc3808650994b136c1f284088aaf181c2ab4ca3893232862288470990f00641c9420d830608340fb46b986d6321a319c6450c650016184830280071c0435c4001800a000c00084170786122c1d480ab0d9e327e37c8686830f0c1c13f82a2830b06140c38602993b10a41d94c9b8866017264cc14709fd325e3238632992b185c3184c93882a112a648c4e10821323e3028632991b015c0bb4c8b8d921c0436d4c8984761712643c42907d9140630581a90ab913f6280805909f932162748c83862e1902640c4e90c8131fe0c481f698fb13843204c7b8c0217e416681c3057131e62bb8c6498ef020407b4c7398e631d64c3849b134d31ce24f84a512f131c6308862498df117422f801c98db1894635c5e7052931a612885d698cf09ec18e82e898cb062411e81c698c713bc630c4550979317e21d844112bd) (q (ReplayFast.packedGroup 6 0x398600f8eac9c6713a471942e185c239826f4c30d1bd137be18a8dee9dff161c6fb4e19848a386277ec15319911be601586f885e308fc1784e0f813e383a63fc23d18fd3bee07584d09df303ac77bc4cf0c020c0a77ac033006a3632779c4331de3090402e4eef8142120a776c60f0c413bae0758ece9dd30a1415a4ee785c6323a772c15704920d62771c2e30c593b8630b8e509dbf17fc2c04edd8c020ae276dc27f060e0bfa76cc4df08fd3b5e2ca858f0b32276a76ac93f06fa25b2769c995070225aa49ac5870b2a164c49e4933926e24d44994ed182f608bc0d94ecf88b6133a766c54100393b2e1af83f107b13b2619e833b060a0c0a763c029079615341c34ea988563aa26e7c3131b9d0b6e16d862c9d8b150c1f185a49d87138c18b8dc29d8307bc10a4ebf8416010a75ec60d0c453a662b68e989d67041c7594ebb89ca120a75cc1110089351600f8d448cab132407b42f185e208320d8c01f006201b40988ead00be198c32f86850caa19a40d880a88d3b1a740cd4eb7827e123c0554eb59b9a0e4a759c20100793ac61288346823b04743204eaf88ce0e4a756c10700be00fa750c0910cf21a3a6a2c1071a892a3e00f805f151d1bce27283911bc2120a1d7c569044601946c283af001a004c750468989ea1bcc344465d8cba112a64fc5970c4d13de34486f309ed2ec60ad85188453065414d417f845205fa593c5e7052d1b3e36786cd193e19b400480aa8b0714d42ac4459806611622bfc5830bee15fa547c10717612a1e5438b27020a2a3a543c10702022a1a248c5ed0bce1242755c3e50b493aa626485029c6701042084d8186c20f6269cc1371c6531762298470989b06542aa4bb1807e34e40484baf9b0200fa165c619059639325d4cc4d175e2ea42b18bb0989b31746258565189931762b4856d18b934de30b8d369c0b0c5c7024ea780da3362752c4dd0c81373e0d58dcf05453a8e29a85809d43088c37f4e9f8bfa18040c74e9d86120bfa74dc35d077e0ea274cc23103693a5e00d8c6f09011b6620a83f107b20e1436186d89d2b10c41da4e9388063a461b283ec9d1f01bc08280de99030c2c6404e8d828208cc1924e8b805604fc3384e898222010a743c3730c05381e1828e069d0b036c25f4e83860a1902740c45d072939fe30c8e7d859e18ba2f2c5e508e5383e1618e0e9cf70df42cb854e9cf315442f186229cef051470b4e758bd211b42a94e73808e049a738c5350aad39be2c58e6d8a66153a735cdd10aad39a618b80410431399e2588dcc9ccb185c7264e63834a0aa2730c647096618ba72fc4b51be139760ca82029cb70c341514e5984022a8a72bc43b0ba1395630b862c9ca70d846684e5185ba3932727c43d0a253936323862c9c9712d43174e4982ea0d62723c17506a539161c084709c8713a42064ad195b22b440818a6c9c8318443114e3d84e60a5a6d4c5b70de219c21ebc19519d10f561ea83d719a12b6e2528da89517021414b4a8384f638f2537ca8314de2b6c0828a8a95072a0c5914e3f83aa0d6271ec0db05d52d0e5a18b6702062ae271dc31d068937d61878df49c73114c2394ad38c7e0d62541cad3020e2a0a537c101020629ba71bc5e30bd2124271ac18b031a180a719c07119b12d965b28103168138c601b841f0cd138be11781410cd938b610580469c57052c17c80f49c53051402e4e27828e0172712c4310771388e0c181f69c43165c2c9893a926b16342c885891269387e22984be9c3b0fcc1f88a709c3709441a14e198aee071a692c0271a49385e11f805c99b300ac66c4e158a7e186c3014e13884a158c1d54e11829201ec05b4ddb8852376a707c27d062a0a92199c14b05f208fc1994e0d85f2329a705c03b07fd382618d81dd05f9381e193828505f9381627480410255380e2198c889c030fc42894dff896a18ca6fec17509be14ba6fdc451092e11ca6fcc5330bdd37de29985509beb099c1ac4df385b20a926f8c2df192d37be16d8ded813e0a926f5c1a5054537a605182d50549379e32386409bcb137c23e4de380ea03d26f0c5fd0aad377e11f833a9bbb10cc2e24ddb86d60ed26ecc6430c81375e0ca82069bab17ac2a94dd3880637461b283929b9f17fc2ad4dcd89b2116c23f4dcb88b6120a6e4c031006a36626e3c1a9054d371625286249b8719243204dc184fa0a9a6dfc1ef000936f627684ce9b77126c2394db98a6e16926dbc4db07ca13326dac53b003936ce31c85d89b6300cc01b8d869b5f17b41774dad8c9609b41ac4dab847e0ce26d4c4730bca18926d3c5e30a9d369629d85390039368e22d84cc9b430b741a7426184c201726cfc60f0c49367624a86249b37028423f4d9984a208126cbc08b0219365624d86249b2707bc2d34d918a6e15626c7c1ef05f9363613a82ee9b1700dc01883fa9b130b4c15443fb887a0fea085c0330062056c0854d8788a61302677c23f05f233ba6c2c02d0da21b34665866d001606d2210c037084219a26c1c4db09a5360633086ca9aff007c015805f1afe1be4340865e9aff041c01e4d7d8a7a16926bdc4e3025535e627080448a5b052403d80f48a4f14b431b85269aef00f46a181609aeb04f415680a89ae703d407c808109991a8e019802d045e04e43514d719a6e17122bac5451a3d15c62b885750c0535be27386409adb) (ReplayFast.packedGroup 6 0x3c6c6a780eb09ba3bdc180824702a635426a7d0711a9d41ce1bd84a3187141c60f783170082069c10d506f8d521a4278dc53703de169c8388d4f03de14dc2d585a7085a41bc1f190169a9f07bc29b85ab0b4e10b478d83ec86530ca46a75071862e03ac26e8ef719360c02837c317000a0bf4072832900b941b67ff897ca0d71894834c6111115419e07584d2a0cb173432e506383760ae2830c1710a5d417e1b183b693cb162c4f2505d98e221da82dc239067540ee81d8620a0b3411415150578702415a421c7f9032a210a82bc37f120923f61c0837f11f93f4e2298fd2a0ab32ec4d8505389ce40ba828c5fd08ba402a766c53f1d9925ee0ca85508a8315044bd504f8716120a826c6e50d31412e8198d00a0930b1c7dfc64b1f7d411e18d8fa68fbf127c25287dea05f065414d8295010a17ac8178482a08b067c00e5043848e090c2bf504185ba36b281fc60f0c2221c281ec3db0daa197a81dc5e30aa140e603485cd044e1aba481c38106fe240a81bc38106fe23fa81ac1951dfd40ce06c81249c8b125c7224fa98c863ea2818c43d0a3140be1bb85529eab143c5ee44bf9eaa12fa815c4a3205540b62c58df6a0570dfc62e502987023172813d01b09a540960d482d7030d408e16b8deca04339c449f501f8cee1b2a77dc5fb0c59377e1818ddf05fd174e12885d299470dec651497b837a160243fc047025120ce00d8392904321fc2518856903f207c40888330946209240fc8211df6207a410c80b094e2082434c869094e2152485c90b123e3cdc4bd4b7198a62dc42878c589313405c17e490b9216245c80f49759c22035a485c97513121284485501f925e12644d4497b92f61274489501d8c221834444501b8856141280cc2ff202f0a2c146801ca02b183c308886ea027024466781609ffb139c7fe5011893e12a44904fcd81423f32807c495090940363078fc49f4f186c7d3500b8b0215f4804c43107653ff62598ffc9f8309447e0500788de189a802c5350ab5400e100829aa00312543134fff8c1e188a7fec0a109093fee2cb86209ff312cc6f84ff78872382a7fac3910aad3fce0e7857e9ddf139c7774ff18a76155a7f7cc71110d3fb6306860f13653fae24a862098670f3c1e683c718653fa62ff82fc9fcf165c7204fe58a7606842ac47d391b200ec3e9496d8c1a25b27f1c53b034615627f0cc9d0afd3f7e142832f05f93f760c88f9106853f6e71e8c71010a3f6624a847e9faf190c7714fd58c0a0a1430c86029f5b09247d64fd388aa25ea7e8c37d0a9d3f3e229899f88a2267a0d8c02d03613f360b7812a9bab375414a4fcb86fe11c2774c1c31dd13f2627789b08af717c42f9857a9f8f138429246d18bf617fc2bd46c18d821b427e2c4a10c493f061a38fc1041136d66da85589f870c6c65e4fc1820e0a6a7dfc26d06a13ef63258cc0903f127c40f4fbb82b60d1a681cd030bc13ee61428fb78c360ae27dac1910ab13ece25184971241245e24d84a7122d3e3e30d8f8e9f63065478e4faf8c863eaa7d6c157068d3ea630d8fa89f5718647d4c2cf0c593e9e0e18cf09f4b065414a4ced8c2a33b27d1c1950d613be626e830b1df13a1e1b88e869f43160c7cfc57f039217727cec3051bcd3e6e31b85d89f33190c2ec4f97860a0a1419382fe9dd3186c7744f958076081a1fec03b07f93e4e13482149f23092410a4f8f838616027c6c6491e0d3e2e0c8855c9eeb09a47ba4f8987023e1e0458f029f0b183c4704f83895232fa7c0c6431e0d3dfe0c882949efb011410e4f039e0611d27bdc38108ed3de60ad84390a3139162288e449eef309460e83bd18293dd60d382149e370d9478d4f7391c6318c4704f71850a0cc417e4f6f85fa052c07b4f6d806600c46cb4db18e8e36c43aa4f6b859a076a794c30f1e513da63108f678c1e184443a4f4382b63d0a407c5930b2e203a658c61919613d9602c833a9a330d9468c4f63861e379a7b0c49f18e13d7e11f8f5d82960ce27adc08519e53d6625286269eaf181432286409eab17b414a4f5384d208727a8c16700b93d3e32485d89e9b0ddc7194f4181b636321b9c3731e813d2e2388f4986ee155a7a3c2b71e8b052403d80f69e8713bc28a4f4186ca155a593cb270c45043e0ad810e9e7f14cc2c3854e9e7b0cc415b4f3b8c2e15ea5a6cbc3169a143c5e24f3984d2177a79bc49f0952242279ac15b0a293cce0348d089b7711446dd4f318c8617826ecc6051bb13cbe31b85e08a571924295426b8c9609ac2f04de78c0a379a65dc60f19753cb6307882c9e570dfc6514f2984ce087256dc08b15b5367e24d8d9e9b77022c6dd4f27811638f2792c08b08e53c8e2f484709e43050c02e4f1f81160a5a4e4c59113913c76045829a9e37069c2ad4f1985920aca78bc4a3094a1e4a78ac4a3094a24da789c1a70ab13c460ad84410a313c3e0ad81089e1b11042eb491f8946129424b891e9e17022c23b4f09828605da783c2690bc13c162398f038bda0a5a402c61110093c0663888049df7128c25288109aef017c6bb4cd38272334a75ec5891d793ace0328eb29a8b017c6a246d986be1b62737c37d1cdd38be0168e2e9c4316247104acb80c62b2a6bcc4e31af1077e11581de8df7019c37d4eeb89ba3bea765c4d91dd53ab620a8eca9d5305347544655829a19526f6c3151bd9))) (q (ReplayFast.packedGroup 6 0x1560348054a28f13946f34b09973a2c241568be09f230c74633834303ba3e426b7c609062e35ba03bc077003945160ca8e78a28710ec61d514189ca0e4423e447b886611ea775c3e51dd544fe219842b1af942e60a690b880430d041128020a27b006c1858988a14b182426c8640a02701b409890129643135c27180f695bb14f48524a8995ba2c845444d6189ce120a6a1c2c11ac12c962dc8d7c95bf18f431d812495bb041c5444a8d97b215a45c741b9845e06e2435c5f910d51bfe2b486fe942704cc033867293df139424249ed93de284c08389ec93df041408089ee950b2a14082810115192a16542810716492b5e56b8a7295ab2b540818adc95af2b7c0818ad695132a240808a8096430414590416580be041c7308d4302c944ee03880aaa27301c406f4e359c6a07da89bc42b1d2144d61b48394a26738d46534af582662bd2898c48b095544be1b0841d075544b6308860f10a544ae0a680f4a25300741c781ac94ff00d40198a7e80ab089c02a512780320e52892c01b00320a3c66b4cc5806a08840fd8cc4a2472e4c1568bd8a0e71b1c3334d85862e41ca698c0671a611bfe6c283ab001a004c37f4d4d87863532890c3e51b05447e18284cf09a610ac1b283292031447605182a8a23705bc1889040a23310542244d6385b206a488b82a30c72358c2ac51178bfe156288ad08f003a0254152503b8b2640ea889c4dd1bb1430621583ec8ddf182c86044f589ea037c34686eea22314f42be46b7861a1ada887c1af03b544361f584cc9aa70b240b7834e857f0afc65b46b7857e358215dc56d0aca2fda08ec11f0239077e6a982bb03bd095e034825708921b9435b510b87e23b1a884c13f091242a274dc4231d35441e20b848b1d3508f611e805ca20b10741b083a8a20701bc09780dea20307dc0c685a4a1ff01ec32a50fd86ba0efc2378384a1f714dc2d34ecf89b23b3a87ccb99055a2f7a87bc31f068543d629e8d92a1e70b3415950f180d20d1a877c30b05fd1c06212817b0e0143b61e985a49b37139c6cd50eb81b63402874c4e71951439e24a908ca1cb17fc2fb82b8a15f09ec18e82ae9b1f0c246c74ed19b2607bc7f446a582f61a947684eb3803e3aca207c041081d41de18a9076a0cf13748334ec186123b0277bc4dd1ded3a6618390ae9c97186432282d11c950f5601b83d48d6b00ac35a4dfd8c9a37f2367c02b0d9d1c062b687011d31438e09890a89a7300cc69c5003a0060d1a12fc25f00b943860d385829bd70c4c6f550df862619027a9c4b11db111ee11d8e26857b0c540d482d72125099623d8265062e01040d38f5283970adc0e582bca1bb02c415c50db856e43660df8f5ca10717e42fd808284cb11ec29b8ff508f643647f285370aae15645a68dd307be0994855908300b9099613285bd0bb9436623d85370aae3f941c6830b09d2431c80b801d0126039c1818129024a100c73b85bb1b7111ee838847aa1af14d486ac61b0386402a866c539071e155a850c0d3025542564dc8945093226727f0c55d0ab214e41c9447ba19a11ec428c6390bc111ee850885109ce14dc2ab8559071e06847f09081003a11ec84a50d3856607242ac90d18bfe17dc15b50cf8376063a866c2652142214429b85570ab20e3c02381a11fc22d341f484e7210242ac02e847b1dee03a40a38120a15b126c49050a190a242b2695c535038634ac85050cb82a60ce2851c64b0bc1428630d858090a314dc2ab8559034221441c78857a02e428a428c0470c0e14dc73585ab1b7209042dd885710a20c2c7a8812720f7039402e485189ba41fc2d58f5110a213f4850805c90a318dc2f08d0d01ca0484042890b211a41ea410c8511041428e2738c6f2146007283dc90b20f6426a7aacf5511ed43260a28120a18f00740739018a18b024c19b50c3828a377a860c27d1c2941fe185907ea17f21042c88812a17b0e8c4dc50a7871e117424150a58b72169a7f0cb4d214e42940c186ba9cb331fc7f04bb38c7204aa5bccbb31cb22de285dcaaf0a1e2a22281c5031d5242e60a982fea16f17e48054ef781d23bda85ac2350476169a856d0ad1b2142ce11a81f6a16331744e34acb80462b2a857c27f054942b629b8e6b169942ae1b2801c8d77016c0fb45b58b6a1af435d50a980da02aa853c5370b4e16ac2dd90a586e60fb283dd07b12e521a61b883ec90a321a425488509fa710bc1da4f55919e0c744464b4d8a6e36e42d581832121267e5a683411ea926067e9899f1301428e840809b0616039c04180c10249215e2dc8db890a3214442a84a510ad4286072833102ce02cc0aa509f8c364224301509d98e2216284dc477133942661b1908ea12f242c312407d857201f4301509581d221fa849c5590bfe0a8a848c5ab0b7a07da04cc0990039423e14082830039423680e8624a1130a1c844508b8faa1fb425187e0a1130a2400e5087848a071a842c2b9056a08fc0a78338a107038c0498167024142062738c6f003a026c23f507f89c6370a83ec12b0252059c07e507b928a0dec4ce50798082390a83bc09f055121ae30082b49043208443549a782e2149a4c3c987134e126449650758c3a180a4b8c943087225c2839c4e31ead01de03b80790c05103e274840ea0e314dc7894f1b887241ca77bc463099d35467f686229a9f0c5c29b81ef0b4e) (q (ReplayFast.packedGroup 6 0x1de25a8cb5516a2172c5b74b558b9e17245aa4687845e08ac5c542e981b236f20bfcd2705d235d4343817ea347468c26951d380fe03ea8e8cc9d201217fc2d251cf812e007289dc12f2275465e03391969b070f846c150b78bfa42da6c0c41d1b010f6e1f883da93cb17cc4f24d4b882e352a827c4e5209d44ae16b912a9d37121c74d51038202440a6d1c4d91b4529fe0188a7e998f0524663499f82ae267a281c42b0a05431e18590c680fb0a2403e5039883640e28e6c6170af937f62588dfca16f118485b46898d1242a28b9cc9d08193bc62d285ab08623bc289dc05f22e535d609b913a8d4305ac1a741b38d0a1a840d98d74869b0d94201839486930d241a686409dbb17e476e49e58bee17fc4f24fc78c923f1a8e5c49b194139ee31085e31cf512f62298c5d1c0212f273ec4b31cf947261bf8ca0a38f0c5c6ec51c58c8a18b26cdc4b11b3540ce0429032a387327420451c1896a0b8c31951bf829603e2695cd2b1ce146f68d78c6505f904260458108a377271406d87bc85870b0c88a51b98076082276bc63f0c6e0b6476b51b78b5616948dac2410b8911ee23d85e0a367139423e46ab806a1aaa8d8c28f1ad546be12181c6a35b10f42eb507380460e14839803ea2b345642a851ab86fe11da8d4c9451262127c49051a78aea16aa488c5950b262512481c90312220df44a551a58262058279cc6431e71468e07a80fb029a13328cfc03903fa2de26dacd6b0765014e00b801b1b6a0e5a028c4ab0dce1bac36486950752014c0288160a33b0c744694ccf9a62333c6924ad7806e2b5a8cdc2d709be028c23f80dd8c02117422f80dca26b01d407b4ed79df60a92162c2c5196d27966b583b693b3182c84786028dff1bfc76b89e50b2e16444ec49e59dae277c2a38ed713c9442e00d81f704823b1286fcda50ab543260f78309043531f63248c7c9e7b117486a4ec781660a1479e4e8b8b7243d26a4c5bd1a9136261868d889c630c5c0924e29862606946a14e27894e189a710c7f90fda10f43ee4e1d8856389a6d4c4ef136d357e2fc8601056d34166dc91350b49332e2178a769933182c86f4bb38cf2024253ec2731efe364253dc5970aa929de0a9850494e707bc2d54a6d87ca16aa534c6370811299e1238e28836b01940da4021820e0082352c06d055a1a920dcc2ad0df21a1c0dc435586220d52532c6371765298e0a590c89267019c6af42bf861a0afa37fc9331c4224d44a046bd8b8a10b42d546a787be35f20dac2270cd9002e3538a7714d2298c111919f14f61af45328131001629cc20b83c50dfd002e35e8a65026229ec8cf919d14da002c0eb8a7d036a299a32cc42d0cb129e620b83bd1a0929d6264850694e310ac64c40ad8e9e02b2534cda914d115e62b985790c05196611d805c836b088c35e8a6500ca10c4098802d036a157c1da8ddb1a7a0d6c1b18a7514f229c47188e1d0d7e3b1c53d41b5844601940bd81b50d3e332c32c910b14f2106474580372335442e2188c9d1a6a0ecc53a8a7106b6442c53d4de3845a0782662c34119891b3e36783a894c7378c5314d4b877a352a8d0c53d0b4215f28cfc0650d7a2992799c4df090502de0a780b687b710541af83da9b5307445364a6b8b9a3cca360ccd7003906ce00781b28b37166c1d546bd81a229b2353ca6b03b229b22dbc0690b9e11322cdc6c10b35002e2e5856504461a9c00585b703691a9e111802d1b5116de35386bd0b6d467620a919b993a29d26f1c0c314d92d2e0508de295a3143c5a54a8995122b42464c8f511920c744444887910e23c418e88c68fbf1f7c3f75189861246223c3c8db0f0e022c403519989d210224edced313b5465e20b8511078611328cac06d0d69464e1f891190dba464636b83daa2330fc488c4a598a1212da516c14b010528a651485650ad22962514ca2d0ac628a2057c0af010533e667c8448a31f0d941cb4edb81e23b6a888c5b92221463666c86cf231700441d45189800a052c17e518782da149a8c2c60305ea16aa8c1c37d1c15460603f80f4916b21b445a831d11b922ee45d8875063a23828bfc6431dcd341e0818d7699ab42d42de85da81bb4114153407180e2198c32f86650d0a1a2c34b8cd51a0e03728bec3cb188145ee25a84fc880310042619136a2f3006c1cb45498a9217ba8bbcf7f0b05394e31c862c95af10747294a87950e2b5a8bac1d70ab13b7e2fd8edea2e7040c0b051718c36070c2c085ff056945be1828300a2db18e4783428f803600641474f6b838609a47b5512b834a41da6c1c01908c2360c89584cca2d70c241058239060645a60a5805ca2cf0c2480c81eb1311406600e80f32031459629b801903de0a346c98d3b000a10b407983eca2c707bc1848045043509e618981a50429021e13c8087052d458612385a6a2bf10b4691515d8c6a178264cc4c9193106060bd81810529456e2018044a2b317ac14a515781d63e5a8aac1ef1c0d454e36486be975f018c88283f3175d20e630386050c1620e404587b2a2a305d4820514f8c0a1824485481f8c161814304881f0c0e422c0ca8f1593223c544e6514d8c0e182466d514b8c0e18143048991133216544895149832233a2404c8090c0a26e2404c4950c7618d430286090c164524253890b1012022c830878ea29318244be447b88f6176287ec02721f9) (ReplayFast.packedGroup 6 0x448407983e505f2469a69fc1ef1fd229ca671ce451241338685a826e98630f9453685a90a7a34fa611c4330a0924de1858ea49227244c82b89369277118c886801c920315d430146f792761bdc4804ba5812a416258ec19f208a150c3774b1181ce3b22587c38b23650eee30d83ba961b19347234b058c9a0c446714ac189d6190255fc6011db122fe26b8dc2917b13646e548b7882e0ea2455c4b907d922a63008482914f06a46c848a198622e942b48c22913f0c5c10a489da40a2c4244dc3170082087244cc09f1d31225e87c8b04814b029418a8d61112b180415248938962379242ed1231619214e2478b1c9093481458747cb860e31f23e4c1f506051dd60f78dbf060217fc14281531992364a170cde91b120a0c822877510920b843bec77d0b26166449c477d93c2165c4a142e18eea0b743be84b3096237a4300904f1092252445482e110a61f242ca896f06fa1f2a429c92f0b2a274a424c77d05ba0c340698dac8f9712cc21c87fb1c161efa170c2e105ba25243be84b31bd2180482788a9096221223bac2dd129237a4300904f11521df425984b105c21dd43e58849939a259c4d787f3126e1ecc7fb83770906136487589be8f971df42598d891bd2180482781910f9233844b947c98efa12cc4a2477585ba25246f48601209e22a43be84b1061a32dc3e4860f0c224054438885310ba1f143ba843923051f267f5877d814637a4300848105aa32ac14192170c1242ac4a485ff0bf61dee30085bf8b4a16ac1208e34867b016c19e449f848e0cf2170cdfd1bd217ec17086010146362416a8cab0ef6127c6b08ebb129206a402585bf118a228445687810f9a0df421c803b157d16fe0518d8903520b544a48de90c02127c24184d90902125475d8d610ef632ac18681910b7e1f24424877d113622542c984ef113e14540ab90408efb165c21c877d116e1f2c6318e0b09de3802424c8930b2e22aa3e4ccab032218040518ebb090212540d487c90c02120424a8eed112916fe44b88bd0b2e16fa3e4c5bf1dda22da2dfceed0f92229a24fc2d5014625243bd8de90506485c24f801d01460ddc6f4860105aa32ac827838f115622a43e5889b0872382c3be449f81460ddc3bd82d5195637a42fd82e10506180490b849f0f9a0074450904f115222b47fb8780893f028c6c482d5195622642df849f112916fe16a8cab01460c346c48cb71bd2226484c81911092184481d8621113e16248208fbf113a1b442df8a6691530c3405184e702de011c095489986ee064453d477b85aa32ac0518de90bf60b846c481910506485c460877b113200741c788bf0b2e0ddc2aa477b85aa32ac6f4860101460a0c6c485fb05c2230444c801d209e22a40c8877b1b9e22fc3e4c37d14f51dee16a8cab014637a430085fb05c2230444c82831ac21dec00e904f11521f24025803b1582433445f4ac18b2e0df45605217850237a273ec6191cf94856273848497ab17242e78bd4a427359c02252118c720492465c8cb0b2a22822b9c3b3085215dc2b985a480ab106c02a520f896e47464858c0896e72dcc2888c5698eb31d44e945798af2417a549c1fb152515e68a68363039a48340de8c6f23a215e2906c583072d45f61e0917ca31b30fc62383bd18a52d3e6228c51078a3162367c069169d00368c6800d0d9d21a6263842b10d12d3e0338b4ea41710941d64a9180c6019c548520998de120a903c38107fd4816902848f09123072902cc1f091630aa66ec02f084a3372901c0f901050dc61b882c28ddf180c231c4630ddd48060b884e31c611bbe230801c86e30dc43774259868209628ffc41b0b9a1132292c52f028e14928c0c53723aa46da639c40700892c8e539842d1b252be663989d3136a125c4cc4adb93aa27ac4228adb13351ace1568255044a06cc3594af58a8a07b42d34af195e204dc098813d16452bc6578812f02722be2578caf515e1398e63285a692c70c240f7821892930c4c731487b82960bdc8c0486f920225241bf896290ab215443d83a310dd1de63bc8782a3fb13bc4904d558c1235528f9d1f316da142c5b851f38a1a2dc2764c0930241315648189648577303c15d8b9c831b036462a80c7017e063411f824723e647f42fe8ec8a3fb036462a818d047e45828fdc82d0936209a8f9c54307d616b2764c5ff0a8a47ea0c6c0bf018e03440a291f302ee063402e83e9067a47f426a84330b5216942ff85f70a86020c76482b8a3fb0fa42fe846308c23b742d58ec9831200720c6cf9700ba0634300846308c23b248fbc1f5003906361f484d5086616942d485ff031a150c8fd51f3828a01741f491f298ab036426e91f723f2299c62a84cf0bfa169a62ac0d923ee13748fc8c54a3f7020c00e4a6b883629aa62ac171028a14125e7cc550b962f3a8fcc3e909a2134c64d85fd0b5947de26e8e7707d213442698c9b23eb17f42d251f389ae13e426851f1806a08843364aa5806a00c455251ef89c2479a8f6c1ef21f547ae2438489161947a62fd85ff0af9479e021840ca3cb10b474850cf83da151486751e389623d6c76c51e185120cda8efc31b195947760a680f8a3b716e42ec4e7b8b2e39ea8ecc7af094a1e828ebc42d07d947562e18d7c8487357c1218edc9b7b1bfc6044b6f833a00723bcc7790f110426084899c96ab0c746934779863a)))) (q (q (ReplayFast.packedGroup 6 0x2b261f883f7159106ae18981ab1b9e3a041515241a03a188a6f0c37707fd371e2588de092ef0b5c6e342e99e6a0ba4787490d92ee2432740c38d211d38160b88e051b3612c47409214a47f38cc8559078a2470364891523d80ce404a913c3b706da11f25d2c27f174902be14680aea3ff187c7d6417f8c3e05fa8cfc06923fd35360338d4c85c30c341704d3f861234fa6c1c4db1b0514e629c9226a09f117482746a5805a1a928c9c4152325267e276899e95af00bc56b4a6b844e29aa038c13900e113d609d84f4a11709248cf4933826a24ca6a6c4171a991f7e3ef908a9ea32fb45fb83bd18050b861698f5105c148ee1ba85f90b0148e666b8398a46f0dfc42d48a586fe0df4452479b8c3e1e6a87cd0f9246b1284253897ca4671804827908ea463415482282a8a45f0b5c90dd08f24352f567b38622962305bc5884bcf97aa2f3a916c0a109ce38c290fc4ed1c9d486e88a801720b13dd631c821490fb3dd443e4ba585ae0c1c5d28e98a40709448dc42f1861e099c17851bb8bf215046374f37829633226b4c5891191245e79b84a5122d135607884d491b303c446c84d10c0242e246cc0f109a51ffe46c831d115d13ee27d8d1281331ffc0cf80988fff423c6b44099862a026484782a48ffb1ffc65d87fc8f8b32ec3e2516d910232ec43a50d786f621ba869c19106ee1572810c6b110253f268dd88cc9eeb32ec4394f5183524472076cfc9138102be07680ae82eb12c40ba4f0989ae468a4bbc4a1094e25da6cac5970b3227824b2c37b12c931d6766857c925b08ec0ed491da2da3dd23c7cf5102551df629a8ea306c6402a2c6cd130bc1074e1c78c74838b074c2cc858d038a1df43c7838f21ae24fa3c7c77d03a616342cc902083a7074c3be81c5219a3f946378d950b2224743c7892c9b2b074c3be81c5219a3f9463a89e69237472c41441c5838a3c242c6877d217e265a0e2cf09038a3fb42cc858d1b2a246a85fcd5b0a6e186c0e18ea306c64352654c4e319513c260e9899b03a6367c4db4ca98c9a32a276cc463099936760d48d429a573f9400e4cc198de1e3a63ac53524051e6e2548c748f1f473c7a941d38efa3c240e990cd1fca31bc86b8fed239e367476c41d39e121924783877d1e12187c1328d2b03a633040c8921b21a61e3c85f8f1d122a16444cb478f8c3e1e3c2c884a70f35434e3be8d2b243d33066c8877c84db192466041d39fca19243038f4f0bc213848f7826d085a48a46c88dc31a9206a40e98319016a466c8694d2b8c3639c429a81c31a560e34805432d81660cc415942c985920cb405982b29e6f3cdc4c5521b9fca0b0413e81a90a021564153853920aa0e4a784c77d1fca187c13282cd1f7a486c8668c6f239e422400e80b101063c2424a922c9e133c2406b522d838a487a90dc61f243548ae0a58cdea283011410c4de1872237848a05229803a3694913c38d0aad486e0e2890b243d1bce27789d08a7743341c886f30aae14ec8e741c58efa39c42c1921b0a6a186c91390cd2016071490152278c360e4c1b181cd1d45486e90d877ca44b01640bb521b9ce214d41c690d48efb48943be921aa44b1df490c49c98b2e2722911c2691d81135623184d4a44309a40f78e68a43f3fb43125049860a0c9c8244fcd86223f3290ed219243724e42c889dca43316242cb893ea42f44042d45205a34601d426952038c1231bc84f519b865e0cc402e4d5d856a0ae41978d5ca2a30d8c804511189ca31bc23f847d0716473a86ec505029a134a7e3cd41081111ee3248fc708f646a2856c82d197620d23bec77d213b070c30d9110a12f054c02e4f4780ea03ea473c285064e3d1c7cb4831906232ec41448df91ce32ec46f5055813a0072488c9e10b32187c4884ee985124372768d055139d380619382c71dd136861848ed094d30f8c5344c71887a382a178c2dd1c910abe0bf894482eb05d48d4417f90b244340bf88a312720abc170881304d63e8c3eb42af8c22425c48a8939215a0abc18d826d02ea3682157c27b0c220abc31081af0b1224fc136817522a20b741a781db05e22b720bfc17f109a427442c88a30f2a234c6388cad126131c6469879518e212541a28d272336040471e8812921b380448651a98c9246a284ed0f9213946a6270852e82ff05fc88d910ca33b0fac2d2417fa21a21640bf8925235231c28c1c3171f2505fe42c88a3127224540bf88d2a25b0c5c02084e9024d05fe676817e924b1924492512382ae38c2724c64d1c9144364a28fad92223eb287cd0ad1229244649c891112851e3e3c7878ca1d317042e1805c911f1bfc5f0484da132223c42650af9ece1892447d099233a223a84cc8a3063a2162830c0d905dd403e30490e89fef115406d84c09fd702c49014fe98962466a7dfc377010a403a170c0a305c13eb68968622925b32ec496425f81ca097a495c4ef0a2d1bde37b892a84370c5c10d4f3d8bfa3cf2492c4e70962418247ec8fd12491e3e3c9849b0f1d1f2e30587ca9dfb09fc16b8dea9ddb1ac471e8191010a3b2644d8fad1c09391e2ba8d929973022c65c4e459ae6134271ac0d903ba36326f3c31109d2379a6d3c19522b1086e020821a8563369c311417f84f60c7430890af1b3e05fc1584e01893624626f4c0390241372e48586208eeb0c243ba4dad8bfe0a1477e85a69b13) (q (ReplayFast.packedGroup 6 0x8fc186844105c139ee0cf832b1576325e2a19114957716ac92185a493930abc443859712161e6e81d90690c41040e08182a3050217fc2fd8601055202540b5879b0ab2272455d4b8586f60dfc4b34abb80ee3d541578095066a34143dd90ab13c625344858c14929b0df41bf894c939301dc2ac82af066a341471587bb162e1ae4855901d15762da441084a9139239025b4cc1d0c420f0460a4abb855e242c4de479b82060a8c14085ff0bf618041548095010a05ac305879b15d601dc1578f55066a1eec1cd804b13c6274c5c28c25156e304c2a687df0402175c481479b8c161eec5758b17055e1794175c8210f361664720410385460aa40428495019617fc2fd82710c0242bc3dd80771eaa0cd402582eb162e257427e8abb16d2040c3df4b178c1616fc1f5922e918305ac25b42eb85d623043c08f0f11212bae2ae90ab0b7d26f611f88868f77182c19585be8bcb08fc4de8b170bca264a11fc5971cf63c8c4a7416b80ee0cd4051911d054a067c30085fb050605ac11f8f552462413c64b804b23a6257427e8b4515d62aec08287be847f12cc23f86370c5d06ae08287ba82d7028c15282830bfe180488e81a9033e01dc19a861f2126474c0b58495055e13f46ca8d05047e48c40d583e70c6e03142c680d302a905ae15285ff0bf61804305816b047e16fa890c4951b29424e64b92309b2b3d9c6ca8620979706a48494bbb97762f2c0fe8abc9ad3221c6b48f54a12315d42dc90749efb09a47be508f9a92127a820d0151806409e1de8c18a02b0f141e08c129cdf221c42dc8c91c7e14cc2a78e6f06fe229442d831d11a92afe55f82a49ef716ac8ea81f69e3715442ca89030aa53c264438e3f0aa9396e02d826e9cb30df442f4e4984fe277e847910b13bd38fe464858b110d0ed61da8e951bb6016c90b4e2b95ba2c942dc8e589aab2f845ec83c517b929a61c58a691aa933b64a28939127e33b442c4d05a122169267fd0ab2122341264bc01909b22be61f591a28d77015c13740f781ee377a2d6c3b90d7616b24b4c5551bee0e044b449df8bfe2eac847496f95f226644ef8f7b12dd31562aa89e298a31fec4b98f950f7d31064df8593136233fc4e040ed81da26fa61fc1f70d7930f61f58f0897a304fc59e4bab87c616aa58cc42b0b512c1681384ce9593125485749bd931e38e44de496589fa0552076c965130a161c0764985938613bc4d9496593a2161c4e7495d93ae271c27789b8918b0e04483430d92ca263a170c98506f62572169c7f30b2a1fe215fcb0317ba0ab45cb40b780320e5a03bcc9705a601dc05b8b0503aa41da05bc07705c2027c1698077061a0afc15482a503aa0a0c0b7834f016e035a170c2e1096d22564a08905087a24ba3bdc4e709d20e6a03bc2e100ed1a8671185aa847f0d9411f45ad993a16b213ccc9d1c4a36e2131cc6f236508fe84788c483572254241416b912a120203bc30d0c160b4c0b586b71cb6061c15486010bf617fc1418281018e01dc8208c97019e06ac11f85bf193a0d942ae82af0dfe46344858e4904c642cc2bb423f85a60c340b582a90c16396c2ff85fb019e325c35b8187018e4104140807704f232741b283e707d61574157833d069e392453b890b047d0cf60e78ede84f306ac169816b0c16396c2ff85fb030e1dea0d5c2d3061a05ac154860b1cb617fc2fd80cf192e1adc0c380c720820a0403b80bb0506180413382f104f23ca41a78359121638ac0228637224206ac195833d055e10241b18b4f137e1a842cd84410b32275a350cc53163231042ca8599091e26ba2cdc9bf0882275c80a8620847f2d3c4df918d0b2a16644f1416b834a010c0cf81a9039a0754169830d192e39240b584b7121608fc62a839b0d423274917835b07d636a427e8bd118a230f45d58c59188a173c2b484171206166a350cc970d421bfc6298c3f1592241a350c2d3061a1a849174c55861a075416981a5033e06a4195840b081a0e5c31b83570a8638fc92882bf1d32339a195c3e3245d08fe18681d505a6392464b890b096e05ac0d4832b0dfe2b3411f839b18a630fc1fb83bd188e38945e78c54847f05ac0d48c9706561bfc18681d505a6392448584b7034a067c78d839706ca00642a1840d249618dc1ab823f03ee38fc74c4f1b98a630fc20583bd193a311a195c30d03aa0b4c7248c97121612dc0d2819f03520734917832b07361a8464e8f1a8d4314f491d83b124a21a8477852518652329c2d5432b8a7a0f8c76291d50b5643a40fb832b0d41493e92785650ad22fe2927cb930ac62e7a926c55d215634ea925d0ab0b55492664e85aaa48b327492245ad9c4a16b2923c375248b38942d24f1b97fe2fcc1de8be893a7317c4b789991e36274a91bc3eb09d51af635e85a690bf48dc42f5243848207da68fc6bd093d15de24f8d1f0d79127e2ba85a685ab15dc712416b85aa192c18681d51c7e0d641a88cb71d3205ac24f85dca3fb2ddc54b81ff171540a67128374992f0b541868c971c9a033c2fd8df299e3186c6784da9924e47f44984bd3922a24e44839029124d2f3e5e78c5b17a617346294a83891e2fe24dfcda913a9231682a82a4910b1ecc4628885150626fa6d4cda91389339e02d8ce6867b054c19e8a769c7f031c71f4f2386fe3a06791854e85b7185c16d4e05814238126e7c5e50c41) (ReplayFast.packedGroup 6 0x33b448585e38bc64632251c54308e611dc71c844f06ea0fac47e42a58c3a35aa0d2c187174a16e47cf836b164903b6014818703222e9474c9025195603b40d282a506de4912152c39b010a033c31885f90bee0dd41e98621094624e415285eb1ab21bda2f5d03712060e046fd858712a50a961528554894717ac8c684a3093215c44a89143130d18861cd89151ea217ae61985e3a2fa30e41e28c348ae30f241df8c428aa3125423b847308a223ec1c08918854b25a477f838110dd069601480ed1956061c0c890250dfe443425b8dbd10422d947208f1481db00a474c81a500522e9429f9025030e32ac13f860b073603b423081cd054a327419ec5710b490a9629f83eb247503b60148cab00ee193c3058ac0805303b46f585ff1e2603b46f585fb005218c406789488357221c45a884d119238fc1bf8e6c834b033c64a402980ee03b40d2911d129202146f58029245e0abc2348ec50bfe2eac1958077066a37ac15781a5245e44742ff86010aa2336c6aa402981da06947be807701da069488e8949010a0abc234839b035614246f58281066a48bc1528f4700523d1c19e8085055e11a41cd8335110a25345eb402983f21bfc5c48b471832011406380bb00522af45b58af11a0d0cf619e8d7d06d61b4219ec045010a0abc234839b0a1207e419a90e9025a05b40679235182a2ae45c38b4316ce00a46bb41ab81da25246f5828103561f3c7a3833d245e252403b83351d8a352406380bb12c9166e25b890b09fa2574615433d80ee03b40d2911d129202140d582af08d237ac3278c99245e0a043e785ff0c020cd41958bab1d8a154466d8407043a0cf470186ff185e30a4485859a8aa30dd42058c790416076a234c887116a216c8d5423f929a2e144c841ab81da06947be80ed245e069488e8deb0bfe01dc3278c9909d60fac2d585a5129218040d2833507360abc1ba8c79019e02ec48588970356221c43c8883088230920d5c33503562e1c60a854d185906ae4de8f5481db03b46ff8bcb035603b43058c7d01da11a411f87bb055e278c4c984a7211908fe03b82af01da1eec1cd846900960cd40b585e3032208fc2cb858b129a15422f1c7bb0c160a8c30085fb0bfe16fc1e982af0bc6165c2c5894d12d61fd41fe87b68bc705ac157839b066a49044a68e6d0aa32acc4b587f500761eda234c0ed03560aa62dc8f4e8357040c30581ab03520aa415180950c0217ec2ff828115d506ae0768dff055e06ac07687bb132611a47f789e288d3126425389ae854b48bc2318019187908fe2aa85511bee178c2f58ed30c4227242348381047e37e47698e4110c108fe4b68ed30c2a21920d5c77701da18cc07687bb03561bfc157823f03220a9242dcf55094e22d211fc077055e06ac37f80ed0f760e6c3bb833505520a8c04285ff047e23040b58c190792300a3bbc9d30eed1eee258885c835703b442d885d192a182c157839b168a067c0d588af245d0a962aa8b651cb108fe30085fb162d06ae0c8807700960cd411f8a6f0f760a948e98abf094e415c2aa8ab315d22d042ca81aa8f77064478d85e9047e02143dd84a720ae11d23ddc86d0f762d962aa8e4112992d1603b885b192a0abc076885d0a7a0aa415180850c0217ec58b88c1157e129c82b8fcf08e92afe4368abf0f77165c3dd4abf9c822672537cf550b2e129c4e4ce4110d923061cd82af066a17947aa894d182921760518abe90b714f43bbc0ed096a0abc25884950eee064411fc23f1e3625342f4855508e21eee2ca89988eef03b425a82af0962125415482a3010a18042fd8b170bca253484d42e19c4a17620b5ce6f109903b607681039cf60a8c30085fb0bfe1eea076d21b02061ddc64a885b1ac605ac1cd801b0032150c2d688c110ba0644081917f192a358c0b5839b00ee0cd427e80fb01da24e43188f770bf630cc6f98c2f1832031c8f982e081db13f419a89c901da2d1460b8fc90b0e3b524e4c5551bee3b52460c1030eee0a8c2fd86308eef486c081885b1ac605ac1cd80770c16006c00c854316d2012c46089c90b5a1ddc42ec3eb08c20dd23bbc191066a03ec5b28939019e034c06281cd14de410442e877696cb0cd424a8b65205a033c0698a6f0f712d964a189311b52393c483485b82d6040c6b18077109a221c5b28c9510b52d965b288c1033e44525b2c10302d6182c4608b6516d3150c00d86431a0a48dc3204b65832201dc6b18887109a272446485331e3527262a1860b0c2e27240e685809393150c64e836d0b7d230606782a8915f150c1f584630fbe18742df47df8a7a0fac7bd47cf9b064452081c8c10206067c45787cf00ee3d540b588c10206067c19a89c9192e1f7a4e4c9c913a717fc06782a493931f3c03b816b020606a4025839b118238ac7aa82af033e064419a8d05245e00641f580fb13c625348168ab30f6e034c5b247cf9182040c0cf87cf115f0cac64b8d048f9f230403b8e2b203a040c0d482af02d60cd41cd89c90f9e1f7c2a183b512162da23efc04b03520e6c71582af033e34146ed81d50bba16847bb87df18662eea3e7c8c11c56439a3c1c783115e00ec3e749c9a03a0abc71f8dca918301dc4e48f55020606a4157816b066a39ec1cd88c113a63094609894d1e29272603b810303520abc0c8816b066a272473d88c105d70e6c1758c15184a))) (q (q (ReplayFast.packedGroup 6 0xa840cf8c6f1ea503de04c80f7005218e425a8c8e837b358c1898307014606f207bc0f702073644081802906260c1c0dec39b0dee0e5a081c09f037a028c15340f781ee027c0148313060e01dc28086ff037a0a9c08183b5003614fa0dec02906260c1c03b85ff050230fc85a87771cc6076a081c335010a11a460c8c21077e033c61640f7805218fc05188a9054d03d606e8482813f02642f1807700520c1c19a83130a7a229c15780f70206064407a8c9d02d6027c31083970f25027e157819102d6327419a809e82d7221c7aa885b0b2e1e6a081c0290626040c1538e4900520c1c1898103054e0a0445380f700ee02642f182af066a0e6c3bc816b0a7a31fc2d38e190f2505ae3058307062614f430085fb0b7e32742c04103914e03dc01483070a7a0c4c18a863f020618841cb81aa820701dc01483070132178c45382af01ee0214234833507362f5c18380770626178c45382af010a025414f853d047e040c0de818f03ba05ac1868599121a3da20b5c37d114a0dfc42f8c6711a9040e00e87df020624342f2410386fa0dfc4a740f79fd2026207ac53d23aa1a8204cc103005203d414e81a9033e0c4c18380770c1605ac04c80f71a8208361cb85f70c4103de0c880f71272250c77f893e81ef064407b853f066a1e4a07bc84d110e22d41bf8f08813300a418380f5033e040c0b5863f03520a840c8807718de482423f837701ee12cc04c40f7896603da0b5c1a9033e01dc1838335062618e416d853d055e2aec1f2816b12161de46ca859a82d713f464e8077060e06a4157863f033e0a840c88335241231bc1bb847f02d60834890895c841b309c60f83c5185d05ae4438a7b1ea9040e014831301ea06a40cf82a1032201dc18383350c7e18e410682eb241205ac29f8793020624e448a8c8f092a2314207453f876a150c2d642eb872a449c85585430a7d08360d4819f054201dc18383350c7e18e416d853d055e1f3c1759209224e42ac2d591d5041903d62a882a7005203d41898e488ef33d54443885b193d1546051802901ea0c1c1898315012a15d402185510c4200747f283968aa318fc20841ab8086104207ac0290f6e18e407a8efb054d03d601487b71ac618e404280a301ea24542a88c8e81eb1edc6b180a3073601dc0148307062a0c4c31c82db01ea0cd404a81ab00360edc06782839eee0a0c60983c318210a0e1df83c9183506ae3db8d6301460e6c014831500ee0c1c189863905b603d419a85750b5a1e4a07ac779109a22ec46483a303560a9c2ff8281050616b461f8057191a012407a8a868357028c0d547b78f6e0a9c14182810bfe17ec300807700520c1c19a83130c7e182c2df8d91055e1f3c17590ab09050bae48584b705d51f3e1578f5511763d9c250884d1ff6221a3ddc89518be27aa3dbcd91010a01dc0148307066a0abc051890b096e11a4175c39b05d608fc60a4103855e027e1cd879281330cd44474029813209fc6f6802881330264014912b013e05c408180471af51dde07e908703b517ae1f191988bc7191416d40998052226404c40ed92060c32052c05b1ec90266014809901da3b14052436f8a6615ba052c0a506de00a42f580ed0b49128e2b285631741029607685430b4a1ddc01480a5092a178c31840a581da150c3bb8f3b00520d9405283eb2256140403b8019066a011c0b587930946021476b907c8f271e4c80a8c110796306a3c9cc21204e30a2251c4a312291dde01483650a02029415784b7054903b60148099005244ac30580ed0bd60dbc1b68ded0bf616fa2f5c36b0131103e23b8e7508e103b62f580ed0052103c04c801b00320da491f8aba881f103c04c86f78a8618868858baa8bd703b401483e30131178e2fd8dee8ae3230c475831d110114fe8db805b187d03b607680291bda17fc2fd86012256182c2df44d5808e428219ec5431a090af629f923a81ef35a407b40fd847609ba07bc555110d03b60148ded0bf603b46599077013e44ac04c8019085a3b5c43f80f70b8a015c1f580fc81ef073476f40ed80520af404c836501da00a404c8365014a12da076c2a5055d00a60148efd067a03b45d280f706c6010c20540f780520cf407b80ed1dfa47ba07bc33d01da00a45d2801b030e4094655827f00ee03dc02b8059217213542b88ec5039a178c8bf8c950b89178e2a18e99010a006413f860b1216178c2fc837521220ddc84d8fad169e310460445e3921616046038da912ba32fc2f540f7803209fc07b84db08c2133428284331d8915c60148e99092a0cf40428ba500364094655827f217213542a185710bf20dd41bb84b70c2e178a2f5c98513a1178e23b8915132e25f44c5899313060e8c2c584ef189515c60148ba51dfa03b419e827f0086182c66b840a867b0cac07641a58b22165c4c640ed805203b40d285e30c6609fc3058ba51ad60db41b5836f067a18720d2c1a501da178c0148ba5003209fc03b860b0ae2377c5908dc28bc700a40678e988ae342e48c341a580524094655839b01da061c0c88e991dfa01dc2758dff034913ae06782a58bc630cc2b88c3b078630da0d2cfad0faa1e4c48288d124062502076c029174a4094655860b01da069465986430bf217dc30b839b0c8213ac2ec83eb2051069601480ed174a09fc30581a5054a00a407681a5204a32ac1cd8e99019e) (ReplayFast.packedGroup 6 0x8141608dc104fa02c42fe85f70aea02d47f540b1840a0b046e0809d04fa38a41758621208a02c437740b5816a28b40e5409d813a00a616b802881df091c2c240299c1e00a206ec61923890276077809d05ae00a42f28187033e3a64183860b01ba22fc04a853f0b76344c2828f2f1275037616b802901de061c0cf809d08c609fc183860b01ba03d430c8fd5163a150c079901906623eac31b8b0481eb037407a809d05ae03bc74c8085030e06a40c8827f1bd6103c5d2828103ba03ea140c3eb0a8616aa06ec2d701de061c0cf809d1d32135c5d280950a860fac49d84f9236d0276077827f05ae3a6406e80290c32061c0cf8ba5013a392c3058d6b035248e406782a50501027604e8c6f0aea3f5410240dd881e0b5c077827f1bd6061c74c830701ba07740c88c5081f703ec4b789db1dfe17a2151c1cd056503ee23a89670f663e543f940f585ae32ac077c2d7005203bc30c80fb04fa182c07a82a3012a2c72151c0290c323ebc13e8e2900ee350c15786390c7e06fc1758e7f0bfa161405e82b681eb0b5c01480ef0b5a32da077c0ef012a103c16b80291c5203ec07a82a3058606440cf855b0a7e16f47118550858703bc04a82d7005203ec03b827d0c16350c31f830c81df103c16b802901f603d41518dc10322156c0148dc1033e32dc31f827d00ee0c4c2318337016203bc2fb90d121b23ba2077c029196e18fc6e0831304fa067c231833701de18e47148d0507d21632151c27d0c1606a44bb809521be0a8c6b2423f847e244a150c6ff18a903ee07d82d7005238a416d819f05420c547d78095058606fc63f85751a3d0b0e04a861904fa182c15a8ca7058615d474385aa862b0b5c014840f1c52229c07a82db0322156c0cf80fb05420b0c19e83d3010a251411f84750ef10b6e16b802901f638a416d8faf0c320abc17580950ae90b6e16b80291c52229c07a839b01f6103c18a82db09d625122dfc90b21350c5616b802901f638a403b80950aea0bac18a826f03b503ee03b82d7005209f407d85fd0bee15d40588ee921b60cda07dc7cf05ae00a46e0819f196e18e413e8e290c16341407d8e8707da16ec2ec40fb85ae00a47148dc1033e1f3c682827d0bf203ec00c833707da016407c40fb85ae00a47148dc1033e1f3c682840f114e03d465b85ad0c7241141f3879301f6012c2df8cd503ee127c4a2823f211e1edc05985e28f6f125406987b721621e7a3e7c0f505ae00a44538cb71b8216b40c8840f0ab516b631c8faa8ab71bfc62a89db1bee278a07ac0a301e90bae0dd81bf187d03d616b80291c52229c65b8dc10c7e067c07a85ad05d50a8e2fc85fb0bee0a8c31f855b240a20cc85545e9935e26446fd89cc88eb154c2f4853308ea26523dbca8515aa002a3cdc5a70b52150c1f64793839221423bcc7b5118e26c47fb89c08ddf3b7404191bf05651a860cf86ef0d42052e14f80b11dd2420c15985f7029638343bbcd490b4d1bbe0cf81c90c5e1a8604a829e8c5f214465b45ad872a449c2d645e586623b6a2f1c0d714ce0aca2dfcd1b073216b6855833c8b3718fc6d985a123cd0a7e2ba829e861b15d418685f9240a0fac00e81bb031e07c42c280bb056516167ae90cb099d154600e83eb234d14fe2ba919d0039129625089a088d30714311440f840a0b5c20781c30c36182c29e807d04fa0ad47db814f055e41146b590e90b090abe13e82af1b81103e10283b5838a354218ac1bf216a076a189c19f08c62be4822430d8dde06ec842818e855f02ec15c42a7886646da14ec3e5033e2aec13e860b163a118c05890d11b6e44cc6184283860e29a482a40dd8606037489a420585ae00a20e3c537031e49320d2c03b0409040e17e833b01bb0bf40a58302813f016c0e3409988fe17e48284029914e01dc01483070132027c6ff82af0c7e0c5418980dd008606941cd8283066a18e408182e10f250696648918f23cd05ae24c879e813f02640148639013e32cc2fd816b03490a0649889151272338c483416b813e02640678060813f01dc01483070626026406e809f02d60a0c1578281066a182c71582db054e0a7410684b712163dda153c9df054d0a7e310801c85071de4157409f914e037403b8029060e0abc08180cf0626026404282a1013e0a7c19a860b05b60834141409f9c56364404f4281876a00a404c8103060e0c4c0b5807701ba0abc3bc839b066a0a0418643b58052037403b8099060e0cd4189808505423f841cd82af019e38ac04f830d85060b6e6ed83b500360cf2140c0dd096d06f6259806081bb037401480a3013218e491981a5834a0a9a081c02901320c1c1898e2a81bb0264051816b005218fc1898307037a34a489380dd08fe12cc715861d020617fc67f41bd814603d20d2c1d50bc105ae0d485590bfe0a9a081c60b0d8103de11f81a50b22435a04fc8b51eaa027c2528570813f22d46b48dcf1ea90266014809901ee027c6b18313060e18fc31c860b037a12d431785f90bf611fc106409f81ee00a4183809f055e06a408140f7805203dc31c8c8f013212d407bc029060e027c28082ae813f0a0401480f7053a06a40cf809f00ee0c1c18986390c1614fc106816b191e01dc014830701ee0c4c0cf809f0a7e182c0d4829d0502083404c84b502d7064419a816b0f2508366a0820d07350a0604c802901ee)) (q (ReplayFast.packedGroup 6 0x186e07385748a97044410c42878dfe152a0cec287033917ae1ef91e681df3ee47db82b31dba03bc8f445e9850a363a2f2c7d7032a204a2f1c973070226722e1c6ff18ad0e2e22e838a833b067486745ad816227a22cdc4b31929152e2d6859b0b5a37dc2a587dd06fa1f522d6c5ad1cda1fd22a5c1950a96206c7e888108b7f12cc65845ad989a39b441f459b927a0df44b5458d83863eda2c4d0e90b4d07ae0f5913c87170e2c76283e320510ce619c8d5e8b0b09a44b1456d86160c541c585ea8ab7039487445518b4a3bcc2d5454981ce0c0a153c2a70b4914fe687912e88eb0c2c24085fd08e914960738093024914061ef919889f331bc48044eb89d62f4457944eb826e04ec583425f84be258a26acec523ee169a240c3e520cd11d627483e51d563bac46c8c22881f33cc8198cea867b34a489390aa862b0cf4863417f805205fa186ca9f0ada2b12183cc210ada2e8a0bfcbd502fe151c18642a9861207bc1b8840f062905fe0bf84750b723a2c56e8f4f03ba177412482a9215a3e8c3f78f610fd10aa65ea85890b260aa472e830688eb48645ea440f85d6103a0bfcbd50b2e151c0bf42a99006200415487fc881f0a345b74371861207bc76090c905d6405c4c480a522d5040e0f78102867b07d44c4433787ca29cc69f85fd1b110cae6c78b2306510c560f790f50b86040a186c59723fd095e6c88257061a07147ff89b0861b364412b830d207e3f1449c430d9b22095c4d842ad838a2c9a12bc029055a095c4b08cbb12b1095e156830d09be095c0e283150c4e0ac47df8b26862b07147ff8816861b00a41568257038a0ac41868315164e022c311860f128d0c5640a8d9f102d0c363b78797200e2c9a17acd8f1f863b02156c02905ea095c18682ac862714f484f430d838a0ac45938377010a0c3431186270c1e1254242848109be18044d58fed0f4e477c7d3430d838a0ac41c0906c85eb095c0e28f2d0c450ab60e38257038a3e14311426d89721ae212bc25705ea00a41568593061a0c4c18a832b066e3e8c136833d22c6164c656831d11990cf665d87e484db18442c9876922c61dfc7c8863f04d90cde2c9832b0c22187c56d8dc50f390cae2c989d4862b164c43e4313838e164c46f430d8b2620c217ac2ad0b12071c12b8d9105ea0c3418a86110b1218947d1832b0b720c4c48b432b8c3e27443dc87f7195a488c6b44315838e18443128e3d092a021447a8b2507a6245c4758dcd1ee50c4e7cd826c861b095c8b643078f8a1f1a17ac02921590ab612b8e4122d9095e12b802905ea0ab42c988190b26218c3cc83071296137c834826c860f36ec4aa42ad855a0bd601482f50b2641a418384df101e09b42c9888a860f164c183899b07021ef479391cb10e50c1e411838112350bd66c882b106fa47fa136c2731fb6113c2a486b084af09b432491db0b120bd4183922304ae2222183c589038e048c47a88c919790bd60148840855b3904433426d855249020e5c53312f5071e0e38d9103963b4212bcfa30fed072e0e382050c4e07142c98fbd20d5071e0e586b71b22095c6fe81c684af072c17886b71bfa071415691fb0c4d07de2e68256839700a46fe826d1b22072c8ff85970b3220dc4c787b11e4e220a0e5cdfd1b220bc40e582ad132607dc3da42ada28a2c9c3f1808b0ed9072e01481ca84c70e4413141b3855a06ca0dec2e303790bae2a18baa85b7117458742d9804a1a9216bc35f23250b0e17a8dac80b7016c8c042c189da47ca0d9c22f0365097e0f78d3f22de3684216825e857b07bc6c9918921d21af20e3c7b5107607144c9890d038d0abe1c0837d12290a863b9803b10390a7e1139064851f0a3c74341d386223a920d5c6070a6a0e3c14f81ab03a50a7e22d909e853b42ac76c42839cae1c0c2d790ec8503016c6614205a0220814498427d89ce3f32106c0cf09a9081625089aa83ef022c59341cb900a188a0e3c08b1b9d06ee1f28eab09b629cc8db843300b239120d5c1ed15ea34ec2e083ec835322ec42683a31191067e31f821c831f05b46a4418787ca479a0a5c4d7099d03ee09f868881eb43ec6dc81f700b63a42079c3df00b902f66ed8e950b5102d63f3803b12ad028e4e687b302b623ba04ac7ad0f3e125c3d240298c1600a404a830704fe0814160861b03863edc65b8d4300e6067c360905906e235ac15e4095805201dc16b8094813b3ba463a4095840a09f430d81c31f6e33c477480b306723b34123857c805300a416c82050c3202540678630812b00a4102861905b2394c65b4029840a00a404a809d0f960c1c6a1819f174a3b142dd80a30bca118c2828db68147025404e8029060e08146a182c10f96067c65b82831216103c27e895d096e301a04ac02904fe408c0148205081e0c1c6ce8e291a86064404e832b0086102c1bb82a0805300a40518205058238a404e86a1016a027405182051c5209f46a18095053e15d40dd859b031d02d604e80a3040a0b047148dc1033e052c0e4862e816342f44a240a3813a0814714827d0c1602c405180b5012a15d4310922f0c7e08340d540b58162028c102827d058238a420780770352367428085370c7218fc1bb82eb012a071c05a80850b7d02d617580b5019e149205acdab056602e405e852e816308141608e29013a37040cf80b107ca2aec2fb829c8163) (ReplayFast.packedGroup 6 0x1b7c3e7821f00ba10cc5cf81bb054e089c1f783f317162e347168a96903b019c287877f0d22469204bc0cf012d02e61fb8b96812f025c05c890b173102e65cc80b9172220745cb83c912421fdc5c98c951a7920765cd8b9901722e4405d8afb172e12241e489208d13336c03a8688903312246998b9a812f2e5c0678b99102e031c04b80b917322e5c5a48511173a20640ea8b8d0b9e250c030892f038a05fc6ad892890332e745c88b7721be153449440b9972e033c5cc80b91726205c0638b490a220d8c5ce881903aa45445cf85c91286018449781c502fe36444944819973a2e5c5c685cf12860ecc21885dc902f0f3c5ce40b9819e2e645cb83c31242122c57d80b91692144449848158a222d22408cd3915f5203e1e38b9c900b018c67c803e90070f2c5ce480187ee41ca32ccb9f0cb22e523c2c4b91d590d3e5c68b49171e0d3c3c247fd8052029a3fcc41517291fde24587f581762bea3f9c7f3172d06ee20d81ba8fe7173c5ce47e5878a2e723efc66b0fa704c43e1c0c515f51ece32a8b288f132834320477d87ca41e2380ce35025116d607581ef0b69020e05f80828c430f7c20645d5863626222dac7751df1103e20783448adb33a40c883431a5e09240ee889e881f055c207453989de14540ab904a898b3d6c0924479981a2a0c5854245848a319435e44498efa21221dacda51e250d4626490c0865b17f42ff8082864f11e41cb42a7806a355a143c39d039e07549278b83173a1c0460741c7a3221b2a0ddc5c90891069606f8113897213f2084c01d2112418a024c305064e0b1c5868e012092381c0fa8327059601240848113218e14e437f4113821201241638327059615b490741099f2e012407391570596412408982c71c0204246a882cb1f2e412470082c7022601248ab80e70212257427e8c0a821307142ba82a7038d012670083b5064e0b1c024834f06ae06947cb814302ae0b2c82481130052036470381bb1de604246d181c792ba1eec60041bb858e0c9c024834f0226169405f90d0834b044c8aa91e680930b2c08982c70052381c0ee91551f2e0c9c12481a5038e0a1c02481bb1e8a3c640e48d9106a101265fe8049156225cc1f98c00850f45541658029038e41240898e011f2e380c27e8db9098a479c14389e2838f07540e341a582260b1c1828f97064e0b2c27681a503920acc4358f45099a368c31b8353065a03040e291d0834b38040d283b5065906ee08982c71c0241240dd432d9f2e055c276811300520364165895d1b4604220ddc4db065a06ea213c6210f8104263df8109108d0696276824902260b1c18290491c0e07748aa832705960d4c31b832d0b4a16bc8f38049038e06943fc8e210ba9069601481a5217625cc01d87711cba36443d941a58f5a06944af432d8bfa17dc26688e68227044c0e78113084e0b1c7cb832706590d4642389e31cba1fea089c42706a23e5c089864d1d520b1c8248e0703e6455419382cb069e3c841ef83e90092071c4ae8b8118022f1455882011c41109e1938d531f2e039c70381f501ca34541f3801c86a3381c0fa91551f2e0d4407390ab1ab61f1a1a8c2c7064e0d441a78427039a3c62213ce0703e63e5c7a283e91e410d461638f97064e0724196c2b3065a3d141f48d148227381c18285a1058e07cc19383531c3a0d4418282c7064e0d4c7cb82e50556044c7418a4b148e290c51e8a490b92109a1a8c327060a0b1c1a98f9706a2050c68a83e91e8a073c78c44278466109c2da8e8c8f07054c70b46b78c46183c490459f98d6188a2cdce1b1c12080a295c6171fad0dce243848f16350a86171859a830b33a4451414b86e6052c1f68d91085a07542ee414b89f617742cf8559039a13ec2ee859f06e616e42f08643030a1adc22d852b09f6178432188510bba167c13283730b4216e405e81850ab22624851814b1e26064402587c30f120a843df8cad13ad0a8680e862305422a6455b8ab5078a15a449f42a1854233a43c1478991ea1e2447b87d311a6164455e47c3909a23242b88f831ea91ade27d85dd0b3e39aa295c61d13b1061627d85dd0b3e15642ab8373030a1adc1c9418586e613ec2ee85a110a206144c485e10c86099429690f2830b13ec2ee85b90bc2190c303859f0ab2155c265861d0309068e0d1801c89f707546c84095a3b20252150c2a10f85118e24a8ca0829719242f085d91a0610b42cf85570ab23a440a584d709923c84295414b89f6052c0d084628fab2e9c2448afc830b180c0c2807f21551f3e0178037083a19b23e5c8ed0f62056c4e547c7830600a40d641bb89b606ec0c345519b7e17fc5394481861613741f284811dd623642fe855080b734ec02d8e228f8b0b746fa47b9993a417c20447b7861247b40f782eb1312405c12381028f333ed41014797a1f242523c9c0690d5e34240fc83ef008d1dfe34086c9091e108c8c58eb68efb47ac44e42af92720abc4834779a1863a72212c427084a2fd23b9c6370c591dbe31b8ad28ed3005c0d647039726108c5cd433996a22db45ba85cd16a5090e12183388ddf137c2588cc118de0e3c23e46b7834243348e78c6f23c234aa352c77d1ab51a8630c8e710a6a18140e18ea300fa1a261b18d2a8c7f1ed441d808b132518be855840c8c4b42d42bb46218fc2022c3b542bd850a363c6df832f057a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c41f78467091a2e741cc802315c22e642358097172e2e4c20b801100e22e641c9845906ca018c0118ae1003e113434986df0dba2d24366867919ca0eb445b808f249e15842b38013085a168453385ef17162e3c13a868703c912361f78b990a22142c24b8b49173638741a8821f165202fc4084471972e2e4c20b807117320e4c22c806300462b8400f803f100a198c33386cd0cf21b9404884471a9a142c24b8b4917360eb470e8b9d0b9e493c11d8b8c88b30f0c1fbcc9d17250e4e0388b99172e018c0118ae1003e2e541f9803f0cc619e404888170022008c570801f172e2e645ca83f308ce018c01f86670dca105401c84470a16125c5cd8baf17260d8c7e98393192a390c78b4071892a00441bb8b9700c6008c57080d31692031457d82a71726105c1fb8b9506ca01c4098801f1a8a404c1f78eae80e317845cb80630a12143c5cd842b1d522ca40388439087a250a038c02b00462b8400f803f08b201c410f9097171d0fde031801f07e600fc54786630d0a438c2468470854f00440698b49018a2bec0988b9700462b8469a8b9b193a143c5ca83f31a8900465cb8b9110062e5c5c88acb0cbe1b54331867907ee008c570801f00721e145cc801108ce1f0c0478651172601cc64e8921172a102c0698ead11fe1e2c2778121054e2e6a328cacb0cc61b0c366865f07ee00c4017866506ba29e41c386510feb064c77f47c380462b8403687c280232b2c331867900c6007c400801101211e1656586630cf2018c2378d25002220022f0cb9700c6008c570801f0bc22e643c28b91079211bc56588010cc600445d947858bc22e642e38b9700462b8400f8785172a0fcc20a881710091ece75a86b88f0b32742f08b990b8e2e5c031802315c2007c5c983c3082e20141f783f3172a0d943498b490f0a10041a88869226e2ca423f8365031a052c1cc4785972e2e4c20b8b990786171c5cd850b089a1b6c3bf86d9817e2bea349c41700462b8400f83c3100a0fcc5ca83ef00c614448cb86e10d2e058489d813516520d445cd4665882e19922f0c5c7172e018c0118ae1003e17845c98c9d172a0fcc20a803f0cbe199c36a86e508961a4c0698d351692143c5cd46938a1232745ca8b9717223ab425c84fd1736143c344c0d3169117862e38b9700462b8400f84170bc22e44332c3f7077a20122f0cb97082e171c0118ae1003e17845ca83f30fca20122f0c0c515f6034c5a48b970fca0d945cb84170b8e008c570801f100a20741f78b9b072a0e4c215886902963d4c53b45078c86395227dc23b048e2e345c784f780ca344223dc06d091e13dc75b44459d36407c692436995f601b475b40ab972e01cc5c98b9d078a2484055816d173610cc927857f127d05b6243848f0f862e62055cb97082e2e741e280ab06ca2e546ff850906d2171c2e485cf173e2e3411d81d500ba05b45a480671b220f1420b839b0dfe0fbc2af8447191644ba1b4c0ab06ca0da42848b971286192427d839b07de138423d8123088a103406982691a261b840218b49025a1a5c07f806702c113ee2f0811b83aa1562055c3970156250c05cc4fb024502ae1cb8b9d172e025e2e784fb171901ce0398363072e32748048db880e701cc0698073169232743e18b91172e2e541f880670a12008c57081311a8a2a5c90980ff234a1a4c36b83da80e7008c5708b91004e2e5c5cc846f079201cc57d806d01562d242938131085e333c0808b29029a025a055c07315f62e445cb8b990792008c570846f193a24245ca848907e22e6c47c851d081101ce05f8b91172e2e641e4802315c211bc0138527085e054403984e30a5e18e409280978a0e12e426486d9172901ce2938b4917222e5c5cc83c900462b84237878d00462b840838101152e2ca40228d7921fe1022011c02300e62e4c04b80cf018e149c2178d46814f2e6403cc3cd1739008e0398b930156033c0118097144e031c01480a709be11f42fc86010a4e10bc6da407381562e440678b990046025c28483bf00e6119c26f847d00f202ec57d848b22621b9c36486810efe44146ba8b9b0f662e52039c023017201cc57d40b9819e2e640558b91077e122c49040ab972e02ac5c980cf17320f0c3fb89208157033c5cc836301762bec40c8b970127205c49040238172025c0118a970cca024c5c88b9702362d2408a8b29025e142407f806702c21a5434c86e50d9a1a4424a83c90a4e1a240558b930fee352a055c0ab0d72111c1f88b948d132e5c0118a9702362d2408a8b29025e025c28480ff00ce0584349868d097244e43fa40ab883610545cf80ab172919960498b91172e008c54b811b16920454594812f012e142407f806702c21a64372869107de033c5cc85271ace0f24223841b173e02ae64d85a1171e0b9c5c54093972e024c5c9841700462a5c08d8b49012e142407f8067019e2e641e180aa81270d8c05080931a56336a093c3ef08061fe422340238f0a2e5c04b8023172219940678b990072138c07f850902ae14bc31c81270d122e4c1e1841701571fd409891a5091602ac348468981421a22011c0970046199602f87fc8173033c5cc40238fea025c01180ff0a1202e401f86650d2e46943fec171169101ce03987fc8753087c02e40ab8d921a041d4801101551e160638b48854f10bc754814d172a1e1427f41bb882e) (q (ReplayFast.packedGroup 6 0x2d240b8898a803f004c0068a97000a2e6c0048b291732008c5708045080627bc5cb8b910792142c237801f095612bc244861f00e62bec04a80bf02022d2200fc02315c201bc37486e70cee1a04692910902022bec05f8b488027003454b800517362e640118ae11726121c009804507de100c5cb8b911a96454c87e4013800a2e6c5cc8b93090e1c0c0118ae100122ca4037800d152e03fc2228b9108062e5c28584f509722e748f2924f0afe269c4d24005803e003454b802315c22e642018b9108de009c5cb83c907de00140048b2900de004c5bb804d1a4a19fc3638b9d0a9a0e22026c02315c22ddc5cc8b9108de27bc5ce855d0a9a22c406d8ca512fd004e00f800d152e004c020802315c22e642018b91172e0f2420280091652289c67b8213171a2e742e7804d02022d2470e8523191a09ac4a1404d971a003454b801f172e2e742e780130082008c5708b9908062e4423789ef00a21e745a4812304d6323470e401380462b845cc800d152e007c2018b9108de009c5cb83c907de0024594806f008603fc69280510cea19f433f8b490d521a2c32d86c71c3a0e241c2821f0a8e004c02681d50f8e2e345c58b9d00d2077c2e7834504b50136011800d152e007c2018b9115c20024594806f07de2e5c02180ff1732349401383c908de19fc363838916ee15345ce401f801a2a5c023801f1722008c5708009165201bc0068a971732011407f8d250cea01445a4811f009901460118ae117320024594806f025e333c5cb404d862e03fc434842b1652008c5138e310c8238740a3852303d22e2c1738b8f19362c143cd401f885600240068a970046289c0238401008a0c5c7188641028e148c28240058012003454b8b9900462b8400f84c709860144002846f0099014600f84c3098e00240068a9700462b84013804d9722100c023911f0ee90016172802315c20024594806f001a2a5c0268b4900a21a3c33c800501222e4407f915a800b387400f802315c20024594806f001a2a5c5cc8d2501fe010c02281e707c2405c0024051803e12e4172802315c20024594806f01c204dc36c401f85ca10ac0048b29001a2a5c5cc802315c23a4c5c8802708de01345a4801f1c39013603781011d42348200fc02315c22e640068a9708563a4c5c8846f004e3a641728009165201bc10f81f31716007c04886750d520b9c02681e3171e05e40be81f919362ddc87d81ac803f003454b80ff008a00240068a9701fe0f8c80b801e809f0a3400fcdbf008500260068a9717322e5c0048b9b085613240a6805d1d26087c5c883c9003e03fc32a80f900fe01140218d8f07de07e464d8239173e2e3420d81f6803f2e5c5cc800d152e00245cd842b09923a4c5c883c900462b842378027029a017400f8afb00da349433a867f0d521b24363910717261ae41f78385002601348ee81111692144491e404d843e0b940f981e51715007e0068a9700122e6c87f81111692045c2648cc700f610ac7498b91029a01745cb8b99003e0fbc02681f3062a326c24f404d8792008c570846f004e0d6c1b5838517261b0c36f8d4c803f003454b800917361324663807b029a011c6858e4680132e5c0068a9717320f4c0118ae10a1601340278111169204d4028806702c21a5434886990d0a1bac372910915f6052403d80091722100c22c86fb003e018c02e400980ce142c09a81610d321b9434a86eb0cf21a441e9802315c20f2469286fb000e002400f83a91265013e026800d152e2e5c5cc802315c201142018b9113de11bc1e4878c809b003454b8b971732142c20c802315c203fc02283ef08062e44013846f0792013422386df0d9a1a1436186eb1d3644241c28389095e2e4c57d835b02fe10a429683bb21123572026cb971732003454b80ff07a601142018b910792008c570802707de010c285841901b2013c026806700d22d245c680bf041633dc57d8b8b16ee12240be80fb08ae1302031c21f008e00740fc81e902f22bd45c581e120de13ea028c50d00462b841ad836506d62e445c9846f077e121c028400d80462b84006803d1691003664e8b9917262e5c1e18b931732008c5708b970022018c07f8105165202fc57d800d14e22e6c2858138801b122c20b802315c2289c28481391736132470e85230a3a477410f800d027a19041798b8e8273105c09f847a812f008c570803d820e004200fc6c90a162e54214842d17262e7c24385c9241615ac31184ac8023007c0118ae1002201b457d85e1172e2e740ea8b8d0b9e250c06283cf1731007e0118ae1002201b457d806f165205242f08b9700722ddc00f81f923fa08045c6823504de0cfc5ce802315c2031405f8b9916920f3c288894302ca17241f98658803f2e745bb802315c200440368afb001e17845cb8063003e00f4331869b0dd606640cd8089018a2e641e789430b2602fc40a84ae80230e4c64e801080e30d943d94011972e00440388b99072611640118ae1003e2e4c23883ef012e024433a867f0d161bb409c8b9b090e142c255413986ca008c5708351226e2ca425c91031d1e2d2409c818d171d025e23883ef172e2e4c20b801100e22e641c9845906ca018c23383990a8e2e742468097090e122c24d8b9b15f610ac0a8853700ba42d45c685b70b9e1b7c37a859c812f2e5c0318071072600441b28b93082e) (ReplayFast.packedGroup 6 0x1645c683431ae63afc10885d4809b025c54b804303f201ec7a2852d003a459c17282f902f233ec5c5403d812e2a5c0078b91000e2e5c2878067000a2e5420f8135007a2bec026800922a22e7c113822d171a2e2c0288ebf0b8e03fc225904d02c100265cb8b9300c60f0c0044063800a2e541b086cd172e003445b404d812e2a5c0078b91000e2e5c2878067026a13b40028b9500462b8434a86df02c2058c64980ff020209340218c7316522e34105820f00f63d1414e8e9f099900f604b8a97000e2e5c2878067026a00f45c6804d0b8e01445cf801f0d0a1a540b0816301fe3afc3438342803f008c570806d001e2e4400f800680a3087c04b8a97001e2e445138233045a2e3c5c58e2d0416101c1a4826e809b008c570806d001e2e440038b970a1e019c0028b95083e04d422586df0dc21a1434b80a91d6e058c1558b93067e0c8c69680a5171d00f60118ae100da003c5c88007172e143c0338005172a107c09a8037053e2e7c3f9844b0dbe1a1400fceb722a22e4a007c097152e001c5cb850f000a2e5420f813500462b841af83f1100600a4013837700ce111c36f86e10d861a5c1c28161011603fc909880a801b05b40034009818a2e62003c005172a001c20a8b96800f00245cc8007173600345c88d35001d00360048b9900f2001e0068b9f003e2e3c0048b9b02ae008c01e8007009a1a1c0318ef2800f00245cc8b9b000a2e540118ae10056001c0178afb17262e5c69a8b9108de0fc4028406382a2035a026cb9b001a2e7c219801f171e04cc0048b99000a2e5401b802315c219c432d8097152e013407f810100862ca40fc814d00ba08ec12a8b8c809b04cc0028b95006e19a43488d31172d00360068097152d003e4078b92801b00245cd800f001a2e5a007c00f1722007c5c7823300122e645cd8d35172600bc5cb8133000a2e5401b80670a22284c66686e501fe049c022400f80122e640028b9500462b84237800f0056001c57d804d00a20fc45cb4051800a2e541af802315c2009c1c286bf0d8a1b5433d83d9012212e407f81011e8a2ca2026c009014d003e0048b9900f200245cc801f171e003c01ec067172d003e0028b95006e04cc119835f00462b8423780270cda19ac21086790d863394348838507de0fd454b8045008e03fc0fc84f71a4a2e340078e2d1bc62e2a00fc00917322e5c5cd8c9b173e00340338511003e2e4c0028b9506c22e742e48e130d9a1b7c8cb401f99362e7c0a98005172a10bc02e821f04722e348cf85cd0dc60b5c3788b910b660d8c68e400d97320f241e18b911a6a2e4a004cb9b00122e4c00680138fca2e5a006cb9b001a00245c9802315c21f4c5cb8097152e00f400f80ff0202011459483ef029a00145ca84fd0a0a12e42198d81002614fa01ec4b10155007e04b8a97172e019c00687d3000a2e540048b9306c210740178157006e007c594814d007a10cc5cf804d171a0a1c5ce912f0d9a06ea026c2270b9a1e4a01ec067000a2e541b0841d005e00dc27f805d0972087c33586730cde333436b86d30d2e0f641d584fb087a0a1c3c98b8c803f031401180d9003e01140238e31245a1dec64383b4803f2e5c0118ae115f601b40028b95083a00bc1f78407003e00f40098c9b171e0d3c6698ebf171500f689786cb0d1a069200fc3ef01b22e5c0028b9506c200dc0119079024a0c44185801f173e004c66e821f045a44045c5401f99362e3c159884c802700145ca8361005e00dc5cf828714d62e32006c005172a00245c9841d06c22e4400f800d0dba004c1d5802f006e2e5c03391190fbe171c2af821f0b6237745cf401f972200145ca8009172610740118ae10a122e5c03383f1088e1b7437086610d2e398454b921301fe03148d28afa802700145ca80091726107436586cd0dbe00342848b9700ce0fc4223400d800a2e545cb86d702263ab2004c157004634d421783b306da00247998072801310bc1d9836d1a7a0014004800d0023437427e4009801210bc1d9836d004634d425b88bd1ac213fc022814d152e2a24153400d8c6e3952004cd3d085e0ecc0118d35000a413c03984b70c2e1dcc204400580462b840068b49000a00f454b400587ee008c570800d169201345948101025e01bc0198013003e00145cb83ef00122e44028821f00ba054c0088b8e80a30ef420b835d005e019c01386690cda342466886750d7e1b3404783870fea29e2026c01f0026053453a4013800a2e5c0048b91077a105c0068b4900ce0fbc5cd850f088e1b7c3668012803f00145cb800917220ef420b800d1692019c1f7802315c210ac1ee8b9b003e04d42878161088e03fc08086db16521dfc7a28afa800b00345a48b9700ce0014215804c800b0fdc0288005144e0114023831700c6147c28d864080c7011c0fc804501fe2e5c20b802f00a200345a4806700462b847548b291c6200cc037812f09ba13fc0a98b8f19a62e2c2d08e2d173e2e3411985cd04b101460068b49172e019c026cb9b026a143c00f816101fe011200fc3f700122e4434a86cd1736004e0b68d4a802308cc34385a1173d00360698004801300140118ae100122a5c00881070d110026201804720e20d32002c023001a2a5c00980051722100c0384005803e03fc0048b29000a2e6c09d802315c201bc5cc837708de48545cb850b199e))) (q (q (ReplayFast.packedGroup 6 0x32401980310e9e13bc5588b3d022a04444ba40c9806600dc0cc407f8966045c6d84019822e01fc3028619050a047400c80fb01923a1c09440c9806e00c40ef811d00fe059c17c81f30e7a03241858037023204446ec826f059e2f6c5ad83411781059e0198037034a03ec302807f050a18647438019022e0474094c5a308ca3f5207dc07f023a045c0648033006e039c27e80fb0bfa0b4459c8b3d0b422cfc59d8f9919c226fc2e68b3281f7039c07d401980fe04740fa82850c32181442b801909f1047603f8117059e0a141858303006e00c401a8bb51546140c0888bb9006a061c3ae411780fe0324240873d06161d7488981170e2a362c38c4117a22600c401a812880ff059c167818b02ce01fc019803700622ab459c8117022a0b1408e418b82ce186403f80c9006e00c401a81a3063606ac1678aad176a044463f8b5b056a0d040c590b3178106ae01980370349068e0198037034606961688b38834700dc01a81a31ebe0b3c5da41a3806e0b445ed41678e721cf40198b550e69047639b8ef50e4101fe064807f1d521cf438d811d006200d47d781299b321d8a08ec7390e7a0cd439a831d00660b8c59a407f80fe00cc01a82ed0e7101fe03f811d0252045c08a8166830f2b445db41678e7a1ce418e8735058a061a094c1e30e7a1ce418e873480ff03242d08c7f0b4601fc8e687611bb62ea203fc0c90252168c2d08c7f239a31fc6ed807e8253168c06485a1023a181408b81191f3219043ae8ce10252044419c87628253168c2d08f9919c231fc2868763179e18ac31491a1193a01443b0411d823a16840648167025217643b141678c861d8c094c71b1b921cf208ec033006a2cc43ae8033006a29fc59686050a1e142c58f8b2f023a00cc01a862b1655032606481a3038d03260d280c901ca059c89640c98356069418b84e903ca44b409480330062032454041e5834a06ac0f282f91cd2078c82d41e583d6039c91f81a583ca139c0d241e5834636c20f1c031006a0b4455141df859e2ab20d1c77d034506968e381a483471d7426e91c7034506ae18b81ab0c8635bc8898db0838f1d540198037006a13046d78738837715d453941ab808206963ae81a3806e00c43b183fb0e81053602085b501ca039c0f78ec1004605342ba8624831b063472f876683371d4c0198037098211543a6418d833606340d18753006e318c3a641a38eaa37c42598033006e361c63187428337063401980370ea206663a48455098106363b3818d0052191c30281991f3a074c26d819b0e121c3465187068337137426c870a83330c143238f9d214a136c0cc8f6d0e8d066639387250e52328c391407f8ec200c401a807f03362a5454d85a10ac62a8203fc761033200c401a8aa70b4201fa0cdc0310aca15a456385a11549066601b803115862a720c6c0290e72061e77a872e830b00a4396417983de34fc2a88f370b5105b622f845b08ba053400e41658b2e389a0b1cee523590576085870482a3313c56683f318a5053600d854503da051a0a4c1d70545051e2d391d70b5504ee5df8bd906822d6209cc3b720be3a5a04fc3b70772006c04f41378b0e162c4a1412f88be11740d18d90824f00a4422411f89ce145c2898157092a04ac90a80391bc10406675810119e5023e322808e821f0d9c193410589c217aa081c30b0a4903ee14490c480c7183403140f98b821a9a07ac3910355036e49c885900fb038406d82850c0e18641678fe50a6e36446ad86c1039a01f2070c945038a1ada06fc1911b21036e6c88191030902d629b8a7321561edc8b240ab9fa20df429882828153466c2f440a78612040a04bc2cf0d4102560ca8fc08127099c76040918b2e0ac2047c6470ae101fe1868ace80f302d43d24073a006043a038c64b201d01be92180f480c7184c4dc404d866e0134324847509b6061a028d24f057501361f284db066e013449b91e6809b17d4833833709b6479a01ec8f713ae056c3df40278c9e35ba011d0e921e9007e2658c76802705748788518801f022c3d5400d89d20c5c02087010435002600d81ac800f0b045b98b70800b2a345f040018002001c5a48b9700122e640028363017e2bec40c8092800b00245cc8b97000a2e540118ae11722009c1af83c907e211bc1c2800d0d7d002600386888003001c5a480bf1726001c5a48afb001200040028b951726003c0099104801f00145ca8361083a071a006c6d507b5000657d8b9707de008c570806d000a2e545c98361005e001c5a4803707e62a5c02280471d7203fc5948137001a01a45c680d30416083c5cc8b8b16ee122c000817d0cad003609b802315c201b45c98007169200145ca800d0d061a1434687cf01be087c25d8b9b028e01742198b9f044e08b45c6820b1715003609b802315c22e4c0038b492152002624580d31731001e0118ae1000e04d45cb809700ce143c54b800d07de011407f81610d2a1a140078b9300120da2007c097152e003c5c8800d07de011c1b1839521c2417a006c007172e143c2768157001a00ac57d80c51732149c40b873e801b001c5cb850f00ce00145ca841f026a00dc0118ae1007a24cc336866b199a1974348868519ca03fc08081631652007c5c9800915f60034753401f812e2a5c0078b9118e6010c5cb8005000e13b41b1804d15f6007c5cf8d2d0b9a) (ReplayFast.packedGroup 6 0x262a08fc0e1019203bc08f81e30386325424a8fab0c6e42dc469891501160ba208fc0ef005203846f88495001a3b844068033121d03be00680e10c0a03bc3238ee103a61e42077c0c901c2003449f87950386325426e80c501dd032607080ab1dc2234c01480e10192250c29580aa8193204c42c8273052a02ac40980c90f2a047c097893910b23bb42f2411f902602ac49880c90f2a04bc49c885904e60384483843d052a38f40c885e5010a0c5c7c888a3023e0abc1cd82e317cd047e18b811f09da3b2c6d4412f90b209cc8bb80aa8193216413980e11e3e0a8448a40ab927e0036064812f11a604dc006828505ea04dc0e3893901c2064477f81bc801b04dc0148813038e24e406480e1114609d47d789431dfe3cfc14b819106ee02140ef800d01560aba0efc029102603843ca8f1f122a39f42598637090904de42c812f11a603240148813026e0c5c1848795114642640808e3a826f00a44098273025e234c30a81c71272032409b89431dfe3cfc6fc8e3d03220ddc236844f010a3e4448a88a31ac23aec8b141378052204c358819124463e44451412f81c237c424a8647038e032430281df025e1e540e9900f17a504be0e389390192077c4838077102603846f88495061e3d8c3238f89122a09ac16f84df128604dc097893083bf01dc40980e1061e379c8a38795122a022c71e82cb10b1071e83880c9838e151c01480c91025071e49c80e103c61f5c0ef8faf038d078e014881283bf04dc0e541c79f4621620e2cee101c106f67d78942836b17a4142919b1b7e186c59141ab993a3bc429e89e481c306ac49c894501c205fa0d5c945006e00a442c8d910322408209fc3290a7a2c8a05ac26b1fc602d46ad40ad827e123c05641a585161f220d1cc6d108906662538198802b1a7400a40db96f2036c5498aa8833b121c42940f5889226cc07a88a0828b051482d411b85c63cc4321862d0bee046a0a5c33502962d320cdc309191a489479081770ef20cc417f41638a6e07bc7358d3a825f058c81840f589460c1a01bc1c50c4e43e401481c508d2183c41680370fd203d44d88627092a08147028e790322095c0ce911081eb11a430681c50c1e26cc313849501ea04bc6f28204806f0714234860f228a00dc4d841998952262a01bcd91032200da0c6c5d311b5006600c8656831700648ca4187803206d20c2c01905b1015600c805482db00646684167803240e20aec0190cb904e600c86b482530064717411d8032336208cc0190ca5045e00c866c802b006400a411580321bf2088c0190d5d042e0528a76800f001c42a40ab82da3582048c927021604444e381150122270408b91c1134227144dd84410156270c1d18279188502ae1718e6521c2238c63487ea812304444e3809105423b844c180ab11c502460948091023a238a048c111138e21dc72589bb0232271408580ab0122260c1bb8ffd027104a64e18111138e0b8c014882f021609cc08e88e30156260c2598129134104e678887a882530e8c5f98a8b0271047608889c71be212cc4d08f2b1305046608889c7021606f44c191c91341045608889c705c604544e085950b16271428389c2822b04444e389a10216045c4e2858f13860a8429a81151305045e4d082e3037a32cc4c185f7022b11447a54111821604440e2905c8223189c085c495094a271c1718633021504360d086ee821726ec24e89a0812302ac4c1810b10ee024473e86430219024604889c682170aac085817f138d042e0558983021604364e282a11e7e270a085c0ab037a260a055c0ab022204343218029105e065408541118222043608689c6822302ac0148faf105e1ac443b410d821a26ec0bf81c51eb10436055864902fe0714014882f228a042e78387ea815700a405589c7138a164c233882f0216451473c87eb03220ac45938381010a3b244ad40ab815600a441740ab938a249c1bf85950aaa06440ca87eb02220434055895a82233e1c3d4410d8b2a226c1248f0d1b0a26ea085c9830f5220bc04589c7055a05fa07dc0fb03fe080451740fb943607f450e40db96f2422c0ff8b7a80ff01fc5e485cf180901fe2e485cb178500d6605856917e900ce78f85ed1e4900c6042800c8033006401a8033006241c438d40338066006439a86110c46164c3af403180623724019c735003200cc3b08ebd0ebe29f407d40338ec600cc745871b01f63e8c53e875e806b11a4307874e806300c403f87628063006401a84690b8e188c2cc91ff003200d4234817f0c4616640148031019329f406d403180621caa01ac0fb0032183c30887311dea006430687610e7a380439c4033805200cc01a80c90e3a1c7c13d82ee806336440c881a700621c4a064cef50e7101fe7de873c806f07142cf4031806200d410340198032063439e4019822200dc00c80c902161c5a00cc031006a36640648029003201fc0ae883480ff01fc17180c9022204543ac810d037a45fc6598fa3131612542fb8f0b1e921d5a08ac10b022104363ac8faf0e6503268e0807e806f03243aa8033006e130422a874e819304440c6873d02161d7408687390612032403f411180321c42086cef501f700a439740c989ae3d5a03fc19b031a1cec00c870f006600c4086810b010a1d6c73387451b2e061200cc767031a470417181170eaa01fc00c811709fa)) (q (ReplayFast.packedGroup 6 0x69e0058ca88347002c761419980160d220c6c00b1b6906060058dc282ff002c8c2416b801644920b2c00b226505760058c8482a7002c6a0414b801641fa0a3c00b190104de0058e14821b002c30140af908e09d446740a1a336329a041c5e903de02a464d8b1880df054c0ea8029026e057429b8c6f034e14ec8ba8d5b219a44a48e780a1159214dc6e6847f00de051c1ab876f202e33bc04140a182ba04dc0a990cd239e069c01485371ab644a4050804322ea14ec637810d001a42bc24a84a90942373403780af02ee035c03d8a890f4501be29b806e821b04dc0868152814304dc0a9815d09ce02848539081092a052c0c88029001a05942cc81a282cb139c05090a7200242020aecfe5026d054e6c88136829704dc0a9800d026e02e40a581992119052e09b9071026e3ef429b8d911fea052c00581370c3e054c29b8fe5219a31bc80b907482a72c942dc8c9d1f4100ce019800d1fce0594436413782fe00ce0068033201a21c208fc6190c59004e1548b231b26004c2e240fb8b1e0032037c14700de07c471140f7832a3752077c37d001903b6185828523360bf487781f320f503460188cf2819310ec00640c386fe0032051c441093a146204bc545002e07d414581a514da3dba03ec545002e2bd426a8318806700cc2af8611243a188a019c2ab02fe390401989110b723d3c7684033855605fc4ee400b826e002c2f985f1006601f40e8857c8067002c01986350bbe003404b86070c0a15ec37f8a570786297204bc00b006618d42ed8097018a002c30385f30be2181405140978016181c2f985f10c0a025c07b80a394be1bfc2be81d11489025e04b800b0af600cc31a85db0c0e1814304800d0dfe29845088a3b14ba295c113841b0056173403483bd14a60e6c06983ef143204c452c815c812f327400585f30b4901f68a6800d001600cc31a85df0c76181c30286090dfe376c5308a3b14ba294c20485cd01d9002e09b863b0c7a18d400680d5019a002c5058789078e0f34504914d140d002e0a986050c12267409b81d7006618f400582dd059a074410a81f9019a030c06a80d1001a054c31d86070c6a181430485f501f6285c51c8a0f14561acc5268c9b066614a42678adf014626047e5400b826e033406a80d1001a054c01986070c0a182400587e100fa03ec52f915d05a501f631d863513fe282c29780968017034409b80cd0c7618f40058043024a0b741668153006603244ff8a0313fa01f40fd834114020ccc50240c981a204dc066863b0c7a002c021812505ba0b3402380d5001a054c2d786050c12032403e80ef012e03ec8d4914b031a2662077c033147206040fd8333146903260068a23023e289440491a90932452a005c137019a0354068800d02a618ec31e86050c1204ac0db80c9001603bc50a89f11446041c0b5880881df18f409b80cd01a218ec095815301de03540db800d0c0a18243058195059a0b744128771100e27b419980fb0301002e01989ff1406080400541b7801a1814304860b0fc2109c50584990fcd03460688136830300cc5268a390682285a0a9c607001a054c2cc8597243a16e44f0415382a600340c0813701aa297a0c0c4a11011054e09b863b0c7a18d400680d5019a282c25387890c0e18242cc85970b22263c2dc898c826f181c3048a43001a29241e583c5147e336c520412f8792003208fd14f144503ee24c880881ef00cc8ae40ef8c0e18143048839132101f630386050c1601f447740c9806603ec4fa89f103f627ca055c1530675025e00686090332207a03ec195100d00ce0ec8a4300fa025c0ec84311a5a0324019800c812f073c06486070be617c430285810dfe09a40558a5503aa03bc04b40ab819200341e280aa80fb073c07b86070c6a18140ec807d05c21bfc524407d81ee01f400686070c0a032437f8a2904d227a42cb87f081ef15ec2f98c9d0b4901f60ea807d01570764521407d80fa02ac0fc80ef8c76011c0778c9d229a1022077c1d91482076400683c5149102ae31d86070c1227e405589f7073603868c7840c815700341e589fa80fb181c304863b007207e403e80ab01c2025c8b9839b046a00342f985f10c7a18140e781d9147e0f341e580f7047e296c8058257019e0ec43c74097801a18ec303860914aa0f2c04b8a4e81c302ac01c800d0c76181c31e86050c12297452b91730736294c11f83c904ae083452f40ab815603260ec8a48815700e4006863b0c0e18241e083c5012e294203ec0390c76181c304807d012f0e6c05b80530c5d01f601c800d0c7601f40559173012e0f0406440ab8be602ac9248096819328940ff8a36815700341df81f90c76181c31e86050c1208fc12b80ab03fe083451140ab8c7618f41068a34812f28840ff8a3280fb287c0ff8a3080670f2c51f401383d242d410c400d81c24704064800d0b7e0382006c0c9005200cc03e89390156004c39f88351246262c155800d01c20b3c0e18c95000212540c08c5d1c7206dc1c183790112046434f40138156032407080131f52250a009c0c90052204c04b88d30066024405582ab01c20b3c0e18c9522f6000424a89211b52302c0c08513002634042e784370d460d0a04bc1c5015501f60068097019200a403e880c812f032404b80e08067032407082cf001a24fc07780e103c6325424a811f0066) (ReplayFast.packedGroup 6 0x2b7459281f507c6215a03bc049047600cc0a68fa300ee07aa0a5c14d0066052c11d8fa30179052e142802902950666128859a8297052c0d3814d006607ac12e825b1b4e3e8c70d86ff208e08ea0b9c01d03ea127c2d5842d115505c612883150bad05a66c880328113022411a414d80820812044c041040a3e8c044831b027e08ea044c1950d6208ec07581950d62114c1858285027e0d141a18dd505360a540ab806504960e0c1bc8085011211bc2f38277029a0c0c06c8e1f1b0e04d420f8ad7031605b424982c0829b077417c8de91bad04fe14280eb061603fc17f82fd01b2077409f8033032a375472e8e1f07020e0c1bc824f1b0e375c20f903d007d04fe185813f04ca096a09fc28504a2386c18d82fd03ba397401985370f310286274813f0176010409f80bd0052081402081470c9e0994019830b034a06541828fa31baa09c411d837705fe0c0c28080a0827f0364075823506ba387a075c0eb027d02ee7cb80410616069405d816f1ce6053407c861d0206055600e81bd06ce14020a6c0f905da405c2808377071a0d8c7368032817704fc0898169061605340928169029a017419480bb02a904fe13a813f05ea0e4c187843323e905a618581f306060c042ff9160827f09d409f830b034a431c80b801d06061e0c086414d82d2017209fc2a505ae0c3a073c0d91a0203aa020c04102e604fc07280e7029a06d46648e46829b363c020827f03d609c409f817303463dfc0a690c8827f010409f8d9b00820bc402081710082138c71880851a9e00cc01481eb05ce3c0c11a413f8c0236fa020c19900820c2c0f78dbf060209c413f831b027e0c147ee825c83330104072802280830c2c0f78041009a368418085bb0b7a41ea020cd4f0082096412d83950dfe07bc0fe85d10b5e391a020c1ef008213a40a392211cd2193c0cc825e872b096c21e823e86ff0dfc5fd439381d609d418942f182e244b2114c02903d60e1401982f1045208121c8c25b04ba0b4470d438b818600ca1c2ce5f070a069c01483868713030c650438783d6022c10c43859bfa08d214fc84501920a7a100caaf178608045bf437f980212ec59d437d84c207da1bdce0b04f50dce4d9820b13590da6037826108fd0d8e176820b00650d7611f84ef04a90a8e14f8da705450d6e07783fe86af39b4176400d87a200321a8c39f00190d3e1d0800c86970ef40064349878a003219fc44300190cee1e1800c86730f3c0064337878e0032199c3cb00190cc61e0800c865b11040064327879a0032191c3a300190c7624e800c862b16540064091899e0242189c4d101210c3e2698090861b0f74048430787ca024217ac3e9012103c6078809085af0fac04840eb81d60242152c461012109d626e809084c3136404840ad884602b2113c543071505161a58144841b046c13241fd8616083200cc02b0031077e184877880b72d3402d419d846a3c9c11d41798962444205ec02903d502d605e8179016a2c520bcc56306e502f60ce8b150912312205ac7d50912159462340a9854a003204bc27504e6089a041c29f032a0a8a026cf8d03de2b74176804d0662025c4b190c904c2072404187771a92150c2d480bd07d20b5c5d4409783de025c02681b5008901360f7804d012e09ac0528585008a077c0bc83ed08ba0d947778044812f09ac56e82ed001a0bd40548191016a40b4019404f8612025c201801d03fa01d4027404d83de0c240268f9282c710e4006404d809a07bc0b18add05da00cc299819105ce154a182c29503d508361468548809b48840f7804d123a00ca026c00d009a02440f78f8d04d62b7410682ec85eb02a41b8420d8636162c29985470a9e0dfc4c5803320562374656820c85e70cb42ba40e981d20242018c03103d50bbe6d3803280e7056c03940338066278a057c033015d01e60198078807b00cc01e42ed806627a2174c0330b590b9e01985e285cb00cc42140b1806602c216cc0330f750b5e019895c85a700cc46542d180663d52162c0330f0d0b06019874a857b00cc3b242bb806626d215ac03311710ac601989a8855f00cc41542ad80662242154c03311d10a9e0198864854700cc3ee429f8066206a14ec03312ad0a5e01988d6851f00cc4af428b80661eb2143c0330ed50a0e019880684f700cc3f6426f80661f4212ec03311ed096e01989ea84b300cc4b942578066233a12ac033137108fe01989d6847700cc446423580662672119c033115908b601987cc844f00cc425421f806622ca10dc0330f01086601987be842700cc3f3421180661f02107c0330f490836019879e8417162c00640a381460032103cf110019081601987fa83d700cc42341e985f23d7a086cef7012101be22d8090806f0a140864033806e01bc01990f91b22064463681e8806700dc01941e9806e07ac0148f00838b14f402b81e90b1104de09b81c483ff22f404841fd89ca4822054ce8b03de02a404182eb017a0f7c2dd843483f70bac5b741f7899a02420f8cecf012107b612690f683d700a48fd41e786f600320f2c4990019078e7bc800c82e719340b987c483bf03ac26e81ef0b6a45bc8fc832883b32fac5f284bb166d075e02081ef12c60af4175825d202e029a018cce919e60644018400b80160a3a0e9c00b2361071e0058c82838b002c18941bd801624020dbc00b1f8d)))) (q (q (ReplayFast.packedGroup 6 0xd747de823f04b60cb405d401f809600fc0118039003e00a401d803f00923ef402582d904b2096c0f5809701d60ddc0ff80af0526401201cc03f0096008c01f8fbd05b201bc777837704b20ffc01c827c80af01bc13080568077012c0468fbd0076096416c80ef04b60ffc18a855500720644794403b809600fc011c0f900f1007e025803b003e14f40f7832b05d6405a00fc03b009614f453983d304aa01cc014803b03d601247de825b047609cc11f825504b2022401f801f004500ee06f8fbd05b23ef406f80890076096412d8d5b06ee03ae075820518e2086201dc03301be00ea075c0eb0515037e11f8fbd0096095412d831d065a00fc07c851306ba01e201dc089007502be019803b9f7a09641028395043200ec1ad4049809202ba05dc31d0a2502be0578fbd05b2012c01f80bb04c201bc06f805780ae44fc00840df807e012c05780bb01be070c16480f1203607c2078c06f04c22d2c19e848281770b1c05d40dfa17e012a05dc35d02263002057c04b038602bc16480f9038a0172057c04b0a7a1bdc86a407386ba3182038c53b007d017e6d38204809700fc039805f02ea00fc039805f04d6139403885eb00f20954176832302260d7402583b705ba2fd203cc4e500de0c1c00880ae80bf01cc03c803f00960edc17682dd0a760d8c5fb832305620aec196836300bd02be183805680f300fc6e3822880e700fc6fe8fbd05da01cc07d825a80e73ef402583b705b2017e1748c428097012c2a1803f08ba491c01f838f06c600fc1c7803306ee0d5a025c03f08ba0d9444983e305ae044c1ae804b04d6356c16c85c280970d9401f845d1dde0b7444983e305ae044c1ae8ddb05da012c5fa8ab1064601e202bc06f06f9010602b8cae807f00fc05e402385320644011403f807e08641488072807f00fc0208257229200fc02f8267062208540ee8d2f1b1a0c6c06c816f06220d5431b84c4807f00fc09b80af00660c548ac40af84b63ef402f400399d21ac400140a79f6601ee061807a810b094c0ac834680bf017c0428218812b07ac04a8204810b00a4039c23504aa07ac3cb8cb880bf029c044825700be33a470781ea80bf017c05d8073046a09640428205009e02f2042c0df00260c5c12b802903d602bc6748cf3032202140788249038e085432781dd20c24802078c01304ae00a40f58cf3010a33a412e831701be103c19081ed068e055c0958125007203646c6817d03f2037c07f81c720e2078432780330d5a14249038697087e0582046d0e10065017e01481eb006200fe29b803f1f6a33a2018c031006603c4674803e806300a4018803f8112095a001c1330536080c104808d0456017c01f83250006197a073c0fb17ed02ee039825a814f022403980a707220812053c25d05a2095c05e831701be103a049c0851a4e448c1a24073812601cc11a82551942125c11f4093846a00a40f580b9006601cc0498f8719e633a410c80850322065410292011c6a460a049c0b900e6095c7c38077043101ce01480730506024c1378013055a029c1628cf2814f00a4039809304de004c14188dd1e9a053414b409380e600a41418377012602ec15680e719d1024e014807311ba0b144708dfb014e0aa2039c235017a01cc05d80931e9a09640a6c377070200cc2ae914904ad024e014809300e504de01980f1832a0812049c20501120ddc04980e7832206542ae8032812702bc14a4073812608d40788377040a00a407381eb00e60862078c0a70469039e0148835051609ec7d88f1d1f1600ca053c0b90715024e11a8013005207ac04980a701ce37ec15a40a7805207ac67980290299024e009802903d6024c0a68cf281273e344614081831e46a2039c08b00e5003619180fb001901ee18a8e80803f021400f404f832206540b4401f803e0214037826106d2120c24a837705b20ffc1fc810707a60a2c90f81f6803f10f4818892b003d013637989b28047024c009401f80de09847ec401380260134020830903de17a46c7828d003e07ec1349140803f0dc48b140138082004c01182851b7e07bc1848fdf003e020403d81370d7a43940e781cd1d81007e1428dbf03de0c247ef8f710aea06ec35e801f026d008e16680138082004c01481eb033a0862009c1ef0612029c2ff85ab03320c0402781ef0bfe169c59183092192258c0e48c89002617fc0f785ab004605cc078419983de029c2ff85a7164616ac184887b0586348c0f8804f2192258c0e4801302e709b476f404f809e0112053c1ef0612029c6c7918920b6091c8a089630b52013e1f1804e81070a4415380830d6105361c38234829703bc736413f87ae00ca075c37b051d039e10d808b043d037e13a84e301be039c075823f123e12f2075c4e70469039e274825881bf138c1ae82748113022403b823b005229f40f540bb84ca01da044c029017608d403b814d04ca0124044831b03d604fc12e40bb80ee037c014814b034e139c05d80d901d60d7425f883501ce0aba0a5c077041a053418581eb04ba096c358823b050a0662050c1950179022612d8e1b04b901de050802901d6006c0a58077006607ac044825c8037005c00d854502e5052e019814d03d631bc8294147a05e2112050c14b0142052c03b81470c9e0c2c0d18545034a07d407287768347068c1138856834701dc0a581470c9e) (q (ReplayFast.packedGroup 6 0x6e0098fbd003600e46f8849500960ddc0198f0b0f7900ce009803d0096417c6f8800d019600fc019806313a226ac07d832315dd00ce009800d02ae37c424a804e801b003401980c306ee0124037c027003600a4025863f1bf626c2019c013001a0ddc3238df5004e00cc3f1806f1ab6264a037c03d004e265c07d81cb007100ce7de806e801b003401380331f7a266a037c02713350036013803312fa004c024832d0066009c01e8df1092a00344cb403380de006c3d38033002501be00980391be212547854049802600fc013898b00c637c424a847708e60ddc06184511346004c0248e4c801f003c4c54063870a006c01c80271316022c3d7405f8026009c6f884950a32262a00dc16f0035013e19685188037004c188864706b2099c009804f0c8e0c441a983590472446c6f88047019e04ac0908a631dc209d402e82cb19ce33bc588801b0aed015e0298ff0809f379c009403d9dc2004a01cc029004e209c01e8377007200a441d804b80263944024c5f70aad00fe72f8012807b004c6f8849500523284416403b8026141c1708bf680733ef40098029004e397c41a8039014e209a01cc029004e208c0618013004e00a441188290067118c6f8403197de30141a58bf8804f3fe400940238026185c352401f802618dc7734017936625640a589b08027005c8388012802f00a400f825d0046004c01380b9002e0964102821904b603241288032804f008c00b825904aa08fc10c831d03c5005e01f801700de004c013838f1ddd009e01f801704c201bc011803106d2009c074810d061e10ac2908047024100c601f809b004f34ac0094017802600c400b80b9041a0d740138013041a02e4158807d041d005e011820504b6094400b801304b203240448219006746e48698e0a8063008c102803104b631a406482588063005c011801301720d740448031053a0ac4107815b02c6145a018c0170112009e00980b9047e086418e8f42804701c40094017840a095c0f5804f19d1004e03c80170066007c013801304aa096411f831d01de058c01481eb0a3200f403b804904ad004e009803100ee008c1b18033062a005c12c820504b60864077803a806300e4009c02306c600cc18a801f00260b4484e825a8047012c013803106ba008c019854f04aa08fc18e8e368097005c02f4031803e005c0198031002600a415180ef00961552018c017006600c402b82ed0296096202bc023003e427459282d1066a32746104031804e005c019803f05b20964077814b07f20bb41e98056804f009c7c68031003e00a4013803f09be06044928318809337542b6804a806300a40f580330062007c00980170092020c07780f6809300cc018803f09be0bbc1b18f3d205d00c600f80130409009e00f8027002601dc0248078804f00a401380630062012c674406380f2005c0198211053e05c44224031802e00cc116823305a603bc6264027807e07ac702801700f200cc01f8219010e0af412c825704b603bc674808d00e603240f680850326065c190806f07aa0fe200bc01f04ba018c0138017041e024c143401780c600a40f5801700620d740198081040a024e01481eb002e00c41ae8023006606546d38dd5052a0c9c248408184260ac46d3807d82b63cd419c851680c7009c12a8219003e004c00b8031047e43ac12b40318052007c01f80310026018c0f54031817a007c00b802704ba086411f8cad04aa005c11f831d004e007c01e825704320af412e807d03f200c42e38321063e14547dd8bb109e20cfc088407d807e018e2728033007e01bc81782048063007c013801704aa096c11f803d0145005e05e80630062009c00b803304b60c5400f801300f207e403e8219010a095422a80811d0a095a040c141006645640c984f3057a095c7a0831f0d5501f600f801300f20864046825680c7005c01f802903d6007c009806f00e6095a018cf8d002f00a40f582050066065401f8179002e12c416d802709ca008c00f81050a8a0ecc01884d50b4e01f40c1818116fa0b341c84031807e12c416d8027020a0ecc102803309ca16bc04080311b4e0c548dd81468063008c01982ed06c6018c1b74027806202f2011c02300ee007c01382d1012e025405e803f09ce33cc12e80930475009e174909d003e02640118095004e00fa04cc03f0046381404a4097804601dc12b4095804601dc01cc257040a04fc05e40238052007c12e8219004607ac01c8095003e004c674808d03220b447b582e8812b008c00f801304ad00e600f8023002601e401481eb0432095c019801f073a095412d81ed011a0c6c1688321059a45c401c408d82020d1203cc01f04b901ce8f1803e8047007c011825d009300a410c8033012a096a01cc02f05da24d41d383a50071008e01180490065017e12c80ef0065012612c8219040a012c0778048809708140508032809300cc01d8d5905d900ee59283d307f9008e01d80230066017c05e403b80460e740198315066200ec014812705ca375201dc363007616e47f9403b86c616e42ee402380460cdc1a48033062a007c12d8269024600f428c823e807345640c98197010a021c0b64023873a007c00980b105da008c18d82d1059a45c2011c39d01620bb401f802317c2074427280d5019a0262011c01f00260cd429e8f8e803f00fc6fe8255003e) (ReplayFast.packedGroup 6 0x9e402dc015003f007c19c833b1841007e61683491839003604c806301023f94042805b04c6007c00a80b5011e058c006405b8132018c04080490bee3c4c2ac808500b6376c00a80b5013e03ac5f940b597b20cec5ef40a980c602d202bc057015103d60f2831d131502d607a80a1015e02d45d4405780ae45e2006c00d10cd027e0478fb3013d03de019802681e313bc01340578342015a077c0790a81003600687fe8027047c00940eb801a06a2074c00d0335039e08d801281bf003414040dd801a48aa06ac00d03d10346006810a819b141c009408f811e004a065c00d0f9503260068242818300340ef40bd81ba004a05dc00d01f902e600686ba816300346b640a5801a0292057c00d117502ae659801280c3018400940a7801a33f2051c00d110d028600688c8813f003445a409b9f56004a04cccb10025025e0068f5c812b00346ef4093801a36aa046c00d19bd02260068cb4810f18cc0094085992a004a041c4b500250206647801280fb186400940798c2e004a03bc643002501ce00688e480e30034470406f801a2372031c00d0669017e006817680a70034479404b8c5a004a024c63100250116006884e807f0034478403d8966004a01cc00d1cb5009600d879c80430b8c009401981220c3c2158a76802b004c006803917e2012c5e180250032000411180210c320aac00a803d096a03140678b0302920ae4572806d015a0a1465a8c008073004c01082ab0032000400a803d096a32745fd804b1786088c01280c5019e034c581814915ca2d740368ccb026204e420f8c008043004c0068019000200f40258039018a033c0698b0315ca2d74010855f0c2e141c0dc8ee317ba18dc19a803f193a063430082f7008900fe00986170afe410c6b840218026003401e80c51606034c5ae81311806012c5e180250072006400084b5007e0ee45fd8bf1083a15a41d780490041012e0ea8014807300342098bc3007202945ee4039804a00640008223005a00f401c8117036603145814039807a04f40998b0301822d72012c03d00ca034c5ae402180320004111803d022a031415f4019839a0056009803d002a141c7d780c5019e034c5818ae516ba04c403680190042073c5e140198026003401e80c51606033c572806d16fe00940698b5d026200547d78507096a00040bd803f17f600e45f88361030a00645ee8049891e042c600403980260034000803d018a00546018faf0a0e38941dc8c05014a159415f8888802b00340248bfb16fe00e40bd802d007a031406780d316062b945ae8131004a01b4025801517e20d840c2811900322f74341848f04721be460082ab01550056009800d0096300c01e80c51606033c572806d16fe00940698b5d00922fec01c817b005a12cc027855f0b0606e466d8bdd17ce35b42a6835f03f20052027c3b900b206aa025d10f0071012664e8039035e012401fc013007a32745f884b3180600fc2b48331018a033c0698aaf13662f9c5818ae516ba37441a7835107de06c2024cd37002500e6009803d0002033c06981cf15ca2d7460180390c2e3b8c31c8049007e2abc1008a65043a041c3b640498026003401c86171dc618dc0e081c30b06300c0e78bc3007a034c5ae8b7f096a00a40248be70a9a0cc45f882d50ae601fc1b683b103a61f2c83d80448093004c0068bfb0c2e3b8c31b81c30b0600f40698b5d00ca0314581813100562dfc25980290af24834087815317e205ac368841d008a3cdc17d8bdd198a2eda022c013007a12d4187811306fd00e6009800d039e2f0c01e80d316ba01940628b030262033c572806d0056300c5bf802105563eac0df86f90c6e1a0c34286610d2a3acc557803f17f6011482f8bf1083a1f3c0c391f1044a30145db8bdd1bba07a401c4045801a00fc31b8bc3007a034c5ae8065018a2c0c09880cf17ce10241988045008e2fc407f8e311eea34f40b0815f03d2267c600403f802600f42598dd3193a2f9c1988bf08043004c0328b7f004a300c01e84b318ca027c5db8bf102fa08841988ad717ce2fec0298dd3235e2abc0108bdc807b004c64a803d17fe417c5f38327180500f65ff8bf1066e300a01cc37f062500ce1968970804f004c013811b139e00a441a8faf11023e8c7c087ee804f00a44ea80330007009c07f8835131600e401e837703ce41c43f7800d13aa23ac1288e1b1d623e2c001403d931626ac0f28ca08073004c006898b004e20d44ea89cf01860c542aa8191032a1fbc1718bed073603440eb88c2804f20d43d780270036022c78281e51355009e01388348067004c25989ab05420b8c4e8801f0646039a00fc01f20be489a013c01313aa26ac15082e313a20c8c07d802704f22fda013c01313aa03ec4d583230c2612cc00f89cf1cda14cc81a83770ade1fbc23e84850b5e117457a91ce8037004c171800d12fa006c4c5802710da00a4413827311ba056c019899300723e943f140398026028c4cd8f390a0e38944cb832304162fda019c013001a0c7446e815b0236013c4cd402780260b3c06e801313163ebc4be899b001a0c7410388dc80374704009400d80260b7c013801b1f7a266c01f80270036262c0068157065a017a00dc0131be200fc24a801b006600e46508377018601bc4e74039807e26ac05389b08067004c00d8df11f7a12544f08389136d))) (q (q (ReplayFast.packedGroup 6 0xca00ec00300fa02ac0038d91003a2f2460680c5019e034c5858ae716c601b40328013181e18dc00f83b706da015c03f80f1136d007e0018b0b181a0aac5fc8479015a01c41268372803b364400e801f00463b040fc8007018a013c0138015005600bc0968167178e0d245df402f800601f4049823d056e10d41f39088805700ac0178b00805b2f1c1998bbc804f000c00090e5056600b42d280d5069a13ac00a8167177a0d2c5df4023803a007c0018f750025007e00380d3018a011c021801f03b613a400380d3019e031400181bf0026002c011809721a2169a011c103093d007e274800300fa007c0c48c7f050a040c0aa80ec803f000c03e90e51dba0acc01b8164803b3644001807d015600740fc80db0036001c062800300fa008a00ecd91003e00740cf8007000601f4055803d00360384208401d800e034c06780c5000601f4055803d003a008e0118c7f22163ba40844023800601f4003803d050a3b1c0a982b708160cbc079401f800e034c06780c51b22000c03e80ab007a085c011801d8736007400a801f00bd008e0018023037e076a011c007019e0314001807d01561af42d490d105e60f7c8b4401d80060aac57f8ae3155635fc5ab400b8c6e4842002cb5916c2123c57b4003800603140034003801600140018009839a008a002c00b04f2001c00180d3039a075400e8001002a009c20c803b00120c8c0028b010d9e06cc094400980060644029800b01ce00a4004403b800607340c880530016039c01480a51a460144004c0090d62222201acc0b06922fd2013c00b000607340738053004e00340288044804f000c0e680010016039c02980350089000e0298007007a002c2ae8377003a039c24a8029002a000c1968ca11335007600580e700a626ac03089b6802f04ec1a580488017012c01f800b000e00744d8820b004e01dc01e897d10ea030c00384951f461fa400b815d1e161e9a013c495007a25f403d89b6803b001c01e8053007e0c8c00e8993041600ec013806113350076029802700b60074030c32d0029007600e89e080b700fc191803b000e12546508333002900ee03b803a8097001c24a8029107600f44138389105900fe0058007092a277401e8997071226ca00ec007092a0e22005c053019a002c00dc0f70029002e003803d00c2006c00a832d007e00a40668079009618dc31c8007092a016c03180ef035a01a4067812501b201ac204806f00ba038c072800b003901be1e9830d1b0e14e44bc406b80f20e5c0a9816b0ab61b42034c1c1125a15fa031ccdb2385016e0698006807f38cc8bc80b7247d006e03080cd000e1254014806900b6006c4f080630049006e030805b000e125400d803f0a32056c3da4069800e0cb44f0803d065a009400384950052018e06187bd1e16211200dc007092a01ec00d87a080c3014c013405f8fb20cb43ed405b807a001a029c083000d01265eb8bbd06822d5a003c007002901164e8832d13cd00ce029832d00e500360208ddc800f0214003905f001a0ce419d8bf6801b0214003905f17e60d246044007800e02140068be916be0d2c5f98d3d180e149c2878026801b001c042812f06762f8c1dc8d3d0a4e003200fc1e702c6262a006c33b17c610bc5f5850b004d002641a832d1079001e0248045010e026404086390bf6002400685f90c6e001c04280c708fe00cc07a801f022603c46158c590146082c050401f809217e404086370132001c042801500ae007c05180a101d6082c6234057993a34f40fb4033810e26ac04c8045015e021404380810c7201242fd8009001a18dc030805b0f7200cc00a4045810e02640408639009217ec004800d1b1d00e607889b71e7e26c2006c063014a39dc0a280c10a9603a2004c0490bee0264004800d014a39dc2d3400d801201242fd80810c720264003808500c2003417e82ff18ca050c3e381db00723432004c0490bee17e404086370132001c0428061005202ec12281db00121da40638e95008a0072006c099010e0214030800d017200e411b8cf5017e0ee4054400d801a00a40038009009217e40408637010a06b406383b7008b11fc02b400d809217dc0ed8c7f0b4d001e0408fe5010a026402485fb0c7200348de806b05fe3844022805f2172050c0034045813201242fd80810c72003403582ff1c22023c17e808504f23f948de85f70aae0ddc7898559010e01840148241017646d42d08ddd002a01a406b8075225248a40238091027601c40378045194101a60408413002a384431b8e89018e188404880fb112e31145d38b13179a2bb40a0822f00d2062a048c01506760d2444b815110cd017e0358049001a17dc2ab8fe5010e024402f90c706ca1692048c099009217ec0408639001a01ac17f8e111fca17dc2ab85a51a32035a003c279009217dc2ac8087002a0754048833b0692225c0034091810e04ec03880451892225c6238ba70aca2222022c31d06722c24022406b801a01242fd80810c720264035814f1c220252035c081009217dc0428279010e018404c8557002a3c4c05880a51a46034431c85fb001a3f948de85f90c6e027c0488303012a39dc09685a506ca42ac455840300d602d407c80fb86722fda07ccc49179e311c68b8ba6816b0cec1a48417175a2c6c5488c5b18b208c4247811c813f383487d408f810a) (ReplayFast.packedGroup 4 0x334003803d001a009406180070002031401e80050012000c03e809b038631ec2c6863721ca43cc8058f8f193621ec1b58cdb03b20062007c001019a001c01e800d004a034c0678009092a2b6406580c308ed00360038001007a0054004849500520cb441a898b00f6003c78240098012160a002c001000601f40e1809c800300040038d3d000601f4055800d000a10ac01e80c50022022414282b9039a364400981530c6e102400d4011800e000469e80c5000601f4055800d000a10ac01e8d5f056e43440a49089222e0dd4762839a800b001c001807d002a010402e852114ee04b40598d5f056e43cc0158289039e0424009863700220d94018802d002e0152000c001000e0314002800300fa02ac01e80131b2218dc00e81bf0b8a10b400f8285036e006a00fc0071c4a000c03e80ab018a001400e81bf002a00d42e2842d00b2004c31b8d91011a032415b90d103ee42241ba83770072013200ec00300fa02ac0ed90e51dba0acc644803700b2029a002c00300fa02ac0a481cd1a46457c8728edd02fe037a000c00300fa001c155801d018a05240e680d321ca3b74000803701be0ee40288015136611e400284250462019c08a813502622c1a00ec01d0492000c03e80ab000e03140e790e51dba0acc01b831b01be0ee400a80510686)) (q (ReplayFast.packedGroup 1 0x2f40008007000a031406780d30006026c0e1858d001643cc7dc80dd23d100160008009019a001c014803d001a009400780050f62022c41b40058002) (ReplayFast.packedGroup 0 0x210006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24696 : (runProg 6 (evenMask 217) (s24696,get4 s24696 0) p24696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h69 h76 h84 h104 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1088,Z6122,Z1088,Z1088⟩,⟨Z1955,(R (R Z7760 u28 28) u104 104),Z1955,Z1955⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5493 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z6922 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2186,Z3422⟩,⟨⟨Z653,(R Z5658 u100 100),Z653,Z653⟩,⟨(R Z1497 u125 125),(R Z7250 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2450 u107 107) u127 127),Z3866⟩,⟨⟨(R u1 Z825 1),Z5766,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z7528 u28 28),Z1729,Z1729⟩,(R Z2663 u116 116),Z4977⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5375,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z6374,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z7780 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z479 76),(R Z5530 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1331,Z6970,Z1331,Z1331⟩,Z2250,Z3501⟩,⟨⟨Z699,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z699,Z699⟩,⟨Z1556,(R Z7297 u28 28),Z1556,Z1556⟩,Z2487,Z4263⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1770,Z7598,Z1770,Z1770⟩,(R u117 Z2761 117),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5411 u63 63) u127 127),Z293,Z293⟩,⟨(R u71 Z1171 71),(R Z6542 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z7823 u104 104),Z2047,Z2047⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u76 Z579 76),Z5570,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1422 84),(R Z7014 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3633⟩,⟨⟨(R u7 Z725 7),(R Z5705 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z7362,Z1614,Z1614⟩,(R u121 Z2548 121),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u84 Z950 84),(R (R Z5827 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1821,(R Z7691 u28 28),Z1821,Z1821⟩,(R u117 Z2863 117),Z5206⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5459,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,(R Z6710 u116 116),Z1212,Z1212⟩,(R u121 Z2126 121),Z3373⟩,⟨⟨Z625,(R (R (R Z5624 u63 63) u107 107) u127 127),Z625,Z625⟩,⟨(R u76 Z1439 76),(R Z7097 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 Z2388 126),Z3692⟩,⟨⟨(R Z780 u12 12),(R (R Z5737 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),(R Z7450 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2616,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5861 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1902,(R (R Z7739 u28 28) u116 116),Z1902,Z1902⟩,(R (R (R Z2930 u104 104) u116 116) u118 118),Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5354 u100 100) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6142,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7764 u28 28) u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z450,(R (R Z5502 u63 63) u127 127),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z6936 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2196,Z3430⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5663 u100 100) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1535 126),(R (R Z7255 u28 28) u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2454,Z4079⟩,⟨⟨(R u65 Z849 65),Z5772,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R Z7537 u116 116),Z1738,Z1738⟩,Z2668,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5387 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z6422,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R (R Z7789 u104 104) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3103⟩,⟨⟨(R Z514 u12 12),Z5535,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1340,(R Z6982 u28 28),Z1340,Z1340⟩,Z2259,Z3517⟩,⟨⟨Z703,(R Z5687 u100 100),Z703,Z703⟩,⟨Z1581,(R Z7322 u28 28),Z1581,Z1581⟩,Z2503,(R Z4279 u107 107)⟩,⟨⟨(R u84 Z905 84),(R Z5800 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z7615,Z1787,Z1787⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5419 u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1182,(R (R Z6562 u28 28) u116 116),Z1182,Z1182⟩,⟨Z2053,Z7829,Z2053,Z2053⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z584 76),(R (R Z5580 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),Z7023,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2336,Z3642⟩,⟨⟨(R u71 Z742 71),Z5712,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R Z7413 u28 28),Z1634,Z1634⟩,Z2564,(R Z4595 u107 107)⟩,⟨⟨(R u84 Z997 84),Z5838,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1829,(R Z7696 u28 28),Z1829,Z1829⟩,Z2884,Z5228⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5466,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),Z6888,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2138,Z3382⟩,⟨⟨Z632,Z5636,Z632,Z632⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7137,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2394 126),Z3726⟩,⟨⟨Z787,Z5744,Z787,Z787⟩,⟨(R u65 Z1695 65),Z7458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623,Z4934⟩,⟨⟨(R u117 Z1053 117),(R (R Z5868 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),(R Z7744 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2945 57),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5361 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,(R Z6226 u116 116),Z1116,Z1116⟩,⟨(R (R Z1976 u104 104) u118 118),Z7769,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z462 u12 12),Z5519,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,Z6942,Z1288,Z1288⟩,(R Z2210 u171 171),Z3469⟩,⟨⟨Z680,(R Z5669 u100 100),Z680,Z680⟩,⟨(R u126 Z1542 126),Z7262,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2472,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z864,Z5777,Z864,Z864⟩,⟨Z1755,(R Z7589 u28 28),Z1755,Z1755⟩,Z2674,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5400,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z6462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z7796 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u76 Z522 76),Z5545,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6998 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u76 Z2281 76),Z3546⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,Z7340,Z1591,Z1591⟩,Z2507,(R Z4335 u107 107)⟩,⟨⟨Z928,(R (R (R Z5806 u63 63) u107 107) u127 127),Z928,Z928⟩,⟨Z1803,Z7631,Z1803,Z1803⟩,Z2832,Z5044⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5444 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R Z6610 u104 104),Z1197,Z1197⟩,⟨(R u57 Z2086 57),(R Z7843 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5596 u100 100),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u76 Z1430 76),(R Z7058 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2345 u125 125),Z3649⟩,⟨⟨(R u71 Z749 71),(R Z5718 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,(R Z7439 u104 104),Z1654,Z1654⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4623⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R Z5846 u63 63) u127 127),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R Z1839 u164 164),Z7727,(R Z1839 u164 164),(R Z1839 u164 164)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5245⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5475 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z6893,Z1235,Z1235⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3388⟩,⟨⟨Z641,(R (R Z5642 u63 63) u127 127),Z641,Z641⟩,⟨Z1475,Z7173,Z1475,Z1475⟩,Z2406,Z3756⟩,⟨⟨(R u76 Z797 76),(R (R Z5751 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z7484 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z4950⟩,⟨⟨(R u117 Z1062 117),Z6046,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,(R (R Z7749 u28 28) u104 104),Z1925,Z1925⟩,(R u121 Z2949 121),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5370,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u118 118),(R Z6342 u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1986 7),(R Z7774 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z472,(R Z5525 u100 100),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6962,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2244,Z3475⟩,⟨⟨Z687,(R (R Z5674 u100 100) u107 107),Z687,Z687⟩,⟨Z1547,(R Z7283 u104 104),Z1547,Z1547⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4243⟩,⟨⟨(R Z885 u20 20),Z5786,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1763 u66 66),(R Z7593 u28 28),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2683,Z5009⟩⟩,⟨⟨⟨Z247,Z5406,Z247,Z247⟩,⟨(R u71 Z1163 71),Z6518,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z7808 u104 104),Z2041,Z2041⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z573 76),(R Z5557 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1391,Z7005,Z1391,Z1391⟩,Z2295,Z3606⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),(R Z7356 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2541 121),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7649 u28 28),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u117 Z2852 117),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z6650,Z1206,Z1206⟩,⟨(R u57 Z2102 57),(R Z7849 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3325⟩,⟨⟨Z599,(R (R Z5607 u63 63) u127 127),Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z7072 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2380 126),Z3665⟩,⟨⟨Z772,(R (R (R Z5724 u63 63) u107 107) u127 127),Z772,Z772⟩,⟨Z1658,(R Z7446 u28 28),Z1658,Z1658⟩,(R (R Z2608 u116 116) u118 118),Z4663⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),Z5854,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨Z1893,(R Z7734 u28 28),Z1893,Z1893⟩,(R (R (R Z2925 u104 104) u116 116) u118 118),Z5261⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5488,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z6898,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2164,Z3415⟩,⟨⟨(R Z649 u69 69),(R Z5653 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1487,Z7193,Z1487,Z1487⟩,Z2429,Z3823⟩,⟨⟨Z811,(R Z5758 u107 107),Z811,Z811⟩,⟨Z1720,(R Z7502 u28 28),Z1720,Z1720⟩,Z2659,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1076,(R Z6082 u104 104),Z1076,Z1076⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7753 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2956 121),Z5310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6126,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1957,Z1957⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z436,Z5496,Z436,Z436⟩,⟨(R u121 Z1271 121),Z6923,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2187,Z3424⟩,⟨⟨Z654,(R Z5660 u100 100),Z654,Z654⟩,⟨(R Z1498 u125 125),(R (R Z7252 u28 28) u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2451 u127 127),Z3868⟩,⟨⟨(R u65 Z843 65),(R (R Z5767 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,(R (R Z7529 u28 28) u116 116),Z1732,Z1732⟩,(R Z2664 u116 116),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5379,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),Z6386,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z7781,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1336,(R Z6972 u28 28),Z1336,Z1336⟩,Z2253,Z3503⟩,⟨⟨Z700,(R Z5680 u100 100),Z700,Z700⟩,⟨Z1558,Z7298,Z1558,Z1558⟩,Z2490,(R Z4267 u100 100)⟩,⟨⟨Z897,(R Z5796 u107 107),Z897,Z897⟩,⟨Z1773,(R Z7603 u116 116),Z1773,Z1773⟩,(R u117 Z2764 117),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5415,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u71 Z1172 71),(R (R Z6550 u28 28) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R (R Z7825 u104 104) u116 116),Z2048,Z2048⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5571 u63 63) u127 127),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u76 Z1423 76),Z7016,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2323,Z3635⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7366,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4555 u107 107)⟩,⟨⟨(R u84 Z952 84),(R (R Z5831 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,(R (R Z7692 u28 28) u104 104),Z1823,Z1823⟩,(R u117 Z2864 117),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5461,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z6884,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2128 121),Z3375⟩,⟨⟨Z626,(R (R Z5631 u63 63) u127 127),Z626,Z626⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7129 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u126 Z2390 126),Z3694⟩,⟨⟨(R Z783 u12 12),Z5738,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),(R Z7452 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2619,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R Z1047 u53 53),(R (R Z5862 u63 63) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1903 117),(R Z7741 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2939 57),(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5356 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z6154,Z1105,Z1105⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7766 u28 28) u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z459,(R (R Z5507 u63 63) u127 127),Z459,Z459⟩,⟨(R u121 Z1279 121),Z6937,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2198,Z3441⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5665 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1536 126),(R Z7256 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2459,Z4083⟩,⟨⟨(R u65 Z854 65),(R (R Z5773 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R Z7568 u28 28),Z1743,Z1743⟩,Z2669,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5388 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z6434,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z7791,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3116⟩,⟨⟨(R Z515 u12 12),Z5536,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z6993 u28 28),Z1341,Z1341⟩,(R Z2264 u12 12),Z3519⟩,⟨⟨Z704,(R Z5688 u100 100),Z704,Z704⟩,⟨Z1582,(R Z7333 u28 28),Z1582,Z1582⟩,(R Z2504 u104 104),Z4291⟩,⟨⟨Z908,(R (R (R Z5801 u63 63) u107 107) u127 127),Z908,Z908⟩,⟨Z1788,Z7627,Z1788,Z1788⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z5036⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5429,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1184,(R Z6566 u28 28),Z1184,Z1184⟩,⟨Z2054,(R Z7830 u116 116),Z2054,Z2054⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z585 76),Z5584,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1427,(R Z7025 u116 116),Z1427,Z1427⟩,Z2339,Z3644⟩,⟨⟨(R u71 Z745 71),Z5714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R Z7424 u28 28),Z1640,Z1640⟩,Z2570,(R Z4613 u107 107)⟩,⟨⟨(R u84 Z998 84),Z5840,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1830,(R Z7703 u116 116),Z1830,Z1830⟩,Z2885,Z5229⟩⟩,⟨⟨⟨Z387,Z5471,Z387,Z387⟩,⟨Z1223,Z6890,Z1223,Z1223⟩,Z2140,Z3384⟩,⟨⟨Z635,(R (R Z5637 u63 63) u127 127),Z635,Z635⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7142,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2396,Z3727⟩,⟨⟨(R u76 Z790 76),Z5745,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1698 65),(R Z7459 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2630,Z4935⟩,⟨⟨Z1054,(R (R Z5872 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u117 Z1914 117),(R Z7745 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2946 57),(R (R Z5291 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,Z6234,Z1119,Z1119⟩,⟨Z1977,(R Z7771 u104 104),Z1977,Z1977⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z467 76),(R Z5521 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z6949 u28 28),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,(R Z2213 u171 171),Z3470⟩,⟨⟨Z682,(R Z5670 u100 100),Z682,Z682⟩,⟨(R u126 Z1544 126),Z7274,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4191⟩,⟨⟨Z873,(R (R Z5778 u63 63) u127 127),Z873,Z873⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7590 u28 28),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2677,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5401,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z6466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z7798 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u76 Z525 76),Z5549,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1388,Z7001,Z1388,Z1388⟩,(R u76 Z2284 76),Z3547⟩,⟨⟨(R u7 Z713 7),(R Z5693 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R Z7343 u28 28),Z1600,Z1600⟩,(R u57 Z2509 57),Z4343⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z7633 u28 28),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,(R Z2848 u53 53),Z5045⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5445 u100 100) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R Z6622 u116 116),Z1202,Z1202⟩,⟨(R u57 Z2089 57),(R (R Z7844 u104 104) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u84 Z1431 84),Z7059,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2346 u125 125),Z3651⟩,⟨⟨(R u71 Z751 71),(R Z5720 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1655,(R Z7442 u116 116),Z1655,Z1655⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4643⟩,⟨⟨(R u84 Z1007 84),Z5850,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z7728 u116 116),Z1871,Z1871⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5478 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z6894,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3390⟩,⟨⟨Z644,Z5644,Z644,Z644⟩,⟨Z1476,(R Z7178 u28 28),Z1476,Z1476⟩,Z2412,Z3757⟩,⟨⟨Z800,(R (R Z5752 u63 63) u127 127),Z800,Z800⟩,⟨(R u65 Z1704 65),(R Z7486 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u117 Z1064 117),Z6054,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,(R Z7750 u28 28),Z1928,Z1928⟩,(R u121 Z2951 121),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5371,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u118 118),Z6354,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1987 7),(R Z7777 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z473,(R Z5526 u100 100),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6964,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2245,Z3491⟩,⟨⟨Z689,(R (R Z5675 u100 100) u107 107),Z689,Z689⟩,⟨Z1553,(R Z7288 u116 116),Z1553,Z1553⟩,Z2481,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5787 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7594 u28 28),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R Z2689 u20 20),Z5016⟩⟩,⟨⟨⟨Z267,(R (R Z5407 u63 63) u127 127),Z267,Z267⟩,⟨(R u71 Z1165 71),(R Z6526 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R (R Z7810 u104 104) u116 116),Z2042,Z2042⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1392,Z7006,Z1392,Z1392⟩,Z2310,Z3612⟩,⟨⟨(R u7 Z720 7),(R Z5699 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),(R (R Z7357 u28 28) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2542 121),Z4463⟩,⟨⟨(R u84 Z945 84),(R (R Z5822 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7658 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u117 Z2854 117),Z5054⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5454,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),(R Z6674 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7851 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨Z609,Z5615,Z609,Z609⟩,⟨(R u76 Z1436 76),Z7073,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u126 Z2382 126),Z3689⟩,⟨⟨Z774,(R (R Z5731 u63 63) u127 127),Z774,Z774⟩,⟨Z1659,(R Z7447 u28 28),Z1659,Z1659⟩,(R Z2611 u118 118),Z4667⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5855,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1894 u53 53),(R Z7735 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z2926 u116 116) u118 118),Z5265⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5489,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z6899 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2177,Z3417⟩,⟨⟨(R Z650 u69 69),(R (R Z5654 u100 100) u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1490,(R Z7217 u28 28),Z1490,Z1490⟩,Z2431,Z3824⟩,⟨⟨(R u1 Z814 1),(R Z5759 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z7512 u28 28),Z1723,Z1723⟩,(R Z2660 u116 116),Z4972⟩,⟨⟨Z1077,(R Z6094 u116 116),Z1077,Z1077⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7754 u28 28) u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2957 121),(R (R Z5312 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5326 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6134,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1959,(R (R Z7762 u28 28) u104 104),Z1959,Z1959⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z440,Z5497,Z440,Z440⟩,⟨(R u121 Z1274 121),Z6924,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2188,Z3425⟩,⟨⟨Z657,(R Z5661 u100 100),Z657,Z657⟩,⟨(R u126 Z1530 126),(R Z7253 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2452 u107 107) u127 127),Z4059⟩,⟨⟨(R u65 Z845 65),Z5768,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z7534 u104 104),Z1734,Z1734⟩,Z2665,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z6394 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z7787 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z485,Z5532,Z485,Z485⟩,⟨Z1337,Z6975,Z1337,Z1337⟩,Z2254,Z3505⟩,⟨⟨Z701,(R Z5681 u100 100),Z701,Z701⟩,⟨(R Z1579 u63 63),Z7299,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2501 u104 104),Z4271⟩,⟨⟨(R u84 Z901 84),(R Z5797 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1779,Z7604,Z1779,Z1779⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R Z5416 u63 63) u127 127),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u71 Z1174 71),(R Z6554 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2051,Z7827,Z2051,Z2051⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5575,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1424,(R Z7020 u116 116),Z1424,Z1424⟩,Z2325,Z3637⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7367,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 (R u117 Z2551 117) 121),Z4583⟩,⟨⟨Z958,(R (R Z5836 u63 63) u127 127),Z958,Z958⟩,⟨Z1824,(R Z7694 u28 28),Z1824,Z1824⟩,(R Z2876 u127 127),(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),Z6886,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2131 u107 107),Z3376⟩,⟨⟨Z628,Z5633,Z628,Z628⟩,⟨Z1447,(R (R Z7132 u28 28) u104 104),Z1447,Z1447⟩,(R u126 Z2391 126),Z3696⟩,⟨⟨(R Z784 u12 12),Z5740,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1692 65),Z7453,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2620,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R Z1049 u53 53),Z5866,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1905 117),(R Z7742 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2940 57),(R Z5282 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5358 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,(R Z6162 u116 116),Z1107,Z1107⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7767 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z460,(R (R Z5508 u63 63) u127 127),Z460,Z460⟩,⟨(R u121 Z1280 121),Z6938,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2204,Z3443⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5666 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1539 126),Z7258,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2461,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5774,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R Z7578 u28 28),Z1744,Z1744⟩,Z2671,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z6446,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z7792 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3119 u116 116)⟩,⟨⟨Z519,Z5540,Z519,Z519⟩,⟨Z1358,(R Z6995 u28 28),Z1358,Z1358⟩,(R Z2267 u12 12),Z3522⟩,⟨⟨Z705,(R Z5690 u100 100),Z705,Z705⟩,⟨Z1585,(R Z7338 u104 104),Z1585,Z1585⟩,(R Z2505 u104 104),Z4307⟩,⟨⟨(R Z915 u66 66),(R Z5804 u107 107),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1790,(R Z7628 u116 116),Z1790,Z1790⟩,(R (R u117 Z2771 117) u125 125),Z5040⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5431 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1191,Z6586,Z1191,Z1191⟩,⟨Z2055,Z7831,Z2055,Z2055⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5585 u63 63) u127 127),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7032 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2342 u125 125),Z3645⟩,⟨⟨(R u71 Z746 71),Z5715,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R Z7434 u28 28),Z1641,Z1641⟩,Z2576,(R Z4615 u107 107)⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5841,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1832,Z7714,Z1832,Z1832⟩,Z2888,Z5233⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5472 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z6891 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2145,Z3385⟩,⟨⟨Z637,Z5640,Z637,Z637⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7154,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2401,Z3732⟩,⟨⟨(R u76 Z791 76),(R (R Z5746 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1700 65),(R (R Z7481 u104 104) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u117 Z1056 117),Z6038,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1919 u69 69),(R (R Z7746 u28 28) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2947 57),Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5363,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u118 118),Z6294,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1981 7),Z7772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z5523 u100 100) u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6959,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2242,Z3471⟩,⟨⟨Z683,(R (R (R Z5671 u63 63) u100 100) u127 127),Z683,Z683⟩,⟨(R u126 Z1545 126),(R Z7276 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4211⟩,⟨⟨Z882,Z5781,Z882,Z882⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7591 u28 28),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2678,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5402 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6478,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u104 104),Z7799,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3200 126)⟩,⟨⟨Z531,(R (R Z5550 u63 63) u127 127),Z531,Z531⟩,⟨Z1389,Z7002,Z1389,Z1389⟩,(R u76 Z2287 76),Z3550⟩,⟨⟨(R u7 Z714 7),(R Z5695 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u127 127),(R Z7353 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z2535 121),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z5814 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7646 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R (R Z2849 u53 53) u63 63),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5447 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R Z6634 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),(R Z7845 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5598,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u76 Z1432 76),Z7060,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2347 u125 125),Z3661⟩,⟨⟨Z754,(R Z5722 u107 107),Z754,Z754⟩,⟨Z1656,Z7443,Z1656,Z1656⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R (R Z5851 u63 63) u127 127),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1873,Z7729,Z1873,Z1873⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z6895,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3412⟩,⟨⟨(R Z646 u69 69),(R (R Z5646 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1484,Z7179,Z1484,Z1484⟩,Z2423,Z3795⟩,⟨⟨(R u76 Z803 76),(R Z5754 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,(R Z7488 u116 116),Z1706,Z1706⟩,Z2656,(R Z4957 u107 107)⟩,⟨⟨(R u117 Z1067 117),Z6058,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R Z7751 u28 28),Z1931,Z1931⟩,(R u121 Z2952 121),Z5305⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z5372 u63 63) u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1128 u118 118),Z6358,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1990 7),Z7778,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z476,(R Z5527 u100 100),Z476,Z476⟩,⟨Z1319,Z6965,Z1319,Z1319⟩,Z2247,Z3495⟩,⟨⟨Z692,(R (R Z5677 u100 100) u107 107),Z692,Z692⟩,⟨Z1554,Z7289,Z1554,Z1554⟩,Z2484,Z4255⟩,⟨⟨(R u84 Z891 84),(R (R Z5788 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,(R (R Z7595 u28 28) u116 116),Z1765,Z1765⟩,(R Z2692 u20 20),Z5018⟩⟩,⟨⟨⟨Z268,Z5409,Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z6534 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z7812,Z2044,Z2044⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z576 76),Z5560,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,(R Z7007 u116 116),Z1393,Z1393⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3613⟩,⟨⟨(R u7 Z722 7),(R Z5700 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),(R Z7359 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 (R u117 Z2544 117) 121),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u84 Z947 84),Z5825,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1819,(R Z7689 u28 28),Z1819,Z1819⟩,(R u117 Z2855 117),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R Z5455 u107 107),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨(R u84 Z1209 84),(R (R Z6682 u104 104) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R Z7852 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328⟩,⟨⟨Z620,(R (R Z5616 u63 63) u127 127),Z620,Z620⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7074,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u126 Z2384 126),Z3690⟩,⟨⟨Z778,Z5732,Z778,Z778⟩,⟨(R u1 Z1663 1),(R (R Z7448 u28 28) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2612 u116 116) u118 118),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1023,(R (R Z5856 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1899,(R (R Z7736 u28 28) u104 104),Z1899,Z1899⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),Z5266⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5491,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z6900,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2183,Z3418⟩,⟨⟨(R Z651 u69 69),(R Z5655 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1495 u125 125),Z7220,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2448 u107 107) u127 127),Z3825⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z7524 u28 28),Z1724,Z1724⟩,(R Z2661 u116 116),Z4973⟩,⟨⟨Z1079,Z6110,Z1079,Z1079⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7756 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2961 121),(R Z5318 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5350,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6138,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1968,(R Z7763 u28 28),Z1968,Z1968⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z446,(R (R Z5498 u63 63) u127 127),Z446,Z446⟩,⟨(R u121 Z1276 121),Z6925,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2194,Z3427⟩,⟨⟨Z663,(R (R (R Z5662 u63 63) u100 100) u127 127),Z663,Z663⟩,⟨(R u126 Z1533 126),(R Z7254 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2453 u107 107) u127 127),(R Z4075 u100 100)⟩,⟨⟨(R u65 Z847 65),Z5771,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z7535,Z1735,Z1735⟩,Z2667,Z4989⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5381 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z6410 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z7788 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z491 u66 66),(R Z5533 u107 107),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1338,(R Z6980 u116 116),Z1338,Z1338⟩,Z2256,Z3506⟩,⟨⟨Z702,(R (R (R Z5686 u63 63) u100 100) u127 127),Z702,Z702⟩,⟨Z1580,Z7300,Z1580,Z1580⟩,(R Z2502 u104 104),Z4275⟩,⟨⟨(R u84 Z903 84),(R Z5799 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1782,Z7614,Z1782,Z1782⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z5417 u63 63) u127 127),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u71 Z1175 71),(R Z6558 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z7828 u116 116),Z2052,Z2052⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5576 u63 63) u127 127),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u84 Z1425 84),Z7021,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2332,Z3641⟩,⟨⟨(R u71 Z740 71),(R Z5708 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7368 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2560,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R Z969 u67 67),(R (R Z5837 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1826,(R (R Z7695 u28 28) u116 116),Z1826,Z1826⟩,Z2878,Z5215⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5463 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),Z6887,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2136,Z3380⟩,⟨⟨Z631,Z5635,Z631,Z631⟩,⟨Z1461,(R Z7136 u28 28),Z1461,Z1461⟩,(R u126 Z2393 126),Z3725⟩,⟨⟨(R u76 Z785 76),Z5741,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),Z7457,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2621,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z1051,(R (R Z5867 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u117 Z1909 117),(R (R Z7743 u28 28) u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2941 57),(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5360 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z6218,Z1114,Z1114⟩,⟨(R Z1975 u118 118),(R (R Z7768 u28 28) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z461 u12 12),(R Z5509 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1282,Z6939,Z1282,Z1282⟩,Z2207,Z3445⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5667 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1541 126),Z7261,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2463,Z4115⟩,⟨⟨Z859,Z5776,Z859,Z859⟩,⟨Z1746,(R Z7588 u28 28),Z1746,Z1746⟩,Z2672,(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5396 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z6450,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z7794 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3120⟩,⟨⟨(R u76 Z520 76),(R (R Z5541 u63 63) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z6996 u28 28) u104 104),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2268 u12 12),Z3545⟩,⟨⟨(R u7 Z707 7),(R Z5691 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,Z7339,Z1590,Z1590⟩,(R Z2506 u104 104),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z917,(R Z5805 u107 107),Z917,Z917⟩,⟨Z1791,(R Z7630 u116 116),Z1791,Z1791⟩,Z2825,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5436,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1196,Z6602,Z1196,Z1196⟩,⟨Z2083,(R Z7838 u116 116),Z2083,Z2083⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5586 u63 63) u127 127),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u84 Z1429 84),(R Z7036 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2344 u125 125),Z3647⟩,⟨⟨(R u71 Z748 71),(R (R Z5716 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1653,Z7437,Z1653,Z1653⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5842 u63 63) u127 127),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1835,(R Z7723 u104 104),Z1835,Z1835⟩,Z2897,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5474 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u72 72),Z6892,(R Z1232 u72 72),(R Z1232 u72 72)⟩,Z2151,Z3386⟩,⟨⟨Z638,Z5641,Z638,Z638⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7156 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2402,Z3752⟩,⟨⟨(R u76 Z796 76),Z5750,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R Z7482 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2634 u179 179),Z4941⟩,⟨⟨(R u117 Z1058 117),Z6042,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R Z7747 u28 28),Z1924,Z1924⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5297 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5364 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u118 118),Z6334,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1984 7),Z7773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z470 76),(R Z5524 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6961 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2243,Z3472⟩,⟨⟨Z686,(R (R Z5673 u100 100) u107 107),Z686,Z686⟩,⟨(R u126 Z1546 126),Z7277,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4227⟩,⟨⟨Z884,(R (R Z5782 u63 63) u127 127),Z884,Z884⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z7592 u28 28) u104 104),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2680,Z5002⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5405,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6486 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R Z7801 u116 116),Z2038,Z2038⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5553 u107 107),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1390,(R Z7004 u104 104),Z1390,Z1390⟩,(R (R Z2289 u100 100) u107 107),Z3551⟩,⟨⟨(R u7 Z716 7),(R Z5696 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),(R Z7354 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 (R u117 Z2538 117) 121),Z4371⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z7647 u28 28) u104 104),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R Z2850 u63 63),Z5049⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5452 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),(R Z6646 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2100 57),(R (R Z7846 u104 104) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨(R u76 Z595 76),Z5606,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7061,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u126 Z2377 126),Z3663⟩,⟨⟨Z758,(R Z5723 u107 107),Z758,Z758⟩,⟨Z1657,(R Z7445 u28 28),Z1657,Z1657⟩,(R (R Z2607 u116 116) u118 118),Z4651⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),(R (R Z5852 u63 63) u127 127),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z1876,(R Z7733 u28 28),Z1876,Z1876⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z5257 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5487 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z6896 u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3413⟩,⟨⟨(R Z647 u69 69),(R (R Z5652 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1485,(R Z7192 u28 28),Z1485,Z1485⟩,(R Z2426 u63 63),Z3799⟩,⟨⟨(R Z808 u72 72),(R Z5755 u107 107),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1712,(R Z7491 u28 28),Z1712,Z1712⟩,Z2658,Z4960⟩,⟨⟨(R Z1070 u69 69),Z6070,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1937,(R (R Z7752 u28 28) u116 116),Z1937,Z1937⟩,(R u121 Z2955 121),(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5373 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z6370,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z7779,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨(R u76 Z478 76),(R Z5529 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1320,(R Z6969 u116 116),Z1320,Z1320⟩,Z2248,Z3500⟩,⟨⟨Z693,(R (R Z5678 u100 100) u107 107),Z693,Z693⟩,⟨Z1555,Z7295,Z1555,Z1555⟩,Z2486,Z4259⟩,⟨⟨(R u84 Z892 84),(R Z5794 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1767,(R Z7596 u28 28),Z1767,Z1767⟩,(R u117 Z2757 117),Z5019⟩⟩,⟨⟨⟨Z269,Z5410,Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z6538 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2046,(R Z7813 u116 116),Z2046,Z2046⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z5566,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1421,(R Z7011 u104 104),Z1421,Z1421⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3632⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z7361 u28 28),Z1606,Z1606⟩,(R u121 Z2547 121),(R Z4485 u100 100)⟩,⟨⟨(R u84 Z948 84),Z5826,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1820,(R Z7690 u28 28),Z1820,Z1820⟩,Z2857,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5458,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R Z6694 u116 116),Z1210,Z1210⟩,(R u121 Z2119 121),Z3372⟩,⟨⟨Z621,(R Z5622 u107 107),Z621,Z621⟩,⟨(R u84 Z1438 84),Z7075,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2386 126),Z3691⟩,⟨⟨(R Z779 u12 12),Z5736,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),(R Z7449 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z1044,Z5860,Z1044,Z1044⟩,⟨(R u117 Z1900 117),(R Z7737 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2928 u104 104) u118 118),(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5492,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z6920,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2185,Z3420⟩,⟨⟨Z652,(R Z5656 u100 100),Z652,Z652⟩,⟨(R Z1496 u125 125),(R Z7249 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2449 u107 107),Z3854⟩,⟨⟨(R u1 Z823 1),Z5762,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R (R Z7526 u28 28) u104 104),Z1726,Z1726⟩,(R Z2662 u116 116),Z4976⟩,⟨⟨Z1082,Z6114,Z1082,Z1082⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z7759 u28 28) u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2962 121),Z5320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24696 ok24696)
