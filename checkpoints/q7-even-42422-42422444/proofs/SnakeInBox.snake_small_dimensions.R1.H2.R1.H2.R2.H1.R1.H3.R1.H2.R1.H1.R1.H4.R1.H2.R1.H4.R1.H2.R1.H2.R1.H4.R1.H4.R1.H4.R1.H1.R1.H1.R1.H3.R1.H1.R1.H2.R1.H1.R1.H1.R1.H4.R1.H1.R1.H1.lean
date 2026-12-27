import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s42178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952513) (lf 1071957877390688292) (lf 57349)) (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7084410014100092207262) (lf 8043735289215570313288) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 4353854988144777773078) (lf 7453160220494521352200) (lf 4353854988144777773078) (lf 4353854988144777773078))) (node (node (lf 13490069641) (lf 3309867) (lf 7969930285327948841008) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 8855392013067104190508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125908377247941) (lf 9150611997831264501844) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778552356) (lf 909804095509004300) (lf 6778552356) (lf 6778552356))) (node (node (lf 14027202705) (lf 1105931) (lf 14027202705) (lf 14027202705)) (node (lf 1369155862660497452) (lf 125356405981236) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 50033081294923) (lf 1103469879031496716) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458690218) (lf 909818389160312852) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 8043492070650799079562) (lf 1026930675263766600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 9150503897146556252218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966972619) (lf 1103503965637296166) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987)))) (node (node (node (lf 1204357) (lf 3195149) (lf 7453277330577507614758) (lf 1204357)) (node (lf 12148056197) (lf 8634031075386093895708) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 8634058121173113978952) (lf 141300197630113) (lf 141300197630113)) (node (lf 50033349713947) (lf 7453223270889304653832) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 9887797121270128132100) (lf 3227973) (lf 972891881070067792) (lf 9887797121270128132100)) (node (lf 1417261) (lf 7379517383576880857140) (lf 1417261) (lf 1417261)) (node (lf 56630151012419) (lf 1117019159478976598) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007335) (lf 7305631306099873546252) (lf 15504007335) (lf 15504007335))) (node (node (lf 46732801122309) (lf 1035922481624170540) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174817457) (lf 7822284278442500816950) (lf 16174817457) (lf 16174817457)) (node (lf 129207314784459) (lf 134703462531092) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 891820483057057812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10738704524) (lf 1080980467862077524) (lf 10738704524) (lf 10738704524)) (node (lf 12953526453) (lf 8486529196882861523002) (lf 12953526453) (lf 12953526453)) (node (lf 132505178579145) (lf 134703329247300) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007221) (lf 7453340374375221149722) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483101701) (lf 3326229) (lf 7305703380186586021930) (lf 2483101701)) (node (lf 15503646887) (lf 8855473069064303984668) (lf 15503646887) (lf 15503646887)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938719) (lf 909828288926007304) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 7527046286980775231620) (lf 3178833) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 9150449850652492824628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933166964805) (lf 136354743648356) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081639) (lf 909828289194442764) (lf 16712081639) (lf 16712081639))) (node (node (lf 14563942551) (lf 12214951990) (lf 14563942551) (lf 14563942551)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 42336164282380) (lf 1103512760656707606) (lf 42336164282380) (lf 42336164282380)) (node (lf 16175194343) (lf 6125039690877872898070) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698586323) (lf 1103500669249847366) (lf 14698586323) (lf 14698586323)) (node (lf 991350) (lf 7305676353091263610912) (lf 991350) (lf 991350)))) (node (node (node (lf 188423) (lf 3277089) (lf 882806693846089776) (lf 188423)) (node (lf 12416491657) (lf 7379562415175108132908) (lf 12416491657) (lf 12416491657)) (node (lf 55530505150469) (lf 981901273039814740) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181459523) (lf 7969903241739952013320) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302663) (lf 3342687) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8043735278220454035508) (lf 11879702699) (lf 11879702699)) (node (lf 114912455614601) (lf 1103466580228128776) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076801099) (lf 936831191234035732) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 32437673615379) (lf 12885426187) (lf 32437673615379) (lf 32437673615379)) (node (lf 30239992635415) (lf 9150611981338590085174) (lf 30239992635415) (lf 30239992635415)) (node (lf 1695823) (lf 1103486373316771876) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 7453277321781414592534) (lf 16175194349) (lf 16175194349))) (node (node (lf 12953329821) (lf 8633850931400998748188) (lf 12953329821) (lf 12953329821)) (node (lf 96111964126363120197550110) (lf 136352327729216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1098997070630109380) (lf 7453115184498247565320) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248936127) (lf 7674755349754201849888) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 548869) (lf 3227907) (lf 7453367401470543560740) (lf 548869)) (node (lf 29140078338053) (lf 9150449837458353291292) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362584096) (lf 8634031099575349706824) (lf 4362584096) (lf 4362584096)) (node (lf 66526426882121) (lf 7305604282303086018568) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 221195) (lf 3244337) (lf 936853188446388286) (lf 221195)) (node (lf 102815948431523) (lf 1116987273641639980) (lf 102815948431523) (lf 102815948431523)) (node (lf 8412670172896167502018) (lf 9150639019429028773972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1071933684510261260) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812111379) (lf 85770967367708) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (node (lf 58829979623499) (lf 1103486371706159116) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 101166881308692) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143888236565) (lf 1080973871060746312) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 9150539925943575281722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040845519) (lf 1103496269324222506) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 7453223280784909303834) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 3326221) (lf 909828290939273254) (lf 1335431)) (node (lf 125906229436549) (lf 8634058096983858167836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231053472) (lf 126457259802696) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 50033282596890) (lf 7969741112153366380552) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 112709673787525) (lf 3162439) (lf 7453367415764194721854) (lf 112709673787525)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 128657491050586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 828753600296828940) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 954862086109429812) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 7527172402059630149686) (lf 1466419) (lf 1466419)) (node (lf 8043708269824413548682) (lf 134705073340436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897071) (lf 972886377069330452) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4228128799) (lf 1106006) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 9150639005135377612858) (lf 16711622837) (lf 16711622837)) (node (lf 941365585509941392) (lf 134704671424600) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 7674755346455666966554) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 909828291207708714) (lf 4630618117)) (node (lf 12416508069) (lf 7379508371979579588652) (lf 12416508069) (lf 12416508069)) (node (lf 15235375299) (lf 8855392030659290234956) (lf 15235375299) (lf 15235375299)) (node (lf 1576312102153994270) (lf 1071957875511640072) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 385055) (lf 3293521) (lf 385055) (lf 385055)) (node (lf 1062946280693858444) (lf 109963242962996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933166964745) (lf 131957099724906) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892553) (lf 7305766414088694906892) (lf 1892553) (lf 1892553))) (node (node (lf 12416458889) (lf 918836583665713163) (lf 12416458889) (lf 12416458889)) (node (lf 1482805) (lf 9150539923744552026166) (lf 1482805) (lf 1482805)) (node (lf 114912724082829) (lf 1103473178908606496) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 7674566193072293806102) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (node (lf 104466155454634) (lf 8486457142587358347328) (lf 104466155454634) (lf 104466155454634)) (node (lf 14698569875) (lf 1103500669518282826) (lf 14698569875) (lf 14698569875)) (node (lf 17249018073) (lf 7453277327278972731424) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 1237127) (lf 3227941) (lf 1071957878195994672) (lf 1237127)) (node (lf 1515697) (lf 900814489246040108) (lf 1515697) (lf 1515697)) (node (lf 97926681115943859833552900) (lf 1117009263874195540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789635) (lf 8191327221019652587528) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8634031088580233429044) (lf 11745452199) (lf 11745452199)) (node (lf 119311039013061) (lf 1103475376321282056) (lf 119311039013061) (lf 119311039013061)) (node (lf 60480320782378) (lf 101165807435796) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 85232590831888008332066826) (lf 1116998270033264704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576742) (lf 7379562422871689527354) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 7449747535) (lf 1103500666968145956) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 936849887629803542) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2617548835) (lf 7822230220953321111580) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405495) (lf 9150639008433912496192) (lf 106115691405495) (lf 106115691405495)) (node (lf 48934106587207) (lf 747672307484491784) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577716415) (lf 828753601907441700) (lf 16577716415) (lf 16577716415))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 7674755351953225105444) (lf 286731)) (node (lf 11611185315) (lf 8412616103305648078876) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 13422477384) (lf 106115691389105) (lf 106115691389105)) (node (lf 1549304248486494280) (lf 7305631303900850290696) (lf 1549304248486494280) (lf 1549304248486494280))) (node (node (lf 1269899) (lf 3162431) (lf 936856486981271620) (lf 1269899)) (node (lf 129204361715875) (lf 126455380754476) (lf 129204361715875) (lf 129204361715875)) (node (lf 8412670172895966150788) (lf 15301640278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780423) (lf 7969669056758351577100) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 12013723795) (lf 1116978478555529244) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 8634112153373526245428) (lf 132504104607919) (lf 132504104607919)) (node (lf 99740291233317385855918090) (lf 134700240912404) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177957) (lf 936845484885409812) (lf 16175177957) (lf 16175177957))) (node (node (lf 17594132414484) (lf 1026932874287022156) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416639157) (lf 1080966172667199546) (lf 12416639157) (lf 12416639157)) (node (lf 62127843434569) (lf 134702523875376) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 828755800259641370) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 3260687) (lf 1071957877524906022) (lf 1597579)) (node (lf 10846928735012479320070) (lf 128653330300956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730115) (lf 8486529204579442917448) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 828759097586614280) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95118293049477) (lf 3293511) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 26391299260428) (lf 7822257255745224917044) (lf 26391299260428) (lf 26391299260428)) (node (lf 113812943986883) (lf 8855464095949909688410) (lf 113812943986883) (lf 113812943986883)) (node (lf 127008828350631) (lf 7305676342096147333132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10256777044238822162438) (lf 12080021515) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557187603) (lf 109963377180726) (lf 3557187603) (lf 3557187603)) (node (lf 8634058124478159274122) (lf 1103473178237517846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 999910174259494932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6375596059) (lf 136347495612423) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 900825484362317888) (lf 16711688377) (lf 16711688377)) (node (lf 1080978823225868432) (lf 1103490773108179006) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2040055) (lf 7305649331493499338784) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9463472261) (lf 3195163) (lf 7453340383171314171946) (lf 9463472261)) (node (lf 11879637129) (lf 8633886968994110799916) (lf 11879637129) (lf 11879637129)) (node (lf 46734143692867) (lf 9150566957436944203852) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610177917086) (lf 7305793433487435923464) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1187979) (lf 3227993) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 9150485879449511854132) (lf 4228259887) (lf 4228259887)) (node (lf 48933703852041) (lf 9150621013826612281444) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040037) (lf 7674737324360576057356) (lf 2040037) (lf 2040037))) (node (node (lf 101165808402568) (lf 1116994970222804999) (lf 101165808402568) (lf 101165808402568)) (node (lf 29140413874196) (lf 1116992771199778870) (lf 29140413874196) (lf 29140413874196)) (node (lf 114912724033677) (lf 1103490771094913056) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 7969732112650693017622) (lf 16040911023) (lf 16040911023))) (node (node (lf 1297071879269629980) (lf 1053967664244621323) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 855786745484361882) (lf 1026926274868330560) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48933972369429) (lf 1103512765085892696) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105589) (lf 936849888300892192) (lf 2105589) (lf 2105589)))) (node (node (node (lf 145136138895364) (lf 3227943) (lf 7453367408067613327408) (lf 145136138895364)) (node (lf 1400875) (lf 8486403088396713525292) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 125358553464916) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 738667307118788620) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715085) (lf 85771235328007) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1035926877187522612) (lf 16040452263) (lf 16040452263)) (node (lf 119310502109321) (lf 1103489669972656136) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407546245291) (lf 936836688792256532) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 120407194837147) (lf 954873077803057163) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 900822185827434554) (lf 105015777091735) (lf 105015777091735)) (node (lf 6375989319) (lf 1103478676869480486) (lf 6375989319) (lf 6375989319)) (node (lf 16174948529) (lf 7305793441184017317910) (lf 16174948529) (lf 16174948529))) (node (node (lf 11476967587) (lf 8855247889082935050268) (lf 11476967587) (lf 11476967587)) (node (lf 12953575599) (lf 8043699260418551283784) (lf 12953575599) (lf 12953575599)) (node (lf 65426915254343) (lf 891787497707831304) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753998954686) (lf 7305676355290286866468) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 828755801064947750) (lf 548899)) (node (lf 125906229436579) (lf 7822338307344378200092) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 1117002666804428872) (lf 141300197744817) (lf 141300197744817)) (node (lf 16711885001) (lf 6272631650169745866760) (lf 16711885001) (lf 16711885001))) (node (node (lf 42333143932933) (lf 3309887) (lf 972886383511928902) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 56629748359235) (lf 16643981398) (lf 56629748359235) (lf 56629748359235)) (node (lf 531485236082262054) (lf 7305604284502109274124) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 945853788618670227) (lf 94563771711499) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106114751766673) (lf 102266795671606) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410416455883) (lf 134701985955860) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 111063023042580) (lf 15906676909) (lf 15906676909))) (node (node (lf 87971467575436) (lf 1117004867103031372) (lf 87971467575436) (lf 87971467575436)) (node (lf 136902151184567) (lf 125356808634426) (lf 136902151184567) (lf 136902151184567)) (node (lf 1513271052884099148) (lf 1103492971191943216) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1108019663920054450) (lf 891813891624452122) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 7453376409769309945894) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8634103132980131954716) (lf 12282290339) (lf 12282290339)) (node (lf 13356277955) (lf 8634112164368642523208) (lf 13356277955) (lf 13356277955)) (node (lf 120410617757850) (lf 8191147077034557440008) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 8781560015069509140550) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 9150422829054728552500) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035941177416278150) (lf 9150666044325327929434) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 7453277316283856453644) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 8855337975369133785142) (lf 12148170915) (lf 12148170915)) (node (lf 42336231399437) (lf 1103492969447112726) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 1071971067906097172) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805829787) (lf 15301640203) (lf 10805829787) (lf 10805829787)) (node (lf 32439015923739) (lf 8486403099391829803072) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107619411) (lf 1103512763341062206) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 7453232291282698944544) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 7674737340853250474026) (lf 13221798021)) (node (lf 1368201) (lf 100067101294636) (lf 1368201) (lf 1368201)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806339) (lf 7674737322161552801800) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695889) (lf 3211615) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 8412634130898297126964) (lf 7449468971) (lf 7449468971)) (node (lf 13490512069) (lf 9150666053121420951658) (lf 13490512069) (lf 13490512069)) (node (lf 1974473) (lf 101165136265236) (lf 1974473) (lf 1974473))) (node (node (lf 972878685320429704) (lf 918839886428602432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 134152566751396) (lf 128655075131446) (lf 134152566751396) (lf 134152566751396)) (node (lf 936861435992506508) (lf 1103512761327796256) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584202832) (lf 7969741119849947774998) (lf 7584202832) (lf 7584202832))) (node (node (lf 158333969637404) (lf 1117024658043895920) (lf 158333969637404) (lf 158333969637404)) (node (lf 35738356211759) (lf 9150566950839874437184) (lf 35738356211759) (lf 35738356211759)) (node (lf 48384216547348) (lf 6272523563778688778248) (lf 48384216547348) (lf 48384216547348)) (node (lf 17249001711) (lf 7674728328156437577760) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1122437) (lf 3162411) (lf 7674755358550294872112) (lf 1122437)) (node (lf 58827831861283) (lf 112161729380396) (lf 58827831861283) (lf 58827831861283)) (node (lf 125907840344261) (lf 136353669906516) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 101164465160204) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 109960223064075) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 8486484157588052852788) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027399305) (lf 1103500665089097736) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962027) (lf 936838887815544852) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841239) (lf 8486403096093294919738) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448519) (lf 1103490771497566246) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7969885235038023893014) (lf 974931) (lf 974931))) (node (node (lf 12013854883) (lf 100066027552796) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 8633995070778330677320) (lf 12819325103) (lf 12819325103)) (node (lf 52232641372183) (lf 1071931485487005704) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105585) (lf 8191147092427720228900) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 7305766427282834440228) (lf 90117)) (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (node (lf 1777753) (lf 7969669054559328321544) (lf 1777753) (lf 1777753))) (node (node (lf 13490069641) (lf 3326251) (lf 8781623053369664536624) (lf 13490069641)) (node (lf 96218878664867) (lf 9150539918246993887276) (lf 96218878664867) (lf 96218878664867)) (node (lf 117111747289221) (lf 8634112170965712289876) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 936825693675880460) (lf 15369789637) (lf 15369789637))) (node (node (lf 7674638256168252833928) (lf 819740903148535836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369155863667154990) (lf 126455917625396) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 58829174317131) (lf 1103472078054785036) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458493610) (lf 936839987327189012) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 8043618172539944263818) (lf 1026930672914726923) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 116560715481146) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040714443) (lf 1103512761730449446) (lf 16040714443) (lf 16040714443)) (node (lf 64877763379250) (lf 7305631313796454940698) (lf 64877763379250) (lf 64877763379250)))) (node (node (node (lf 1335429) (lf 3244301) (lf 855785095410728998) (lf 1335429)) (node (lf 15369412773) (lf 10469687324) (lf 15369412773) (lf 15369412773)) (node (lf 869299194036617376) (lf 8855419050058031251528) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 51683154083914) (lf 828753600028393480) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 9887797121271134789642) (lf 3260741) (lf 999913478834339920) (lf 9887797121271134789642)) (node (lf 26941055131685) (lf 7527091336166825705524) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630687883331) (lf 1117021358502264918) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577847527) (lf 7453205258689818394636) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836931262867980292) (lf 1053936877918584843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686353) (lf 864791189785149494) (lf 16174686353) (lf 16174686353)) (node (lf 129206509461699) (lf 134703730999316) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929871) (lf 909834881834975252) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302559) (lf 1117009263874179079) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 8855464078357723643962) (lf 12953526453) (lf 12953526453)) (node (lf 114912724066449) (lf 134703463465030) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 7305793443383040573466) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 7453277332776530870314) (lf 4630585349)) (node (lf 127005875298467) (lf 9150620974244193681436) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 954875276960628812) (lf 14161600707) (lf 14161600707)) (node (lf 1576312102422495310) (lf 936849886690279432) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 253963) (lf 3211601) (lf 253963) (lf 253963)) (node (lf 1062946280693907620) (lf 7527172400960118521908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 40136939708425) (lf 128658296356966) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974503) (lf 936849886958714892) (lf 1974503) (lf 1974503))) (node (node (lf 12416376969) (lf 1116992771199516679) (lf 12416376969) (lf 12416376969)) (node (lf 12550824099) (lf 116560447045686) (lf 12550824099) (lf 12550824099)) (node (lf 43985633050636) (lf 134702523695130) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175194319) (lf 828750302432985110) (lf 16175194319) (lf 16175194319))) (node (node (lf 12819095707) (lf 15704342539) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 9150503900445091135552) (lf 105015911276699) (lf 105015911276699)) (node (lf 14295916739) (lf 1103503967784779846) (lf 14295916739) (lf 14295916739)) (node (lf 8121139288) (lf 7453250305681208459296) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 319495) (lf 3293473) (lf 891813893100847152) (lf 319495)) (node (lf 1515685) (lf 9150449846254446313516) (lf 1515685) (lf 1515685)) (node (lf 55531042021381) (lf 14227783764) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181459491) (lf 8191264170624869285896) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433735) (lf 3162479) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (node (lf 14564270279) (lf 1103469878763061256) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 101165404733460) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 50031738740763) (lf 1026926274868150283) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436465227) (lf 1103489671851704356) (lf 5436465227) (lf 5436465227)) (node (lf 17248952559) (lf 7969786155846221561878) (lf 17248952559) (lf 17248952559))) (node (node (lf 12953329809) (lf 9150359765465805717532) (lf 12953329809) (lf 12953329809)) (node (lf 11732417495893935505438) (lf 8486529200181396406336) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 134154915848402) (lf 7969624018563054534664) (lf 134154915848402) (lf 134154915848402)) (node (lf 17248805055) (lf 8191264183819008819232) (lf 17248805055) (lf 17248805055))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 7453376408669798318116) (lf 155655)) (node (lf 55528894341157) (lf 7822320292945868685340) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738289045536) (lf 8855392028460266979400) (lf 35738289045536) (lf 35738289045536)) (node (lf 66526426865737) (lf 7453178234893030866952) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 352267) (lf 3260721) (lf 1071961177267748926) (lf 352267)) (node (lf 129204227498147) (lf 119858310889516) (lf 129204227498147) (lf 129204227498147)) (node (lf 7822338331541218279556) (lf 9150666041026793046100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 828744804203675660) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3422724115) (lf 10470088732) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849709) (lf 8486529193584326639668) (lf 132503030849709) (lf 132503030849709)) (node (lf 58829174300739) (lf 1103489670241091596) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906726117) (lf 882802288551657492) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143888236557) (lf 1117002667811340360) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 12482953274) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8781650092566125297862) (lf 1103500667370799146) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 828753601236353050) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597575) (lf 3162383) (lf 936849888703545382) (lf 1597575)) (node (lf 8412526040113556504708) (lf 9150566931048665137180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027619828400288) (lf 128656283091016) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245066955) (lf 6494019600652427411464) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 95118293082253) (lf 3211591) (lf 7453376422963449479230) (lf 95118293082253)) (node (lf 26391299309604) (lf 8633895980591412068404) (lf 26391299309604) (lf 26391299309604)) (node (lf 98531217821732469624815622) (lf 131956025983066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 7305658327697637818380) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 98965106901044) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 7822320307239519846454) (lf 3691421747) (lf 3691421747)) (node (lf 8634004080183119200394) (lf 134706147213332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 1071965570347876372) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6375612447) (lf 1138774) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 9150666026733141884986) (lf 16711622837) (lf 16711622837)) (node (lf 8855378520966094717072) (lf 134705074077790) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986798679) (lf 8191264180520473935898) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 936849888971980842) (lf 2483200005)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 8338874188302428700867) (lf 9150539935839179931724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 7305766411889671651336) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8412616116499787612212) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 136355146301546) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081637) (lf 7453340366678639755276) (lf 16712081637) (lf 16712081637))) (node (node (lf 14563942537) (lf 954865381221548043) (lf 14563942537) (lf 14563942537)) (node (lf 29140480991253) (lf 12214517814) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871749) (lf 1103478676466827296) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 8781370837496880168982) (lf 16040943823) (lf 16040943823))) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (node (lf 104466155454618) (lf 8634031095177303195712) (lf 104466155454618) (lf 104466155454618)) (node (lf 981901281160872082) (lf 1103503968053215306) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17249018041) (lf 882806692772347936) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1368199) (lf 3309861) (lf 7305766433879904206896) (lf 1368199)) (node (lf 1450121) (lf 8043681230626878980140) (lf 1450121) (lf 1450121)) (node (lf 97926681115943860034904068) (lf 8412697198885266473044) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 675616911396077580) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8855392017465150701620) (lf 12819226795) (lf 12819226795)) (node (lf 14027399365) (lf 1103478674856214536) (lf 14027399365) (lf 14027399365)) (node (lf 58830449360938) (lf 855771894291628052) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 85232590957989897477251082) (lf 918844284206678088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 531458844581576726) (lf 9150449853951027707962) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 5302214727) (lf 1103503965503078436) (lf 5302214727) (lf 5302214727)) (node (lf 16175177937) (lf 972878684648833046) (lf 16175177937) (lf 16175177937))) (node (node (lf 2885984291) (lf 8412526031313100505116) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 9150666030031676768320) (lf 12953575611) (lf 12953575611)) (node (lf 48934106587159) (lf 792708304429285384) (lf 48934106587159) (lf 48934106587159)) (node (lf 16040845503) (lf 7305658340891777351716) (lf 16040845503) (lf 16040845503))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 7969903257133114802212) (lf 548875)) (node (lf 12148056227) (lf 8486403079600620503068) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 1026930672914841672) (lf 106115691389089) (lf 106115691389089)) (node (lf 136903762026697) (lf 7453205256490795139080) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1400971) (lf 3211583) (lf 1071964475802632260) (lf 1400971)) (node (lf 129205167055019) (lf 128654404042796) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670172896167501956) (lf 15435874390) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161207443) (lf 1116978478823964700) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 9150620987438333214772) (lf 12953460909) (lf 12953460909)) (node (lf 99740291233316286277107722) (lf 134700912082964) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175177933) (lf 104465953177620) (lf 16175177933) (lf 16175177933))) (node (node (lf 15944663597068) (lf 1026932871938015243) (lf 15944663597068) (lf 15944663597068)) (node (lf 136901614297269) (lf 119859250413626) (lf 136901614297269) (lf 136901614297269)) (node (lf 62127843418185) (lf 1103486374122078256) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 7453250302382673575962) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335443) (lf 3293455) (lf 7305766428382346068006) (lf 1335443)) (node (lf 10847144907794593103878) (lf 131951865233436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 8634103157169387765832) (lf 5033746499) (lf 5033746499)) (node (lf 122060489244874) (lf 7305703361494888349704) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 112710479093893) (lf 3342663) (lf 7969885260326791331908) (lf 112710479093893)) (node (lf 97318390292645) (lf 102266661453876) (lf 97318390292645) (lf 97318390292645)) (node (lf 927851487757353094) (lf 9150612001129799385178) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 84023517546408279781031942) (lf 1116991672695062580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 8412616117599299239990) (lf 3959873587) (lf 3959873587)) (node (lf 1679437) (lf 134702523662358) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 1071967769371164692) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 2039993) (lf 8043681241621995257920) (lf 2039993) (lf 2039993)) (node (lf 1728595) (lf 1103492972131467326) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7453223284083444187168) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221568645) (lf 3244315) (lf 7969849217236121141290) (lf 13221568645)) (node (lf 1450151) (lf 8855247897879028072492) (lf 1450151) (lf 1450151)) (node (lf 46734412128323) (lf 125358016593996) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 7674728314962298044424) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 7822338320538517733428) (lf 7449485359) (lf 7449485359)) (node (lf 396360752573235268) (lf 9150639028225121796196) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 1876169) (lf 7969885229540465754124) (lf 1876169) (lf 1876169))) (node (node (lf 118757994446984) (lf 1116994971498381370) (lf 118757994446984) (lf 118757994446984)) (node (lf 3557064724) (lf 119858981978166) (lf 3557064724) (lf 3557064724)) (node (lf 130306155323533) (lf 1103492970118201376) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855513644349823500462) (lf 828753600967917590) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 158331889238044) (lf 1080989262411497483) (lf 158331889238044) (lf 158331889238044)) (node (lf 1564735) (lf 1053947873035206720) (lf 1564735) (lf 1564735)) (node (lf 46734814781461) (lf 1103512765488545886) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105581) (lf 7305766425083811184672) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1188989884648439812) (lf 3260711) (lf 7453376415266868084784) (lf 1188989884648439812)) (node (lf 25841543503907) (lf 8633977040986658373676) (lf 25841543503907) (lf 25841543503907)) (node (lf 125907840311491) (lf 126458065109076) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 747674506507747340) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879456909) (lf 85770966892555) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1116991671688151092) (lf 16040583343) (lf 16040583343)) (node (lf 13490495625) (lf 1103490769484300296) (lf 13490495625) (lf 13490495625)) (node (lf 130307900334283) (lf 101166075904020) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 102814874558611) (lf 954873081494143048) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 8043681238323460374586) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449731143) (lf 134702523793446) (lf 7449731143) (lf 7449731143)) (node (lf 141303419117745) (lf 7969876227838769135638) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013838499) (lf 9150395794262824747036) (lf 12013838499) (lf 12013838499)) (node (lf 12953575583) (lf 112163608428616) (lf 12953575583) (lf 12953575583)) (node (lf 48934106488855) (lf 909801896485748744) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753462083774) (lf 828759099465662500) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 7453250308979743342630) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8486421093999130017820) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744801) (lf 119860189937736) (lf 141300197744801) (lf 141300197744801)) (node (lf 136354006204616) (lf 6493992579054663139336) (lf 136354006204616) (lf 136354006204616))) (node (node (lf 42334217805837) (lf 3350935) (lf 999907981276201030) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 9150620983040286703660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 56630151028807) (lf 1035953265466703958) (lf 56630151028807) (lf 56630151028807)) (node (lf 531481387455791142) (lf 7453178237092054122508) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 29139004465171) (lf 11543085063) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 9150422830154240180278) (lf 132504104607917) (lf 132504104607917)) (node (lf 129206509478091) (lf 16443179028) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 114361557975060) (lf 15906480301) (lf 15906480301))) (node (node (lf 10738704538) (lf 116557292945492) (lf 10738704538) (lf 10738704538)) (node (lf 1515703) (lf 126456320278586) (lf 1515703) (lf 1515703)) (node (lf 1513271052884099144) (lf 1103496269726875696) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2040053) (lf 909828290133966874) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1089541) (lf 3227925) (lf 7674737338654227218470) (lf 1089541)) (node (lf 15503515811) (lf 8855464061865049227292) (lf 15503515811) (lf 15503515811)) (node (lf 13624713411) (lf 9150620998433449492552) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 855785093397463048) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7526974222789667537028) (lf 3260747) (lf 7969930297422576746566) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 7379562419573154644020) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 855785093665898508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 819742003734659206) (lf 100064618528822) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170899) (lf 9150485880549023481910) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 1103496267982045206) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 828747003898052630) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805829783) (lf 15301959780) (lf 10805829783) (lf 10805829783)) (node (lf 34088820293674) (lf 8633977051981774651456) (lf 34088820293674) (lf 34088820293674)) (node (lf 5839151171) (lf 1103490773510832196) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 7674593220167616217120) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 882795696314450053) (lf 3178785) (lf 7674755355251759988778) (lf 882795696314450053)) (node (lf 12416589989) (lf 9150404810258172526636) (lf 12416589989) (lf 12416589989)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 7969885227341442498568) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302667) (lf 3244383) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 8486421107193269551156) (lf 4228243495) (lf 4228243495)) (node (lf 110514274869385) (lf 1103458883646619656) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040009) (lf 882787994900283412) (lf 2040009) (lf 2040009))) (node (node (lf 118759605141640) (lf 954868683179196480) (lf 118759605141640) (lf 118759605141640)) (node (lf 134152768102564) (lf 131953610063926) (lf 134152768102564) (lf 134152768102564)) (node (lf 1062963875027697804) (lf 1103473179177041956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584202800) (lf 828755799991205910) (lf 7584202800) (lf 7584202800))) (node (node (lf 10805829789) (lf 94568469331996) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211743) (lf 125357211287616) (lf 35738356211743) (lf 35738356211743)) (node (lf 46734747664404) (lf 6493884492663606050824) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249001695) (lf 7453376406470775062560) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 13490004101) (lf 3195179) (lf 7969903263730184568880) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 9150503889449974857772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713432342661) (lf 8486529211176512684116) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778798148) (lf 855760899175251980) (lf 6778798148) (lf 6778798148))) (node (node (lf 14026940553) (lf 112159246352395) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 8634058110177997701172) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564270217) (lf 1103503963624030216) (lf 14564270217) (lf 14564270217)) (node (lf 131407411765419) (lf 101166210138132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 120409073901723) (lf 13422362635) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617327796375) (lf 8633977048683239768122) (lf 100617327796375) (lf 100617327796375)) (node (lf 14966989007) (lf 1103492970520854566) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 7969930271034297679894) (lf 974899) (lf 974899))) (node (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 8855355999663247949896) (lf 12819325087) (lf 12819325087)) (node (lf 65427317907479) (lf 5903633718300100444168) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105537) (lf 891813892295540772) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 7453340379872779288612) (lf 155653)) (node (lf 29140078338083) (lf 7379562406379015110684) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356162593) (lf 8412670170690432434248) (lf 35738356162593) (lf 35738356162593)) (node (lf 48934106603593) (lf 8191029983444245594120) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1646729) (lf 3178801) (lf 891817192172601406) (lf 1646729)) (node (lf 102816082665643) (lf 11543429164) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907840311429) (lf 8855473099850629562452) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 972854491231715340) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1204243) (lf 837755296490422283) (lf 1204243) (lf 1204243)) (node (lf 1369155863667154988) (lf 128654940913716) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 50032947060803) (lf 1103473177566429196) (lf 50032947060803) (lf 50032947060803)) (node (lf 1062978719843958954) (lf 1071947978161569812) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 8043618172539877081226) (lf 1026930675532202056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 8634031091878768312378) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966972615) (lf 134702523826218) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 7453205266386399789082) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597573) (lf 3260685) (lf 882806693175001126) (lf 1597573)) (node (lf 15369281669) (lf 1035913683047989276) (lf 15369281669) (lf 15369281669)) (node (lf 1153027620231119024) (lf 9150566955237920948296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 51683154083866) (lf 7305658325498614562824) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 1071971072872398928) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687948871) (lf 1117024657037197398) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 828752500785184780) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981046450943836164) (lf 1080958476085461003) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607889) (lf 105565330604086) (lf 132504104607889) (lf 132504104607889)) (node (lf 129207314800843) (lf 134704133701652) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 909835981346619412) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 9150611983537613340730) (lf 136902151184565) (lf 136902151184565)) (node (lf 132505178579089) (lf 134703731900490) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 7453376403172240179226) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 882806693443436586) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150638988642703196188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235342531) (lf 116561923440716) (lf 15235342531) (lf 15235342531)) (node (lf 12913148743045081579550) (lf 972878683709308936) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 385035) (lf 3244369) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 7822320306140008218676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933703852103) (lf 131956831289446) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 972878683977744396) (lf 16711999689) (lf 16711999689))) (node (node (lf 14563860617) (lf 1116992772475125814) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 8412670160794827784246) (lf 12550824083) (lf 12550824083)) (node (lf 114912724082885) (lf 1103496268250480666) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194287) (lf 7305631311597431685142) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966579355) (lf 16107044871) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 954868679890862144) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295916691) (lf 1103512763877933126) (lf 14295916691) (lf 14295916691)) (node (lf 991320) (lf 828759099197227040) (lf 991320) (lf 991320)))) (node (node (node (lf 581639) (lf 3326241) (lf 909828291610361904) (lf 581639)) (node (lf 1351817) (lf 7527172396562072010796) (lf 1351817) (lf 1351817)) (node (lf 97926090784102505085681668) (lf 1035944469373567060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 8781559980984648679432) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 8412670159695316156468) (lf 12819243183) (lf 12819243183)) (node (lf 119310502125705) (lf 1103472077786349576) (lf 119310502125705) (lf 119310502125705)) (node (lf 60480320979018) (lf 855768595756695572) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 50031738707987) (lf 1053947875249963072) (lf 50031738707987) (lf 50031738707987)) (node (lf 65425170161703) (lf 9150639002936354357302) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436465223) (lf 1103490771363348516) (lf 5436465223) (lf 5436465223)) (node (lf 16175194321) (lf 891813891356016662) (lf 16175194321) (lf 16175194321))) (node (node (lf 864779649745649808) (lf 7379508363183486566428) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11732417495893667069982) (lf 8634103152771341254720) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 134154714497220) (lf 675614712372822024) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577847519) (lf 8781559994178788212768) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 548871) (lf 3293443) (lf 7674737337554715590692) (lf 548871)) (node (lf 10773132750418740527108) (lf 900805693153017884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738289045536) (lf 9150539933640156676168) (lf 35738289045536) (lf 35738289045536)) (node (lf 1549287205854937160) (lf 7969687068957837836296) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 614411) (lf 3309873) (lf 891820490707484740) (lf 614411)) (node (lf 129205167038635) (lf 9150566939844758159404) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412634141899923931268) (lf 14630469718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7305586270103599759372) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 10470121500) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 8634103146174271488052) (lf 12953460911) (lf 12953460911)) (node (lf 99739700883462732043010058) (lf 1103490769752735756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 891809487940616212) (lf 15906726093) (lf 15906726093))) (node (node (lf 15944730714125) (lf 1117002668079775816) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 1026922976333447226) (lf 106115288719541) (lf 106115288719541)) (node (lf 1712209) (lf 1103503965905731626) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7305658335394219212826) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204363) (lf 3211535) (lf 972878685722574886) (lf 1204363)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 131954818023496) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 7305676339897124077576) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112710479126669) (lf 3227975) (lf 7674737351848366751806) (lf 112710479126669)) (node (lf 26391299309580) (lf 9150404814656219037748) (lf 26391299309580) (lf 26391299309580)) (node (lf 98531217821735768226848774) (lf 136354072559706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 7453232280287582666764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10256632915856606773254) (lf 98961818288139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 900819986804178998) (lf 3959857203) (lf 3959857203)) (node (lf 8634058124478226456714) (lf 1103469879702585366) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143666995278) (lf 936859778536783892) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080595991) (lf 125351037157387) (lf 2080595991) (lf 2080595991)) (node (lf 1581241) (lf 7527172407557188288576) (lf 1581241) (lf 1581241)) (node (lf 1080978823360118928) (lf 134706147819630) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 8781559990880253329434) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 999900283755282474) (lf 4630683653)) (node (lf 1368229) (lf 8412526040109193527340) (lf 1368229) (lf 1368229)) (node (lf 1613893) (lf 13690912844) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 7453340364479616499720) (lf 14967070927) (lf 14967070927))) (node (node (lf 647215) (lf 3178841) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8486403092794760036404) (lf 3288719403) (lf 3288719403)) (node (lf 44535120437257) (lf 136355548954736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175112393) (lf 7453367388276404027404) (lf 16175112393) (lf 16175112393))) (node (node (lf 14564139169) (lf 1026922976333217803) (lf 14564139169) (lf 14564139169)) (node (lf 3557179428) (lf 1026920777310191670) (lf 3557179428) (lf 3557179428)) (node (lf 112713566560397) (lf 134702523744288) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7305649325995941199894) (lf 16040943791) (lf 16040943791))) (node (node (lf 1318945) (lf 16643981323) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 9150539929242110165056) (lf 104466155389082) (lf 104466155389082)) (node (lf 1744981) (lf 1103500669920936016) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 891813892027105312) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1630343) (lf 3162407) (lf 7453340386469849055280) (lf 1630343)) (node (lf 1515657) (lf 109962706092076) (lf 1515657) (lf 1515657)) (node (lf 112713432342723) (lf 8634058127770183745620) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 693631310173995020) (lf 15772475619) (lf 15772475619))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9150539922645040398388) (lf 16040452267) (lf 16040452267)) (node (lf 114912455598217) (lf 134702523547656) (lf 114912455598217) (lf 114912455598217)) (node (lf 495454789460115498) (lf 891800691847462932) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 85232590957989897410068490) (lf 954873077803057159) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 7527172404258653405242) (lf 101717107957911) (lf 101717107957911)) (node (lf 6375989323) (lf 1103512761596231716) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 999900282413105174) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422855203) (lf 8486313007608072929308) (lf 3422855203) (lf 3422855203)) (node (lf 106115691372703) (lf 7822338331533634011208) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232775721031) (lf 101164196724744) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753999085790) (lf 7453232293481722200100) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 8191264186018032074788) (lf 286739)) (node (lf 15369281699) (lf 8855337961075482624028) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744825) (lf 1035937872303800392) (lf 141300197744825) (lf 141300197744825)) (node (lf 14564368585) (lf 7674566185375712411656) (lf 14564368585) (lf 14564368585))) (node (node (lf 1663115) (lf 3244351) (lf 909835988728627270) (lf 1663115)) (node (lf 129205167022243) (lf 136350985551916) (lf 129205167022243) (lf 129205167022243)) (node (lf 1630279) (lf 15704342614) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 828747003226963980) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 12013756563) (lf 864785695783780396) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9150639001836842729524) (lf 11879686289) (lf 11879686289)) (node (lf 99740291233317385788735498) (lf 134701180551188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 107764488110100) (lf 16175177901) (lf 16175177901))) (node (node (lf 17594132365324) (lf 1053954470104891403) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526455) (lf 8634058113476532584506) (lf 12953526455) (lf 12953526455)) (node (lf 1513254010252525640) (lf 1103489672657010736) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1859763) (lf 7305703371390492999706) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597587) (lf 3326223) (lf 7453340380972290916390) (lf 1597587)) (node (lf 10847144912193109417990) (lf 136349911810076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6644359235) (lf 8855464086054305038408) (lf 6644359235) (lf 6644359235)) (node (lf 122060489244826) (lf 7453277314084833198088) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 112711552835717) (lf 3162443) (lf 8191246189211708604484) (lf 112711552835717)) (node (lf 97318390292621) (lf 8412553066105004310580) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 9150621008329054142554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 828759097855049740) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10671546515) (lf 1116991672963498036) (lf 10671546515) (lf 10671546515)) (node (lf 12282405043) (lf 8486403093894271664182) (lf 12282405043) (lf 12282405043)) (node (lf 44535388921925) (lf 1103486372377247766) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 972891874627551252) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 5839167571) (lf 1103496270666399806) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 828753601639006240) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074117765) (lf 3277083) (lf 7453367404769078444074) (lf 11074117765)) (node (lf 12416508041) (lf 9150395803058917769260) (lf 12416508041) (lf 12416508041)) (node (lf 55530505150531) (lf 128656551526476) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 7969876220142187741192) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 3342681) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 918833285802065972) (lf 3154468903) (lf 3154468903)) (node (lf 114912455614661) (lf 9150666049822886068324) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712081609) (lf 8191246158425383026700) (lf 16712081609) (lf 16712081609))) (node (node (lf 118759605141654) (lf 900825483422728203) (lf 118759605141654) (lf 118759605141654)) (node (lf 1098979476296319140) (lf 9150566945342316298294) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 130305886822541) (lf 1103496268653133856) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 7305658333195195957270) (lf 1974385) (lf 1974385))) (node (node (lf 1297071879269629980) (lf 1080992560946429963) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 35738356244535) (lf 1116998268757917760) (lf 35738356244535) (lf 35738356244535)) (node (lf 48933972254741) (lf 630578715964833800) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 7453340377673756033056) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1188989884648439812) (lf 3309863) (lf 7674737344151785357360) (lf 1188989884648439812)) (node (lf 58827831877675) (lf 8855337969871575646252) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377182403) (lf 128657088397396) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 765688905285664780) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026940557) (lf 98965106622475) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564335817) (lf 1103492968507588616) (lf 14564335817) (lf 14564335817)) (node (lf 130307900137643) (lf 891802890870751252) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 120407060603027) (lf 109960223178824) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669463) (lf 109963645616186) (lf 135802102669463) (lf 135802102669463)) (node (lf 7449862223) (lf 1103486373450989606) (lf 7449862223) (lf 7449862223)) (node (lf 9445818464107209818288) (lf 7453376400973216923670) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15235063971) (lf 7379517370382741323804) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309487) (lf 8412634141893413404744) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232641470535) (lf 936823494652624904) (lf 52232641470535) (lf 52232641470535)) (node (lf 135255903944894) (lf 7305703376888051138596) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 828759099599880230) (lf 1106053)) (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 8412697192288196706376) (lf 106115288670369) (lf 106115288670369)) (node (lf 1794139) (lf 828752500516749320) (lf 1794139) (lf 1794139))) (node (node (lf 9887652997285959254020) (lf 3178821) (lf 1071965575314260038) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 9150638997438796218412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 56630687899719) (lf 1053967664244621398) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911075) (lf 828750301761896460) (lf 16040911075) (lf 16040911075))) (node (node (lf 29139004465157) (lf 11543085067) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833297) (lf 7379562420672666271798) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410282221763) (lf 134702925594644) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855504637150434525356) (lf 909831583300042772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87971467575436) (lf 14228185172) (lf 87971467575436) (lf 87971467575436)) (node (lf 16711622839) (lf 128655343566906) (lf 16711622839) (lf 16711622839)) (node (lf 114912858317001) (lf 1103500667773452336) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 936849887898239002) (lf 2007269) (lf 2007269)))) (node (node (node (lf 872488965) (lf 3277077) (lf 7969885243834116915238) (lf 872488965)) (node (lf 12282355879) (lf 9150611967044938924060) (lf 12282355879) (lf 12282355879)) (node (lf 14161584323) (lf 8855491107652069310536) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 882806691161735176) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3293515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 7527136372163099492404) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 128658162139236) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 882806691430170636) (lf 15504023753) (lf 15504023753))) (node (node (lf 10805764233) (lf 100061329932299) (lf 10805764233) (lf 10805764233)) (node (lf 12550856883) (lf 112162400469046) (lf 12550856883) (lf 12550856883)) (node (lf 43985633099844) (lf 1103500666028621846) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507192090831) (lf 7305604289999667413014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (node (lf 34088820293658) (lf 8855337980866691924032) (lf 34088820293658) (lf 34088820293658)) (node (lf 5839151123) (lf 1103500669115629636) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 8191102054232423186464) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1105927) (lf 3211553) (lf 8191264189316566958122) (lf 1105927)) (node (lf 11879620745) (lf 7379535393577343860780) (lf 11879620745) (lf 11879620745)) (node (lf 55531042054213) (lf 9150639015030982262860) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 8191246156226359771144) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433739) (lf 3277151) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 8633995059783214399540) (lf 7449468967) (lf 7449468967)) (node (lf 119311039013063) (lf 134699301371912) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117024664420122824) (lf 891795194289242132) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1269787) (lf 981890281211904064) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 1062962225558880396) (lf 1103478676735262756) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129789599792) (lf 7453250300183650320406) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12953329823) (lf 8412490002516081475612) (lf 12953329823) (lf 12953329823)) (node (lf 34638576148527) (lf 128655746220096) (lf 34638576148527) (lf 34638576148527)) (node (lf 48384216432660) (lf 828739306377019400) (lf 48384216432660) (lf 48384216432660)) (node (lf 17249001663) (lf 7674737335355692335136) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13490004101) (lf 3244331) (lf 8191264192615101841456) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377215173) (lf 8634103163766457532500) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778798116) (lf 882782497342128140) (lf 6778798116) (lf 6778798116))) (node (node (lf 11879587985) (lf 116557292929035) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 8855419039062914973748) (lf 62126769446957) (lf 62126769446957)) (node (lf 7969930299079227113608) (lf 1103512759717183496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 129207851638955) (lf 882796790993436692) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 120409073868947) (lf 13422911560) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 8855337977568157040698) (lf 105015642742935) (lf 105015642742935)) (node (lf 16040730831) (lf 1103496269055787046) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 12013887651) (lf 8633895967397272535068) (lf 12013887651) (lf 12013887651)) (node (lf 12819292335) (lf 9150503904843137646664) (lf 12819292335) (lf 12819292335)) (node (lf 65426780905495) (lf 828744803935240200) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018097) (lf 909828290805055524) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 7969849213937586257956) (lf 286725)) (node (lf 55528894275619) (lf 105563585773596) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362584112) (lf 8486457146985404858440) (lf 4362584112) (lf 4362584112)) (node (lf 66526426882133) (lf 828747002958528520) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 106507) (lf 3211569) (lf 909831590682116158) (lf 106507)) (node (lf 129204361732267) (lf 1026915279752052780) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377182341) (lf 9150621005030519259220) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 999876089398591500) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 864776899690758172) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 131953475846196) (lf 11879702701) (lf 11879702701)) (node (lf 58829040083011) (lf 134702523580428) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071985919098699946) (lf 909820588183601172) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1286173) (lf 1035937874518523976) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 8855392020763685584954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16040714439) (lf 1103486373719425066) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 7305649328194964455450) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204359) (lf 3293453) (lf 891813892429758502) (lf 1204359)) (node (lf 125905692565637) (lf 1116978477548617756) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231119008) (lf 125357748158536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 51683154018330) (lf 7453232278088559411208) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 86321394720901) (lf 3342661) (lf 1071975470918910040) (lf 86321394720901)) (node (lf 24741897609229) (lf 8043600170231632674868) (lf 24741897609229) (lf 24741897609229)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 7453223273088327909388) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645083369476) (lf 1116987274916986924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8855301943827497320592) (lf 9150449851752004452406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 129207314768067) (lf 134704670638100) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 936857579513495572) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214846487) (lf 119855827861590) (lf 2214846487) (lf 2214846487)) (node (lf 1515701) (lf 9150620990736868098106) (lf 1515701) (lf 1515701)) (node (lf 1080978823360118984) (lf 134704134553680) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121147479) (lf 7674737332057157451802) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 2483134469) (lf 3227927) (lf 891813892698193962) (lf 2483134469)) (node (lf 11879637157) (lf 9150666010240467468316) (lf 11879637157) (lf 11879637157)) (node (lf 14161633475) (lf 8634031101774372962380) (lf 14161633475) (lf 14161633475)) (node (lf 1576312102422429726) (lf 999900281473581064) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 385031) (lf 3260753) (lf 385031) (lf 385031)) (node (lf 1062944631225090188) (lf 8043681235024925491252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120453641) (lf 136354877866086) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 1071957875780075532) (lf 2040039) (lf 2040039))) (node (node (lf 14564139159) (lf 864793392365174842) (lf 14564139159) (lf 14564139159)) (node (lf 6863008549520194945170) (lf 8634031089679745056822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306155323595) (lf 1103472079396962336) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943847) (lf 7453205264187376533526) (lf 16040943847) (lf 16040943847))) (node (node (lf 12819095703) (lf 16107233392) (lf 12819095703) (lf 12819095703)) (node (lf 102816351084699) (lf 116561118134336) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569923) (lf 1103496271471706186) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 7305703374689027883040) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1122439) (lf 3195173) (lf 936849889374634032) (lf 1122439)) (node (lf 12416589961) (lf 7822320301741961707564) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 1053958868151484500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 7969930263337716285448) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8486457135990288580660) (lf 16040468655) (lf 16040468655)) (node (lf 13490512009) (lf 1103473177297993736) (lf 13490512009) (lf 13490512009)) (node (lf 60480320978986) (lf 909811792090447892) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 85231410240267290920763402) (lf 1116998269764829248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376005711) (lf 1103496268921569316) (lf 6376005711) (lf 6376005711)) (node (lf 16175194289) (lf 909828289865531414) (lf 16175194289) (lf 16175194289))) (node (node (lf 1335331) (lf 7527082315773431414812) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 9150611986836148224064) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 134154915848388) (lf 720650709317615624) (lf 134154915848388) (lf 134154915848388)) (node (lf 16577847487) (lf 7969930276531855818784) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7969885242734605287460) (lf 155659)) (node (lf 10773348923200854310916) (lf 109961632350236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362469408) (lf 981894675970048072) (lf 4362469408) (lf 4362469408)) (node (lf 1549304248486510664) (lf 828750301493461000) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 1155211) (lf 3326257) (lf 909834889216999492) (lf 1155211)) (node (lf 102816082649251) (lf 125355869110316) (lf 102816082649251) (lf 102816082649251)) (node (lf 8412670170696942895236) (lf 1117012562409111638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 56631493189671) (lf 7453160222693544607756) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10403111059) (lf 1026906486007955484) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 9150611980239078457396) (lf 16174686383) (lf 16174686383)) (node (lf 99740291179273090748661770) (lf 1103500665357533196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 909823886718533652) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888187405) (lf 13691347020) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 1053944574500323386) (lf 12416639157) (lf 12416639157)) (node (lf 62127843434573) (lf 1103512761998884906) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 7453232287984164061210) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335435) (lf 3244303) (lf 999900283486847014) (lf 1335435)) (node (lf 56628540203047) (lf 126454307012636) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 136352864600136) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 7453250292487068925960) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552868493) (lf 3260743) (lf 7674755366246876266558) (lf 112711552868493)) (node (lf 24741830492172) (lf 7379535397975390371892) (lf 24741830492172) (lf 24741830492172)) (node (lf 98531217821735768159698950) (lf 8486529214475047567450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 828755799320117260) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777031044682629126) (lf 12080701492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187619) (lf 8043681236124437119030) (lf 3557187619) (lf 3557187619)) (node (lf 8634058123378647646346) (lf 1103472078725873686) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143666995246) (lf 972888576092618772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 4228112411) (lf 126452897726550) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 7822320312737077985344) (lf 16711688377) (lf 16711688377)) (node (lf 1080978823360086160) (lf 1103489673596534846) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986667575) (lf 828752502127362080) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 1071957877793341482) (lf 4630814725)) (node (lf 12416589991) (lf 8486313016404165951532) (lf 12416589991) (lf 12416589991)) (node (lf 42336097181763) (lf 1117004865827684428) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070879) (lf 7969849198544423469064) (lf 14967070879) (lf 14967070879))) (node (node (lf 9961593105864873558022) (lf 3211609) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3288719399) (lf 8855337974269622157364) (lf 3288719399) (lf 3288719399)) (node (lf 48933166948361) (lf 8855473108646722584676) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974501) (lf 7453376395475658784780) (lf 1974501) (lf 1974501))) (node (node (lf 14564139145) (lf 1053944576715079738) (lf 14564139145) (lf 14564139145)) (node (lf 3557179412) (lf 1035927976699150390) (lf 3557179412) (lf 3557179412)) (node (lf 130305886871693) (lf 1103489671583268896) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 7453223278585886048278) (lf 16040911055) (lf 16040911055))) (node (node (lf 35736342749213) (lf 16644137080) (lf 35736342749213) (lf 35736342749213)) (node (lf 102816283967642) (lf 12885606464) (lf 102816283967642) (lf 102816283967642)) (node (lf 48933972369477) (lf 1103503968992739416) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812229816) (lf 909828290536620064) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1122313) (lf 3211559) (lf 7969849220534656024624) (lf 1122313)) (node (lf 828759099600830600) (lf 8412616112101741101100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111478853827) (lf 9150566961834990714964) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 720652908340871180) (lf 15504007363) (lf 15504007363))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 12080300084) (lf 12819226791) (lf 12819226791)) (node (lf 14564270277) (lf 1103486371437723656) (lf 14564270277) (lf 14564270277)) (node (lf 131407546245323) (lf 909815090625380372) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 102815008792731) (lf 954873081225707592) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 7822320309438543102010) (lf 105015777091751) (lf 105015777091751)) (node (lf 7449731147) (lf 1103475378334548006) (lf 7449731147) (lf 7449731147)) (node (lf 17248952529) (lf 7453340372176197894166) (lf 17248952529) (lf 17248952529))) (node (node (lf 2886000675) (lf 8633886960198017777692) (lf 2886000675) (lf 2886000675)) (node (lf 12953575607) (lf 918844280918343752) (lf 12953575607) (lf 12953575607)) (node (lf 52232775720983) (lf 882780298318872584) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753999085758) (lf 828755800930730020) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 8781559996377811468324) (lf 548883)) (node (lf 125905692565667) (lf 9150485866255372320796) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691323553) (lf 1080973869248593992) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711885013) (lf 7969714090555602108424) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155085) (lf 3277119) (lf 936857586492899398) (lf 1155085)) (node (lf 6862972516324592599178) (lf 9150611975841031946284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435608825923) (lf 16107044950) (lf 43435608825923) (lf 43435608825923)) (node (lf 531485236082262086) (lf 7010456379322219577356) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 9150666023434607001652) (lf 16174686381) (lf 16174686381)) (node (lf 113813212455107) (lf 134701314785300) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 108863999754260) (lf 15906676941) (lf 15906676941))) (node (node (lf 88521223397517) (lf 1080976068271767563) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 9150566947541339553850) (lf 12953526455) (lf 12953526455)) (node (lf 12396716465226540220488) (lf 1103490772168654896) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1728691) (lf 7453277323980437848090) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597603) (lf 3178773) (lf 7305793449980110340134) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8486529180390187106332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 3615931174303144902723) (lf 9150611991234194735176) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 122060489179290) (lf 7969786148149640167432) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 112711552966797) (lf 3195211) (lf 7969930296323065118788) (lf 112711552966797)) (node (lf 95119232770189) (lf 8633913994989921583156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 9150639022727563657306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 7305703363693911605260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12282159251) (lf 900819985864507399) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 8633977046484216512566) (lf 12550840499) (lf 12550840499)) (node (lf 44535388921869) (lf 1103490770423824406) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 999913472794427412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 8412616123096857378880) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107603027) (lf 1103500668712976446) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7305658338692754096160) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221601413) (lf 3293467) (lf 7453376411968333201450) (lf 13221601413)) (node (lf 1515687) (lf 7379517379178834346028) (lf 1515687) (lf 1515687)) (node (lf 55531042021443) (lf 136353133035596) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 7453376393276635529224) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433745) (lf 3162463) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 112162266251316) (lf 4228243499) (lf 4228243499)) (node (lf 119310502125765) (lf 9150639029324633423974) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040049) (lf 7969903243938975268876) (lf 2040049) (lf 2040049))) (node (node (lf 118759605059720) (lf 918839882200645643) (lf 118759605059720) (lf 118759605059720)) (node (lf 134152768102578) (lf 125356540198966) (lf 134152768102578) (lf 134152768102578)) (node (lf 1062963875027697860) (lf 1103500666699710496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856716849) (lf 7453232285785140805654) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 158333969637406) (lf 1117021359777448042) (lf 158333969637406) (lf 158333969637406)) (node (lf 35738356244527) (lf 119859653066816) (lf 35738356244527) (lf 35738356244527)) (node (lf 48384216547396) (lf 6051162634893771505672) (lf 48384216547396) (lf 48384216547396)) (node (lf 17181868268) (lf 7305793446681575456800) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 145140366778374) (lf 3326247) (lf 7969885249331675054128) (lf 145140366778374)) (node (lf 58827831894059) (lf 9150485875051465343020) (lf 58827831894059) (lf 58827831894059)) (node (lf 117111747322053) (lf 131955623329876) (lf 117111747322053) (lf 117111747322053)) (node (lf 8634112179769926238370) (lf 792710503452540940) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805715081) (lf 100064618266635) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 119311039013001) (lf 1103496267042521096) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411962059) (lf 909817289648668692) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 120409073885339) (lf 13422362631) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 8412616119798322495546) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027448523) (lf 1103489671985922086) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7674737329858134196246) (lf 974947) (lf 974947))) (node (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 8486421118188385828936) (lf 12819325111) (lf 12819325111)) (node (lf 47834326425623) (lf 972852292208459784) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 7453277329477995986980) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 7305703377987562766374) (lf 1138821)) (node (lf 15369347237) (lf 116558702215196) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695649) (lf 8486484168583169130568) (lf 141300197695649) (lf 141300197695649)) (node (lf 52232909840411) (lf 7305649318299359805448) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 9887797112474035109892) (lf 3195205) (lf 936859785516154954) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 9150666019036560490540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834057990211) (lf 1117018059967332438) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007367) (lf 7010483400919983849484) (lf 15504007367) (lf 15504007367))) (node (node (lf 46732801187861) (lf 1026915279751708683) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 7527136373262611120182) (lf 12953460881) (lf 12953460881)) (node (lf 129206375243971) (lf 134703328296980) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 936853181466918932) (lf 1957999) (lf 1957999))) (node (node (lf 10537353356) (lf 14228217940) (lf 10537353356) (lf 10537353356)) (node (lf 16711622839) (lf 136351925076026) (lf 16711622839) (lf 16711622839)) (node (lf 132505178595533) (lf 134702926594110) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007253) (lf 999900282681540634) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1409359877) (lf 3293461) (lf 828759099868315690) (lf 1409359877)) (node (lf 15503581351) (lf 8634112140179386712092) (lf 15503581351) (lf 15503581351)) (node (lf 15235326147) (lf 9150639012831959007304) (lf 15235326147) (lf 15235326147)) (node (lf 52232909938767) (lf 891813890416492552) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7527046286980976582794) (lf 3342667) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 105565196386356) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 131956697071716) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 891813890684928012) (lf 1892581) (lf 1892581))) (node (node (lf 12416458903) (lf 12214919222) (lf 12416458903) (lf 12416458903)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 43985633099788) (lf 1103503964563554326) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507192090799) (lf 7453178242589612261398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966595743) (lf 15435874315) (lf 14966595743) (lf 14966595743)) (node (lf 32438948806682) (lf 9150485886046581620800) (lf 32438948806682) (lf 32438948806682)) (node (lf 6107586627) (lf 1103512763743715396) (lf 6107586627) (lf 6107586627)) (node (lf 8121139288) (lf 828755800662294560) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 73735) (lf 3244321) (lf 8781559999676346351658) (lf 73735)) (node (lf 1450149) (lf 9150422824656682041388) (lf 1450149) (lf 1450149)) (node (lf 55531042086981) (lf 9150666036628746534988) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 7674755336560062316552) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695883) (lf 3318163) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 9150503893848021368884) (lf 7449600047) (lf 7449600047)) (node (lf 14027399367) (lf 1103464381204840456) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 909809593067159572) (lf 1925227) (lf 1925227))) (node (node (lf 50031738724379) (lf 12886007872) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 8486529194683838267446) (lf 34638307680295) (lf 34638307680295)) (node (lf 1062963875027648652) (lf 134702523777060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7583957040) (lf 7305703369191469744150) (lf 7583957040) (lf 7583957040))) (node (node (lf 10805813393) (lf 8486276978811053899804) (lf 10805813393) (lf 10805813393)) (node (lf 34638576148511) (lf 131954281152576) (lf 34638576148511) (lf 34638576148511)) (node (lf 119311307530437) (lf 7305541231908302716936) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248936159) (lf 7969885240535582031904) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1187977) (lf 3260715) (lf 8781560002974881234992) (lf 1187977)) (node (lf 90068884532267570048622602) (lf 8634031084182186917932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117111478853765) (lf 8855464092651374805076) (lf 117111478853765) (lf 117111478853765)) (node (lf 55531914428452) (lf 891789696731086860) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 14027071633) (lf 9060401163) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430828) (lf 9150566944242804670516) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1663051) (lf 134699569807372) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 891803990382395412) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6862900449933387776138) (lf 1026930672914726919) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 9150485882748046737466) (lf 135802505322647) (lf 135802505322647)) (node (lf 13893198023) (lf 1103500667102363686) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 828750302701420570) (lf 811059) (lf 811059))) (node (node (lf 15235113123) (lf 9150404801462079504412) (lf 15235113123) (lf 15235113123)) (node (lf 12819292319) (lf 954873077937373256) (lf 12819292319) (lf 12819292319)) (node (lf 4353854988144777773126) (lf 7305586267904576503816) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 17249018049) (lf 936849888569327652) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p42178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e01b8490a3d347a414050df8126437a940c6210f0549fe2c286baa4fb018c119527b880a459a93cc567019d20c641880cea4ef04042bc80eca4eb16e487052738b6a1e0a938c10124df15ec07651bfa37e0282936c30d01d949ae18780eca4d3048c41ec8e51079499e3ab8596a4cb10140e852638116475a91cc8a91025203e02f808d101e48e2930c39b0705497e32d86e6a40f481c0eb522f886648ba92ec00700e146768ce80cea4b70b548b452598202495292bc8ab116f23bc45b525581260b84076452d812a14b2925c05f019e20ac476881300ea001c8b6519f863a03b2456c0cf233e04ba417c0cf105620bc47688eb102622b492584a68a630254298525380d60b8c0765251899a1652927c077249b47740eb5247835e0224923524b801201d2502c405140949261b1917ca48f0434922c36323ad490e140801502cd49063d78782a47f00f4050523da3b621f291cc56300be10cc91c523b80be48e626384a8a46f23042cb52358b4a03b241ac835019d48ce067882b11da204c03a523180be04ba917c6e30a2948b68ed88c4a4570ee43c152299056033a2fac5f50f0545b68b68232a3ff47fc43a522380be488a913d1db111112ce21c84b2a44b017c03b5223808201c2910c2cf22f9487e02f9190a43b1014181517d80be46b446f887504620054003917ca35b017c40d884b235946768ce8234912f239444b5181819e46040eb51838036033c8c18806a437237c44051878126461a90cc0eb0b5d228647588a0a42f07c416248b3913622ca90ac8df10ad46fe8df80cea42720b40675185876e033c8c28166a1e3033c2cd90f1105548468ee81d0a41f017c04e8073241b476c411520b821a04b213dc3b704f54826045827aa40f468442f520591ca21fa901c8cb113620a2900c88123ff237c41351fd811e03cc15d91caa3f7137c2d548339066033a88ec32d069d21e643c911d05fd47e619683bea38f07bc8e39168a3ef0e5421251f5848e0e0a8f9c25f084920e641c88ef102947c619683bca3df15f407651ed81de46628f5c32d069947a6067918310f5479e4768878a3cb072c07651e388060c0a8f0c08b019e46748b451df91d621c28eec85f23b723ac40b51d9831207428e7c063239d475e03080cf233e04ca8eac43b0abd474e13182c2a3a321ec8d38300a39f00fc038482191de20828b2d165060147364158879019e058c14051cb80aa02e28e4c08b00c607bc8d891c784fa21bc8e2c8ef10f546768ce8870a387018c8d851c1834a062c067809f237f20ac476881ea37b0aa41805199811e014405c481180a2067a407c8b3019e204441a480590da21d4402880f102622c48cc51bb905e033a8ccd19900e946e606784a9105e46de47588aca36b21b48d851b390ea237c45851b183de08ca8d7c10d233546b60388005025946ae04e82ff235320848d3c8ef110d469604a91a38aee03b28cdd19b019d46864758846a33f211c8cec8eb105d466e418911302592236407888ca3330024254519791da210a8cac06122fd464e0308041232301c48b1c0cf22c6204a8c7c8e510a945e68bc886ca31b06b4096518b91da21b28c4c8ef10a1461e0f8829e915323b4454518590a2460e477882ca303458c42d41838122060a8bfc0cf1056201442d81d2909321244728872a2fb04b4038917b908645e64768812a2ef0744091917590ba45ce4778838a2d7024c8b55105812a44128b8c80f10e945be32b86e4a2db21d4067880f106545ae175829a830b02440c2516983de08c20c2c10f0309459e17f9165819e22148b1c8ed1055458630187bea2bf02440c2515d8f4a1f028adc7f90e821fba0fdc1f903f61e628acc1e3063e10aa8abc0ad0abd45563d287bea29f1e848a7515385ee101a8a8c0ff03c917fe3d5849d0bfd453e19a8356a29b1ed43cd87ff07321f3a8a5c79b066e0eac1ab514983be066a8a3c5b90c4945161d391438f3e0cdc1ab51418b4a1dd289fc7b10fdd44f61e583cd06860a62188c325062203b289dc7610fad44e601980350ced44de0ff82ed053144d61758296a2670ba414c51318e2e12042ab512f88ca006c44e88ed100516c638685210aad169e2d380d90b6144b6302912b8b6a175a894c021006a122a893c3cb079e024c0f882eb053144961f583caa1db11048765123812a15fc2208530a2431e841d08354a23f21b488ec8ed1109446e06a80d90ca122464768890a2331fec3eb511780da12ca88ac8af222723944245111896a443e34f86a90f31443619b8354a217037c0728038a21307cc0fa8798a20f01b42bf84b2a20b160429851038b1203b2880c57b21ff06fc32850fd8ac6166246bc8ed11ad43ee06980e103c943e63cd87b10f9d43de2bd85aea1eb039c0f250f38b2a22a4878c8ed118143be3d887b70db943b604a857f0a5143a604a843b21d143ae2bc806d09aa10e425a50e58af24392874c5450aee14a2873c57909c212ca872c4e10b5d438e3c487d6a1c3142431150df85da0a6a86ec1f7052d436e38d87d6a1b31e5c3c781c103860e1286bc5090c51435608b819aa1a7045c0c050d198ee181c64b47c38f521f0a867c5c30b8a00e2866c77b0699432e17e875ea1930ccc1ea83baa18f07dc1748244a18b16e431150c3979e18245da50c19696182459850bf85fa0aaa85ec59318ad) (q (ReplayFast.packedGroup 6 0x21864728860900f23bc403486791de227a406c8ef10cd006e406801a9017202c00d48099012006a403c8070035200e401801a80e3017c0385133876e06bc16b83e0a21b017c0d2803f031201c2883c06324b5439e08680612319033e0d280cea1cb024c89b50dd812644ca869c0932269431e03690e6a15303ec872506d81fe43da294c0950a51030604780c0817b023c05e43598f420d62295c0950a5514be04a852e848b01ac122429f81260a7a14bc093052d0a6604982988537024c14d50518126437214ec0930539178e3cf85e2896b01b425a413b80d204ea05dc08f017502e604780b8817f023c05f468b8f3a1a2a2f3c79f0bcd17863cf85e08bcb1e7c2f243578f420d5a1adc7a106b50d563d083548f9f1e6c3e750358122434a0c0c091030105fe048817e896f01b425b44b980da12e27f6c7a122193e86220910690f301ac863407785e647ba03ac07700ea40d483690a91faa3e8482891691c9a213c78e486d90f209f2427c1a503de022416780630212062401f91cf102623b4401884f10da006c7f680cea2d3050c84350a9827e421a7f6c169236245a432e85bf07723bbe3d6878291271c5c3eb48818cd2112a038d21100e1205e43e88eb102e473a24ccdf3031a378203ac07700ea3e5c8109043011206bc1db82db03de0a0444088df10ae419409f8fc91e1e033e04481090312059a03acfed00ee01d47c9901b1c5e06bc0678fc3080a1264783487b89a2493a438c673007120b62a885aa8933062490891ce819f04fc82440759fda01dc854849900ea382c7c280cf1dcd01d60f7808b05a201a41db8075050221ec4778893076e06bc1688eee89330b447c78fb9035e0edc20291991e01033e20281a9249a473a03ac2d1011607bc1db828110f623bc416887d11d621c440b8809035e018c08490af0312384c01f80cf2362006c03a85610d1a10b424c84bd096a3f6a777d2151ddd46660c4885103a142a604582d11fda01dc85481ef027e4664475887d05020edc7cd5199902e39048e78f18a15301dc09f90289fdb3fb413690649fdb01dc7f690a905a2022c0f7813d2332471c74d8f85054a09f443d88ef110e469a8e3c1ef05a2050c7608fcf054a062c8e351cba396062c0c48e80a3973a8c0c68eeea38f022c1db82811102237c41390af000a02728d3c2d1234d46668cc826d1f3546660f7808b05a20edc1409199215e04241368f18a33303bc0c39199054209b443d88ef110e0b447e791a7880a0bfa857c08b035e0edc94c81669fdb406c7c7813d1f7210141db82d11fda40a2428c08b10c2217447288ef10fe21449214fed811609847f681eb054621e414044b3a34e21ea03bc077096642ba8dad00504c2421a857c26d210d12ce2598f972042410c7b08089035e0edc16d81ef06c64a8414044b3889e12cc854c26d2091215638d855689670b442598f3f06c607bc045806322d221c4475887d04fa0a8c7c482611f3512ce0f7808b05a20edc140887d11d621c403182d122d209b49474497835e018c1b1920a889f09b48144077889e125c81a906d1f4241447268f6f096601dc78e44bb902e23ac42f81d2846742bc43d4077821a07bc04482cf00c600fc8e7881311da200c43691cd003608cc2b0842d094242ac0368076896721547ea91c703123c7203bc06300ee12ec409868d11da46d203bc07100ee010c25e84b3215120ae93c8567105623b442d88c103ae0bf42cc51c7821a06b4044816910a242be477885d03a5215608681ad03de0224167885504fa21f44758817239e3c7242ac0f10112023c15082a3200a3c7402a91cf0172204c0c388ed109e05a2421c0892535125e22790af2042406c7138f8f1eae0b4404583b7035e0434421928f10aa05b40b384971f7210148e3887b11de224c1f151c781160b4414081eb108f098c7f64497830e017c04582d101e2471c43e88eb108e125c862812e892f017c1688496a38f022c047828104fe07ac15091cb1fd9125e43e887b11d623bc423882d092e04ba42ac05f076e022c168885310aa23ac472881710fe471a8d6c05f00e1210e0d7805f076e0b44905884311da204c02f808b235a237c44091c7a4ba0a02857c2db215e0d8c79f8e011eba02241db81ef050221f44758817238d485620283e2a38f473c76f50af85b642bc7058f3f036645f2227c44f238e4854810901b1c4e3e3c75682d101160edc01e82a504fe220446f8827013a0634780521586c6485479f51c7889e471c2278089035e42bc810901b1d5a0b441db82a504fe4a8643d88ef11260f9a94fc42d09421a342b0929da0e64a5e03684baa15f0b6c0318089215e0edc0f7828110fa23ac4389168a15f0b6c0d792971eb9125e31f80ce889f40d48368fa120a239347b78ecb00c60b3c04481ef035a043401e82a504fa472443e887b11021a3447588ef11be202440b882d110e209c00d8075019e0c04050844f092e164485490ab21d642ba8e3cf8f1f2e3a6c7c9806305b6021c15291c6a53705b494cd20505014a5e8be8e2ea52b1c3c16252938e764a463fc87f2a40b481442a52158112018c16d83631c023d7474783b703de00f4140887d11d6205c038489991be226243ad21510e94a3e81483631ecd22fe44d88bea51b23b4427528b810e0aa4023809ca513041c0965287865a1e0a942c1bb01d9) (ReplayFast.packedGroup 6 0x15a407682f320bd21b640b844f1e0221b2798c5d5024921b60d281ef059a09f443f88611e663c62434c5670ad221a222bc075089e115c40b48638fc61f5a22bc1a503de0b3422b80ef01ea37cc72f818902124b4c431445790da115a119c1a5046521b604781a503de018c166808b00a2050c0a78f3104fa0a8415180b9017a061c1308ef72026042443690110aa2402402685d5024a20dc8c588e31006470c2b0842d09424b0a436c2a1017a14cc1518063059a022c415886d202a1fac80b4f3180ce069403182cd011621f443f91c52342477c4309213238615843468f311e663cbc76f810d025e17cc79284e109713cc60d28f311e6706240e94f318ac23cb42b385691e623ccc0e592a690c7035406b81a500c60b3404591e30802100c0e8885b10c6238c3ab856710d1478e1ae837125523802431c0d501ae0b34431885b111a478c96c4e21a576100222bcdf30312042422b8e209cc310e494b486d83de018c166808b0ad21d5c41992ad243614cc13e82a10179205e22781ef011601d41e9881710da398296ed1ad007a3b0296cc1ef2316479c76bc23105020d741da840090db205c436844f25b207bc03182cd011604fc0a692c5054a3a047478ed7021200fc8e781ad1026238c8cb918b1006158409791c3085a17cc96dc68d252e3b3a962c1ef059a239413e868d10fa476c96252d983de0b347608f19054a473c91e827ca5ab18740c38168902f205c43692d51f9d4b5e3469296a5ab48bc1318fb2a5a70ed4968c167240a0a02967c3b502cd205e436844f102e01d2966c07322f2441a964d1db00e54b1e21c84b4902f4b1c40b8055245e03c496452cb89a248fa964c1ef059a3c6408491cf007e204c40a91e722e609f414082a10172061c95e52c7902e015407881ef059a104c09f814d258e21bc8b891c5103609f48e792251e460a8479784d1017a154479652c7a45e03c40de81ef00c60b34045823123860d7434692c5102620548f3917304fa0a0415083b5017210040c382f3258e042401f92bca58f4a3476f8f33035a043447181690ad215d430e8f2d22023cc2962d1cf244a3c8c79784d109923cb48758f24902f48bc7fe922f01e207bc03182cd011604fc96088171dee3d3c0c382a10212473c01f81ad0172204c40188e3004a015c8c585612012470c21792c38d1a4a5c8054f23a39e46b40218f22a58307bc166881705463bdc08491cf007e204c40a91e722e64afe14092bda3d6048a40bc1ef059a48a413e88171ded4aee17987eca57310bc25452b78fc21c0a95ac3b5256703ac200524f8e1e0b0a730cea3054a493a436c86d1cc2384a8e8c2cd23a209f222bc1ef059a0a8c472845704f939861368fce90db113c03a886d1cc23902958c43909b2123a957c8c10b2939866f98e61054638861318e20a55b238c4608598a5571c343eb4e61821207bc03182cd0116239413e887d238a486c8d08887060204fc0a68e011cc206b409788330bde1c9c434ce630fd6399222bc1ef10fa21a441d921b00c6022c22b486da55621b2780c2a31e014aae151826d1e014aa6883884921cd4a9e17980ec90db01d4436844e9e0309947fe44578096006c10781250cba115c33d486d83de022c43683d30811389e344848e908f0ed42018400889f211c7dc844f1e02389a952c03d013a48869108822a537476c9124f01a5363c02951c0f50aa202f2950c439091d48a60f5804124514a6e0d2929983124a2601f9279897646b293bc86103a5496e02381eb1eaf0274900827c908f01d47ab884720513ab62b885ed094d211e1e98ead24b6211a92ed23d00e5496e15281cd011607ac927c40910d9493621f843d0f310afe02a82bf0aaa02f2923c1b111c5490e8d6917b21cd3d5e7ab9028a47f1d5c2b48596a4771fdc87c4f57889e389c03a922f1e02104c07881bd027e3d5c91d818703c948ee01f8109035a46b44098815232e45cc096812324630cac1a6522f859a010415181eb245309f443e9221a3b646b290ec20d242b21a443e4389831a0e228d5c047055246aa908c0ff0b51483e8b191cea417164c29e51cd8b6e472622c85d6a38f138c25c4389821242ba1c0c3810f220e228d9d1b3095146560d8919490f7017c43d486d859a21b28d5c087235546fe04391bea2db018c8b6519d80c64672888c06d2221203e2b5880e900b01944025193834e464a857c2d7215d09ee045827aa363159c2cd519985a248728c6c08d245d45a616d9246a26f021c9075135834e4a22477c06d24ed23b60d3923091d7069c91048e98aca48ea473c087247d239616a91c880e7017c03941678112059a118c0630461028604380a0814b021c052427d811609f20b4c08902d105b6044816c8957019425544a980ca12a204ec0870139143e046850e894f019425344af80ca12ba256c065095905ae044816a846f018c11b423580c608d2099c061026504be030812e82630184098412d80c204b2286c08d0a19144604685108a270234289409f810e027a051c08701450a0604582808a2b023428a427f811609fa404c8eb1011234647588d090d323ac434483b91d620ea471c8ed2451200e476880291c323b447148b591da22d244dc89b11d1237e44d88e091ab226c46a48cb9136232a453c89b114d237646f88e690d7237c43548d391ca237244fc8e511a5))) (q (ReplayFast.packedGroup 6 0x41e416a803b061203e407980fd1c1639347098de11faa0edc0c58850861300ec18483899c16099c7cd4309a0f20b5401d830907123f5424c90af05aa38bc12e82671ff9126604b91ca871307bc24c8f671c9a0e246f94f6785aa38bc95391b48933025c24c8f67254f0b540f783b7050221f48ef813d04ce4a3c88350af9c9a384c1db885190a2074a184c30920f207bc9538e4d215e04246f952a7861241e401d8267210e07bc85781091e310c2601d830904d64a7a7b3c267210d0c26184818720f20b540f7808b00c63d9c7268de1076e06bc047828110fa47148d09213092e1584700928580d24a127b3d07905aa07bc01d8f671d960edc140887d2342125c09e8e8e9ecf0b540f791ed054209f443e91a1027a099c84384971ecd4a760d781ad1edd0c260c3803b06124a7c8e5818725393f560d781a51fa94a7e70981891be50c2601d830921e94a7618391ec86130c2420e8ec123da39023b9c533013d1db63b9876d0fad496e16c91baa48703ac2d4522f8e261f5a90ac1cb0801483e8868813235a001400390aea21b0edc16b928d23ce41ec00a8280a207105c17280f300aa0aec05e832721d71c4c83ec7f90fad41ee1db81af02cd41e6814907384d200ea838c33d079d419617281cb24e1417e0e58f8ea0bb07ac13e9215041d416e3368704a0ab10bc25340758e7a03b201dc03b00ea419203bc1c700d201da821c68d0969406e0e9809f202f208442e4075807601d48244fc9a49a123a7e1c03d031601c27cbc37f06f21e627c9c585252d3e3e17991029e47161425c4f0f8cce1c12783c09d02463c0641d88229d731c243824e35834a062c0e9481789da16a203ac03b00ea3e6a22bd225089f48b42ca4075902e113c01d807508ae3902436c439109f161488b4457909e3c6203ac86d007700ec03a8457204138be153925a88af410c7cb8eb904da38d422b8f0e90f741f40914457831a042401e81ef05aa46b4409881523ce45cc13e8281054e4af203ac03b00ea113c16784571c5e3e4c74d81ef054a09f443e91db04da21ea773c18f008a3b9a717ce2f1e463acc01e818b07a646b44098815251a45cc78381091e013c8e16781ef1f1e00f47914f8fa45e098c7534f858af24b127abc1ef00c646b440991972316238c40188ed2386158421684a525b538be7ab826d1c5d3d7629d809e9eaf07bc167826d1bc20a940c5823304f93c8e0c58ee7854a3d5a22bc44f059e00ec22b8f931d363e140f782a504fa21f48ed814910f7382c251c03d2359115e227803b00ea205c7598fc304da38bc1678457027e3d7222bc03d235a20548b98813232e022403181ad021a490c09788e306c23b9c82d8f2303d23c1c0c6834d0245113e7c7844f203500ee03a826d08ae40847cb90431c6a128c7e4887b007641e27fbc579222d00ee0d2808905aa07bc1e9803b235a204c8c591e7220e470c14083330f5a0dac044810d1fed00ee07a82d503de018c01d804320e2154405e82a104fa239443e91c50d1a476c90990eb244a126c8394ff785aa07bc03191ad1026462c4718803253e470a43dc1a5011e3fdc7b081c71e1e00fc0d2808905aa44348d68403102621ec06b92d89fef043404490170082098c7fb501785aa07bc03191ad1026462c4718803238615842b2842d20a9128e7cb9043027e3d84787803f09453cbe09791131015128e04481ad1e5e043420981bd05aa07bc03192a906ba405c0398813232e462c96c8803025e470c075842d09464156346929ca02f104c0de8d99097a405c0c392d1256a3cfa80bd055029a015c80b4f3f8ede3cfa82ac0f1017605342a89017a0f6133c83850138af216a279fc0f10b5d1dbe3b7876b0fad3cbe20980f1037a023c83c887b85aa018c8d6881325b2238c071901288af09b403a8457203638bc43d8f069e4715848c5806324fa1a342529057252e43ac21690550086200a43dcf9307a6042401f887b1f8606248e78813102a4a348b98f01819e048c77bc32d077521ee43d905b01ea3e4c0848089059e018c04781bd082604fc7ae81ad239e204c94688e31dee417c2ba905d22024b540f24ef78ac20bcc076806d0fd6415c2b8905c90f73e4c04482cf00c621ec7e181a5239e204c4718ee78ad2159c82f87eb20b921ee7c98089059e018c04780f110f604fc7ae81ad241d21ee780856500da415a22bd01704da01d41e98ee708ae03d477b4415882a1f5a22bc26d08ae4aec70544579e7e03c4953901704da01d422b92d3034a035406b82cd257e3c8c0948f2f10f6134420191c724493c8e0d280f11e46054a969c0d501ae0b3488691cf0806471e96c88129e47036403182cd01163c8c409918b11c6470c2b2868d238e3c92791c0d9244a3c8c25e84c71e4a4b1621c9116a58700dc24652a7902e3e1279fd01704da01d41e98ef71dcf382c9538ee69def3cfc80b8ef708ad4b0626892249e5f3cbc0a38edea57f213c7964f3fa02e07bc166826d102e382c7c2922f027e05347c48ee71e7e4b1402a803f239e041c1508813102a02e48f39173030e4afa95dd22f04c63e22953c1ef059a473c409918b23ce08c4140923786660ef277bc263245e4b040c48ef6a0ff04bc83ed197106d405e2278f8ea027159c80981cb20f9404e2b0856901da0bcc83f4f018ace3c040e5905c9e67238c91b4f018ac2) (q (ReplayFast.packedGroup 6 0xa8c13e530f8eae0c0a986c1c1021e04ea975c57f25d54c2e0e183c505d61002984c3c521a50af615e930781e602f2982c3e9067a0f22981c0b703414c0632a8782a5ff195433e52fd862610aa97dc21b06a94be63e08ba6a5ef0e8c1ab52f58ffe1f5a979c3ab06ad4bc623b85e6a5df1c243eb52ed81ea16b2975c44109694ba63fe87d6a5cf021c045849384160aba244c489004a124a972c3a906b54b8e07a80bca5c317042f152df8b82179296ec3a306b54b6e05b92d582ee067a969c22306b54b4610a8038a58f120434552bf851a0f3a95dc6070bb14ad633386fea54f1484319529f82ee18d294ec801064210aa94cc8010fad4a3e2ec87790f7d48a610d8358a41f1ddc33d51e9889a19ea8cfc5c10c650c2e185919ea3c71fb48e8c7850fad472e3a280eca38f1bbc3f651b585fa0ab20c9c11f0325465638f86e8a30b181c3df51038dde1f5a857c28d0e01421e3ce87d6a0f31e9c3df50738f3e1f5a80bc28d07910c6e18d8774a02b07c414c5011811a022c802500b86261092804c7e90795401632b86ea9ffb16dc31448b180c622c48db91712376004493e4fe5811a15bc4714fe3811e03c40764fe18872135c88b4fd580ae02ea7e7c3b707cd3f0e2c281b90c5a19427d9c1bf01fe49ba7d6c18f01393eae33686fe87c30b44202883311320f827d4c04309863e6e2548f89a47201ca7b7c05101753d9e0e0810f02fd3d5e38d855c9e9f18b481a4f47813a405c0e94f1d822a0cdc0bf4f0f880a06a40384edf873604ea76bc1b306c604b21b0c2d503de473c409918b23ce441c140836106c60ef2766c689091a124427785e29d97012429d80a09d4f1c2c7874ea382fe060c08b86329d370a8c0f591d09d1f204c0394e65808201ca438c67510e11ace30e86508d5b1ab435987989cbf0b941934e0b8f721fb2222c44508861e62700c08b05ae46126f0c08b05ae0edc8f44dcba2f249f224bc363092e21241184dc786c6041c8838849025934e69479086884310843eb449f8af613dc2d744998e861fb21c4c5b70c4500ee01d907320910c260f49223046745e41184161866a0d5201dd079007608cc184816107123a6c01e82d503de46b440991e71c010e260b08f9b01e60b9416a841104b63e2491183891026068c96c438985ca0b5404580632452488c1508813064e238c96c849903963eaa0b0c3890362069416a81ef0116018c69c849f1d463f8c01e91ad1026462c8f391c305021a340b088030fd610b47f286931f263f6a24fcd3904d20e240d182e505aa105c24f4d3984d20e240d681b103460b9416a808f1bc2382c20b92d9102646b4912803f1a7201a46e590651cbe371a6e5d0151b96440a69ccffd1a72440a72fc0f3011e0b942638edf1c26097c80a85852015371e8088dc72205382e079808f0362069406581a305ca0b547058fe300d2384c7c790650b0a3f947f08fdb0d26131c40291c29bc306940d182e505aa488c40992d9082e3f3a1c4cde11cbe0e22731c56711c50e261c483d305ee3b047e784071f85397e6f0838905ca0b5420b81bd093f4b6440992dc871307bc16a849f05020ed476b8e5f04b607bc16a849f04fa3994731881910c23ecc1c481d29ccb0b540458041054e3a3c751810d1ead398e91191ad007a3a9a72fced708220b9416a81bd25b2100412d881306ba488c9548f4e9bc337841348fcf25323c62709c069038e03b26f0c2e505aa105c0de91c7244646b4134803f1ffa348c88143098612378401d4e0184fa0a9c7c4825b1f3537861348f9a8b7f00f4266853b094301cc906809e88a7232c2cd43899d4e062c7d94309846641e401d830902520e240d782d503de3c7401f84a123590e2683c823305aa07bc045806308a6127c14083b71d9600f48d68813102a462c471882122e6470c78e928d0711127e16a808b00c621f48e291db23be484c8d6922523861584021803d097a126c3468ecd258e3b3a229c03b20f208cc1848453210e114c09485bf093d197638687048b7f0b540f792230943204c8c591e7220e470c14087ad07720daa229c2d503de022c03183b7241e0a040c3887d238a47f48ed91df2426488c8d692252386158402184bd09361a3480492c720150e26084818d100605a404f81250cba12842df8453086d0c2616a81ef07123dbc1db920f0502061c43e91db244646b47a7803d06110e2616a929d22fa0d8c843810d0712127e12d900487130b548be836303de022c03180412446204c8cb918b11c6200c09791c30ac210b424f868d252e42aa184d1fd1d1d08ce83c803b061208cc1c448698e961fb224cc5750ace3eb43b48fa884670b540f7823301aa03e407980fd020237847098e5f0316069424c8e011c823b5c6f983b502124b4224cc1a505ca0b540f7808b00c6043496883b5093210041ae90e7222621a4418449988223902119c2d503de09ac1198e011c823b5c6f983b5050221fc8c780cf027e384a119ce41082204340d682e505aa07bc04584991c263d1c96883b5046609f4150832723c610040e58e63232a15d42b38e650ed2397a7a3c411253e126624c8187037a079276bc1c705ca10441b884009c9b1c24717c73b0e05382e0d281ad1e8d214616a81ef0116018c8dd883323be486c76b4499837a105c17282d503de06b408692d1076a10041ae92a88613) (ReplayFast.packedGroup 6 0x46dc88991bb001e04ba8e0c08923813ce616d92489e3f152473f4ef984c63be2778c06b1e060b3c0f480691dc2053477881a7244649244098f1f23161fac93e86931e71516e1348f10a8b300ac00e879f0f3a123c68f5457807a4642a2ad09728a7130c8484e2780560074713540fa81e004c2575451a08e0a94831544f807e46b27c1d221013d3c060c78f009d333a647c1818d1d413a660c781891d315136367848ca8971a1c3eb54498a421bfaa23c71b016e157aa22c1e92819510e219850ca6d306b49b454418b6e175aa1fc20b0d013c0604f8f01024950ee0338087011a23ec6ee854d1c8150c647f88ac92df0b741678e490ece38c2424c849284e1f34a1d8617097a01b4033802b003a50c471f896f285d50c625e80670056007426384bf286150f6a178e3ea8771b6c4bc5439a63e01ca7cdc019000e3e6aa1bc32b275d50d6021807308ce50ce4338814a86325bc71e4def80da37bc26384cd1e4137be03680671be212fc6f7542f898e1334846542d80560074343848ea8571c643eb5429a446204c11788e2a84f0ecc91d4fa9885e3ea2a12c06d00d6019c26284d11c49508e4bc8605135121261d988489cd3489c1804e0590ce11924b5c06d00d2019c7348e050be63972424c96b247504ce11b88490265508606980e5283f1dbc2d7541d803a00a438b871b0455506e08388aca833049441cc8392359505e1f58428930f01ac03483f7067a0e2a4b5c7f70f62186430b83b3282e0394070865101a600ac00e94190dae16bc4b5896f8da2123a4b5c0671c8601b484b80e501c64244261896f0d8e1b444c3896b0d2616c43a990a4a8330394069806b20561b5c2d754178fda428ca0ac0e501a64eaaa09c819115e131c2539411801201caa07c2cf11615036167916c900b201493e540b8f261e5c1005409867a0f2aa03c42f0982129aa02c1e928070b7493e54018952033493e53ff8b2a4ff696488c4a7f700940158031006e433c2f053f9914222e225ad10b09694fde2c384b4a7eb19b438344998ff212629f9c54d27e310ec29453ef821206340b4521b8f721fba900c2d32375215e316915e84f70edc152827b02ce001400a920084f7215c8c7921b104a09ec003809ca7db187c0b65201859a48029f5c061036a20ca9f4c0f1032e02e29f3c4490f314f9631790eca7c70b5411b53e1822604ea9efc5830dee1124295537982be4de29eec15f0c491d063a093db8f6e1fb29ecc7b5073b0e743e753d788ba4f5632b867a87230e448a753898f720fbc9c453d388b619ea9e8c67d279f1ddc3e053cd837a4cb29e5c6550cf54f2633382870e014f1e19d8358a78b1c849e1c65b0dc94f0638d80b70589416e04a809320b54efe17b875aa77b424c72484c321394eee71190250986409a9dcd01920521b8c81853b7840619f29dac21b06b54ece3ff86170f9d372e6e58072a1f30eb43ff90f8a763082c15553af8f5a196c3c1515b8f6e456a757c7a307a61fba4a0c2a91d5d1b2e4a089cf0d9626aa9d6c095012218da365c7b10ffe0eb43e786170d9525f621991828d97267c1d686db0ffe1f3c30185b50d9625f29d5c7650b5d472604a808f0d9613d427785588d97037c0688095011e00c400f86cb091e15643b5c55d0ed616ba365c0df01a2025404787170d964e0a4bec97d2392263a4a0d39f12814ea63d391849c5f1c2471753a788be19ea9d2c7110fad4e8e0f0819ca74319443f94ee39dd23b8c0c58e78a73f1ea43e0539d86560d3a9cdc08f0122067a9ccc56f0e6a23744195397841647aa282c5010a0a460a9cac5090dc94e3604a809127194e4e08f834ea723195c13a938f8a121baa9c6c5c10c714e2e2dc90d6a7131fec3f8469d8d3a1e629c2c71505894de613a83be9f030ccc9c24e2f812a024c7174eeb8cae19f274fc21b058d3a5e74f8e9686d71ea41b54e9fa6f23bac0c68e9e9d2f3a5c7c053878f421f5a9c2c15f07794e0e2d7855aa70300f4039920da41a239a9bfc333069d4df61ea8408a6f700b406d813a9dcb1cec3ba4e979dca063c74b53798312062c73d537780ae02f29bac27507754dce0fe81ff0f314dc63e8834326df1e640ff83cea4af15ac21984af24ae14529b6c06303d2200a9b5c56f08661a4c2575369821a22b29b3c08d0ada238a9b2c2db036e46ea9b1c1e904194d8607982b501794d7e0e183c502fd4d7636f8298a6b703f49acc1bd01d94d5e07e9355837e03b29a9c58709714d4617082b3269f07c414b534d837a0b9420b8400a697117434053498b6e18929a3c6570cfd264602c8fc893034cb40768091079d25ae4c0896b08ba26424c0c45f08b226029a2c5370a6a39f29a1c2fd080d4d067c484a6a67f1c1c3868528a67b03fc0788e829e0b0b3c1698f04a6770a8c9044e9b8dc63a6a99cc03d0a6e027a99bc61f0a194806152809d2402482299ac6e30a1d4cce0d6810d02cd4cc61728400a2a316dc8704773807a45442d481870ee54cbe2b188ac9e630134798532d81260bac076532b8e1a1c02994c5d50c194c9626785d5264a01ca993c107021a39b2992c83902494c8e2a980bd0e2a16b2990c11522bd4c7e4038814915b0184456523da47a482298ec2a5263707bc904531980b200e298bc1eb054e482298ac66f0f761e62989c0af058912ce16682ff09664822988c2cd03d6)))) (q (q (ReplayFast.packedGroup 6 0x242470881a7020e04bc8d0885f097a26bc72c81d3030e063c6ef806700da01a46ff81a7020e04bc425888d222601ac71280d300ba007405c82a11bf238b46fb82b50b2238cc48082cf106137e6033806d00d237fc0d38107025e468442f8845238a01ac71280e1004e0b540f79209076a074c0bf81891c1126be07280d3135e16ba6fbc0d3003a02e4150806b00da019c71282b51c660b3c1804def831e027a4d3c0d3003a0adc05c499b811607bc403490980da019c484814d1cb5242625e942300ce01b4034860301c2009c6fc8def1bbe24247048181032e054a484c06700da01a46ff8df91bde377c301810701ca06b40978845231237dc70f89091336269c2f3815f27e6395c9f690ff1cb9387e03380690c06054a6fbc06700da01a46ff8107035a04bc4229173231237bc6ef80e5030e04940b4804d1ca24fcc72b861f1cba039407086509bdf019c03680691bfe041c6f78e09035a41fc6fb4def808a019c03680691bfe041c0358e2501c2009c0c0915f030e049441b883b232e208c76b8e4b078a02746f78e2c9bf3180c970899a9bef01140c681249beb20ec4294df1831e406a6f3c0451e0126be033806d19e61dba47fc7930bc917ee033806d1c7e0ecc033806d00d237fc47f89af0bf637963df89ca935f01b403380691bfe23fc4249079139523fe2f7882b8c1221244e5449b80da019c77889af1056126c47f8df1097a01a4033814d1bca379c2fc8f0491ff039406984bd093616bc415806719da1dba24dc49b105623fa6f7c2a5054e38cc12d8e1e91ff019c6f78df4905701b4035882b1dfe37dc41589af11fe37e4036814d1dd937e641584bd00da368ca1048ff9bee12f447f804310563bc4036805d035637e4a0a91ad213a204c2ba82dd1202238a6fcc1ab01ca034c2d4806d00ba51fca0a8f2b0aea46b4409936711c63c940438f1e9bef23fc266882b00da3c9a6f9c36311d537ae40991ac9bd30aa405048ff9056126c0368f209057131c2618ef10ae2126c25e80e501a601b4035806700ba20ac0da85f911fe515481285af282a1dc49de90610d26503c84c48ff9de2126c261882b00d63bf413488ff1e1520ae0348eda893712f424d882b1bee3bc407280d300d2019c2d48f2900d601a42638ee11e0623fca2d449b9dba20ac25e94671de201a424d85f928423b8224dcedd1de220ac2b88df7097a519c03580691bd250847708f03036a126c741854d1e5a09a4788808d00ba426224dc4bd28ce5084299945b007a01ac781805d09363be26f4c0670ae201a46fa8de51dea15140da8df301ca034c2d7806700d637a402e94150ee237e46f5936b236e480276ecef1105615c46fb806900ce131c6f285f900ce3b7477ac087011a37542a68df29dbb019ca3280691bca06d402e8f6b106920ae6fb89af1de201b4a268f2700da019c6f8947f0f9a01a476e81b50ace01ac77f84bd00ba00ac00e882b28fa46ec41a91db23be232c786848d0a6616643aa86dd0d1a098c93e81e91de93c363448f0c905701b40338df128fe159c0348edd097a00ac00e814d1dda20ac24686891202464c77a482b80da01a476e80671be251fc0da863d00ba14cc4158e7f0a9a3c9431993670b82204c7138f0da4463bd2415c06d00d23b740338df128fe06d42b3805d010e00f48df882b1e1952060f48230a8ff01ac0368eff059e3c361348f0ca8fb03940368087011a39fc9f98f24a8f709d48644df79bee513625e9467284137de78d8ef11bee131c033806928ee37f2853c84d1ed7237c3244df780da3c5a4d7cdf728fa26bc25e80e501a601b42d78f6b214e37043b750a7897a3dac07280d30b5e130ca26876e91ff15c402e81b50bf223fc84cc2cf11c622b4409800523593dae4d486090766272a4d7d47d1de212f407280d300da01a42d79415135e1324a3d8f64935f01b4035806921323dac81690a70bf21a4c36189aea8fb3bc479a947d0bda26a2a3ec06d00d2019ca3e4f35897a019c67c94209e5351dc6f24df780da37dc79a8f2909a23c9a79ac4c9098e3cd26fbc06d00ce37dc6f8547d9bfe51ee2f789a8a8db01b4a36947b0992131c850547ba132134484b54799b82133c6dd54778bf226a2a3ac1ef22d951ce1058352a89b519c6de49d985aa470a4d0d44d0b55256e4ad860b0da2259a4adc95b05fa26824b3c9d905fa259aa38c06d00d63fac755946f80820aa491088e6a8db01b40338e3f1c8a1314721546b8e2a1f5a24dc2cf03d20aa48df80a10936208ca34d1df24f9519e015801d0f3e1e7424749878f72261a7eccfd7098e3f62a2fc79d1125509625d9222a07b1dec1a7500f80da01ac81e942520753cde80784d120193bc6778806d00ce37c479b8f271e2e134479494598f9a272c83c89a89e6f12f407280d31092272c2d786c3137a3cdc30489a89e6f21248aa89ca9de3517c26184c7097a51647788f36a8b35164a104ef18992131c78d8f351df209a47788f10a8cb019c0358de9059e09a46f5546386ce1efa6fbcdf7098a37d2a2fc06700d237946f6945f1bce05346fb94618be626a2a2fc06700d207340a9860300d2019c6f288491352272c2fe87bea8bb113432986830cf626da782c06900ce37940d380e501a616bc0358de900da37c402e8771282a37ac6fc8f050ae61a4ca2e84af0026005c456545d915e) (q (ReplayFast.packedGroup 6 0x542206c1b50bf204ba0ecc10b098601ac81284c72122206c446881311c2462c25e80e501c6034c0368067005216bca0a87550ee24ef483085730d260b4c18091c30e620a849ae9044821712f407280d300da17ec0ec8da3021650bca0f9096821717ec0ec806d097a126c01f810b00d23d943b99097020e01ac813806700ba00a4206909b036a159c3e5841f20c60b3c8e7881311c6022c0438089208e3afc7cc826f056e4c2220fc1d90bf6126c034806d1eca041c25e803f0216107c3b99097081a426c0da85670f960384069841703ca061c48085cd28312406015801d091e1b4430d47cb80d201b47b2806b204e01741c0908505b60d8c47b919a881b0764036810b00d23d9403590270f9610341e98363070224fa206c06d20c607348428417081a257a3e5c5fb093601a403681d91eca12f401f810b0ee6425c083806b204e073416791cf1026206c8cb888d1dae421420487eb261e42723b9c06d01ca03840698d370b5e505475f87550ee242748d6906305a6205440d8821111a0c0c2018772883f01a40ec806702ad076608585fb093612f407280d300da00ac00e826903b2271c20f907709a241d44d0806d1a6e3adc01f85330f9620548d647cb80da01a47af806b203e00fc0138821013e02841318187031a3fd47ca82a71bee4104184935f06c641aa20fc9c7097a0764a33810b093617ec01f806d005600746ef8107120234dc80782cf239e204c40a881b231645cc406888d04c63cdc0f4830924fa0d9c346850b0aaa387c2478679041e1f5c20f87cb0d9e256c3df89669c3f142c069801d0b9a1204092818701720a84180875507661b72285c0d30056007405d848b030e142a704c54521d237e6970848a9203377c01f84bd00da37e480791cf102620548cb8821101a098c79b89011da21344769490183d200ac00e8901055214cc1078679091937e607280d3005600744d085450a66519c01f91ad102620548cb882104c651c416789011bf237fe3b7906c920301b4014809f014206346f482a1054a24047c393091fe137e6036805d1daa3b3c0da93669bbf00fc03684bd00d23de42688f77235a205440d8821111a34dc7468ddf0a66028415482631e99377e034806d00d63d5416780e501a600ac00e85ab091a1d54344830105523d3269bd46701ca3cfa4e3c14d021526be154809c921306d4096490180da01a47a69003020e3b5a2ddc6030f8907662fd806d021616ec0a681d891f70bf420745bb80da243c0a6947883b3076426884cf2161076685984cd2175042e036810b1f9a07641348fc6886f1734245436b83663ce20ecc49b00da01a40858f45020e01ac7db8fcd0bf6038401391cf059e204c8f391971dae3f4c0ec818706d63a8474c935f02fe3f041da931c86d7126c2fd810b00da3f340ec818700d23d14083806b1f6e473c40991971dae206c44682cf01a6007405c82a108120bfa1b0c7f70fad076603680691e8a041c0358fb7239e204c8cb8ed71fa620544069173104200fc25e81250b9a07647ee83611fae1164228809f1d42098c7d8936d011a23ec2a48fda86c301b4015801d091614cc2a8809f1d410766035806d1f6e12f4069802b003a00a42c684cd1fb2389c245848f1f6214cc33c81e9013e083c75082a1054602e47e093090335042e24d85fb007e12f4036806b00d224241b084370b76032406581a703523d947aa8f771ebe133426891cf1ee23de44098815103220743e6918b22e6203443088cb03b224042e68125002a042c118836b13952406034806d00d63d54015801d1c4e122c2478f4d0a6619e40f4859905fa083a2ddc5fb2512126a285c5cd024910de1b085fb093600fc036806904d226bc7b24361921217ec24d80e101a601b40358069004e00740c3818f03120d8481d8f771da23e9c0d380b902fe0a841da843723fa0ad48069059244607a416a923c886f009c070817f076a01a40368f7700d640ec6fb91cf2492204c85691e726be4c6c82c43618936063c0c385fb00da034c035806900ba00742668d3706c23d947aa8e8d1ee202ec05c854d054209a47ba8f5f1bee02342b191cf1026206c471888d039e0bfa1b0c027030e038424d85fb099a34dc0bf818f00da034c035801d06c2409c7559037017602e4134854d0aaa407c81c808d0ac610dc4d383c51fd640cc1689192886f09a48e94361834e126c0838187004e17ec2668d370312063c01f806d00ba240475f82691bee473c9248813102a3b248cb935f11da3ac404583611336238c2dd850b0cc210da480c9090bf6019c24d8069120209a40a84901938e37dc069801d017603840138181099a01b42a6862f216a159c4808dde938f37dc069801d017602e438d80e1004e069c0bf806d097a155ca3387d71bf2377c2b485630b2242e43b189c69bf3022c0469057078a49248554df780da009c16782db05aa41ac9af90409bbf069c01f805d232134de0c4818700da034c035806900ba007474c8f8d1f323cf47d180bb034e15347d28269011a158c7ca91cf059e458a4d7c1a724f1243e25e9420921317ec24d803f097a039406985a90b5e14cc484876f097a01b4034879d28ce34dc6dd8d0d0342041c0c78f0108ba243a484c0e501a612f42d785a900da15443b7879f0f3636ec267861b1b8117ee033806d00d237fc24d8e3f0bf6) (ReplayFast.packedGroup 6 0x38026f0c1af1bc138b60268e2c9e174e348e44f05810e4802781c45b27953c0603193649dff159c3244efd85ae3f3a6e3c1b31b8d125e16d84969dcf0b347734df1811e37c24adc70f12b537a60238de89337018c4cd4ef983624fb277ac0f526453bc602093629ddb0b949ad4ee1808a3eb276ec56b23193b6e01e9136935f158c4d748f7838a23da487c0f3121d37be0228dee9dab1c3c9e44ed387624eca768c3a125a53b2603091349c671fec7194eb18e164ad242bc1c510ad1d063fc874093a707147a749258df24392491c7f7227d247e1749050923b3ac4043808b055e2472060c7150e121c4c48f80c101b202fc05e89d1004a14ba060c7150e121c4c48f852d0a56274401280c0923f248c75080bc922f245c384891f0e16274c498870f124a082c7644ecf80aa08aa764c08701160abc4924eb78a5a14ac2e0843b0bc93ac648e820b13713aae296852b006e111c94f829c9d43008c012829901d614aa74cc7d30fda1fcc3c783c50c693a3634988049cbb1df431449d582ee18da4e8c177132b18d43cb83ce9247035c06c8299006e14aa48bc91f1262021c045891713aa248c388849313a1245e498891f132a245a72bc589132f0bb40764995811a022c36189bf12c7196c3754917922e258c299871d011a022c375865b1cad264e2c28fe092c71c6438a901113a5248e4ea87151245253610593d0923f24c448f894c92af1e441e4494d810e022c4e1870f0e16247424989b8929305dc6ef491f922e247c80889b90e32247248fc08d01161ba4046808701160ab43ab853e922f1f4c04680870116247c38587190e221c5c4ca8997122e1ba49e286eb0e3e26fc3bf87b70fde0ab41e982fd12ae4dd44a4491f9cba1f4c043808b13261c6c389870d123e274c4e882ad05fa258c044808d01161ba49e286eb0e3e26fc3bf87b70fde0efc1f5894c9cbb4b9c746870f0e363972746c9170e1a3a32748c33d07053a3680889229cbb40444ca494987d6252272bc6bf137d393e3c787ce9c970fac3f74e3387de486a716c5d5024d38a699f87009c4f1e5c1c34e25a2f601ca70fc03f1e1d12ae21784aa9c1b03d405f4e0b8546469a701c58305da1bec3a948059f3620126fec1ef27c537de22f9346990f0f3c159912698b7321c22f8c5a90af045c42b4df180ce03bc7c74de583d20b6c1184de381de3dba6efc5c10c6934de3cc924d138f19c401c49bd90021dd24d7c4310a6a14324d3c6a527ed26860fb90dc92df4dcc3cc86fd053d25ae705840092cf1c34339851f0dfd257e5e3860717c1256e14682c2927707843fd8426921f0ad4415c057017117ee4ce849b8c0e26a2085c32b0f0501763499402803b0394069806b00d212f424d810b003a0174487882b099200fc26184c71eb23dcc7bd85fb04d23a447b185a9282a14cc7be869304c63d446f491ff280920ae03480671c0626a42f6882a921f180ca2c801c9203063c4d745fd832e02ea02ec10b135217e42fe805d0c0621246f248f78c5e06023b9c0451be11a1e0d388ac8a171e7c20fc79b0c3510763fc87ec83b30d74985405d821601744e594771091017602e810b09921f1202ec10b28c20172070c06900ce054a02ec06900ce054c00e810b1e6a107c24d810700ce399c2b281d901ca038c07080d300ba07940c3841d0a16393c343835d08020ed43b98831115a463c2fc896b266643fc0bb8e0c8ee71a1c09589a88d0f00741cd893e883f01ac0338e29059e107a285c06701c2034c0ec81e5083a01ac714805d05b60d8c0d9919a883f09a471b441d810e02246f181971c19076603580671c52017420e84131c6e393c16783630366466c1cb88f6803b042c24d806900ce07646fe81070ee6390c2b2895b036a17e44af8e3112020074299850b00ce076425e849b00d237f408387731c86042c2b284bf1c7a256c0da85f912be38c4487884522e6208420f806b1c4633b407180d300ba1a1ca168e271c3a07a440384331c8215342108ddd014222b4150896f064d1a1e03380691bfa041c0358e2301c2034c2e68125030e079420b83811c760d8c49d401d80ce076425e849b00d237f408387731c86042c2b284bf1c7a256c0da85f912be38c4487884522e6107c676802b003a122c24685cd0d0e1a242108e1d009604940c390fa8a17243c422917303b2019c08587731c8612fc71e849b00d237f408384bd010e000ca1d8ddd0a66142a4afc06700d237f40358e23059e50c24adc1d900ce042c3b9946d0c0601ac711806d00d2391c4ad893f07021fac3f48e49070e1a4c3ca86bb1379256e42489cb00ce01a46fe806b28c6388a487c1d900ce042c3b98e43097e38f424d80691bfa041c0358e2300da3b5c71d840d1c8e1fac3f48e490d2626f4a2e86ba9203012c12f8e1c8ee7019c0ec8ced121d17ee07280d30a9715442d441d9893600fc8d68813232e205408584c7093601ac03481d9083e17ec7b4902b020e3b5c84487730936042c26380691ed2041c25e946722e6208401f802b003a152c245848d0b9a1a1c48081248a9714cc2a5854d1d86027c480c18721f61f2e20d87d68ee7126c08584c700d23da4083806b205620548b98813007e12f402e802b003a427c046843326da266c7ff904b1c4e1a242e6848d024a049c0c38349134e50742ad45fba89a076220fc06900ce))) (q (ReplayFast.packedGroup 6 0x28a48088ab5144216dc5704af78f721fd2570cf5914412ad6808827115622e145d485b7023e2ad42ec4ab78f6e199435d4ab58c0e2e3a514c2831f4628a44f44ab182be47e2514cb95145231b44b5c11f22390c6e4f887f925220bac14f80370a6203a42cf831b12d527c62c182ed1fe127a67d1828304e213fc4f88ab115c227a4574815f1567397437549f185063e8c55a86cf03ee448c13884ff156e2bdc55989f10dd21bac7ba87210ca62b944f64ab39ffa057c5594af784e213fc57e86e90dd63dd4390865315f22b963db86ba956b09c427f8ae5156e40147908ab515ee057c4f54ab7956e2bec4f7901b82be3ff2808c7b10fee3cdc3f682eb0b063fc614f80370a613e8e7b182831f462bac7f8500fa79e1baa806c60b1855400e3038c9499530704087818095d732a413884ff15d631dc37487210d7e31ca575cca904e213fc5758a330dd21c8435f8a2e95d713fc1388ca915d6047c37586530efa1dfc7c3c3510bb6080c226868a962703fc2d74aeb995209c427f8b131f0e2bac37487210d7e2b9a7c3cf870f4646145774f879eea1fd41fb939f15512c4e375865b0d7e2c4a654cc7514622c1408f8ccb1f0e32a27fac3f71fb51bb61f586ec9fe33e8c7ecc27109fe3f647b58c751462047c6658feba07a1f027edd39d16c93f6627f8f349faf16d47e9c65502153f3e298802b26593f1e0ae83ca9f83047c51f4fb18f9a383a7d6c5b71f4f19547d2c32b1ddd3e8e1418f8d8f361ec43fb87ed0b0614c422384491f193d8e7c78f629f371ec424c4f8f8b06167c18b8f8e9f2b12643fc91d09f1f1fe43ba4f879f0e32527b1c3171ec53e363d88f949efb1dbc2af4f6385063d8c7be82b71f1a14c421d802b0abe16949e68f8e9f2b1e641e087f09f1b0adc298802b050a02547c68f7a9f1f0f2c3c5876e9f1b169413281029f0f16dc95d4f7d850614c401582c9012a0a140578f7b81da3de61fd8f10925316d44944f778f364ba27b1c3c51e231fe4788428392660a0a5d0d0050dd22e8c3908ba0926702dc0cf92db0a3214740ba8171016e24cc7b182c8926702544994f639ec60c5492a4f638052038c14f493383e208747b146ed8ff63cf21dfc79b25e90a0e1df82830c6a1e243c787930b92126c83e827109fe1bb463a89330d7e09c470187f507a63bdc5c146ed83ee146428e8271012a13fc5748aeb15ca28047b181f10d1611e488b8f750d762b9c39086ec9eeb09c427f91948ddb1bb45734f2b893a1a5a141c3bf05063caa7b9c7210dd124e60f8868a8507126c31a85c90f261e3c28c851d04e2025427f89391ee61fdc7b58a011ec600a40f882830d16153423c82c90c3609ac7ba871f0fea3bb418a8e1302a53dd627f82710dd124e627f851d0a3218d43c4878f0f26126c83e85c904e2025479a8a011ec600a40f882830d161534164826b12721fd4776831504d2384c0a84f7389fe18d43c78271232a1fb27b8c45d22593cae1df849b1e5618d2362c6bb0d8a445a7b7c4df222d3d8e14f8f5f81c600e2094c1290c013cae582878f0b663cac3fb8f59992a28c44948cca9e9b2f4c5f4895f20f13cae13887f107a6269677b8b9c92731afc70145fb8db2123a24dc6350b921e5c3c987890b660f2c3eb85fb093524a608f92ba8bf70a2414282710bf5240e23d855e8bf70fdc3fb851d012a13fc4818c75200a24a44998a01007224e42fd87c2926740146384929934a24a4640490387f61fdc28c851d012a13fc4998f6b140200e44e585fb1256240a792c11f273924ce4e08039130202d45008f5e9257047c2ec449b8c6a1e243eb82890b921e4c28e8271093524a6500803889371fdc04a84ff093600e45008f34893724cc494892b0f4e126a500c485133b089c345498784d20b224b7c77f069d24fe523811f191524be0dc80ec877f057413884ff12de3c9448583bf1eb228048fc86eb1ec62e0a1dfc4ff04e22acc58286eb0efe0efa485c5190a3a02547958f4d125e242c4ce811f130e4e7449f4f4d851205f47a680391eab12142af4f2b8a3209c404a84ff0fee3d547958f351ebe3dae80286eb18e228b47b1c77f27253d7e65e8ccb27a2080c6944f55938240144db4f259e4a421c27f827102ba3cd47aa8f59a3f22e727aad00523f22e627a8c11f06a53d3e10f868a8ddb196c3764f4d851205f479580390202089c16441f783ee0ba414f4f3d8fe61fc43db8e029e6f1ec43f845dd823e1772794c6d91c053c9e0dc81e49e4b0f147884d29862a0b224b7c63102ba1464138809509fe025c15b82b50a9a15240578f291a521f447938f2b12de3cd47928193140134a604a815d04e213fc15087d70f3a3c9c7958f351a523c968fc8b829a53057479382711e4a34a408f8a01a3f22802694cf291e6e039c16582ed05d207946958d171a52347468c8d130aea018c0db927a9e6f3ca414f80ed03ee068c0dc8d171a2634a46928d1d1a32018c16d856724f53c967948f249e6b2c048028b049e570a140bd80ec9e4f24bc4858193133925be34587950f1a3c9c4b74f2985d64d7c0e1802701d92b96572900515d13c9e17687f492231e041a749038fee261c48887c312053c961d684249e431bac3bf8657077e2ad278fc6eb0cae2c3a24dc93309361efa788c7d70f0a1fc213dc2d104f53b3602c8ecc9e1b072409d4e01835e) (q (ReplayFast.packedGroup 6 0x103c7d182b09f830f4c8a94fa3831e0d4a7c7c32108493e3628c817713a218d43c98797224e0f2c34582eb0a9a0a640ce8af900524f327c3c6070c1630427becb5d171e2a5257cc0ad15f13dee1058f509eeb268474849bd864226f27b9c11f1fd53dae08f939d16ad3d8e0e6840e9eb30bb41e44f4f864649aa7a6c60715dd3c46120926098fb1ec43f64a7f94fe2d1c5c78c7c9bef45bc38f87ed0f622d245c78a829963082c1a64b45968a45bc38f87ed0f461f025a2cc7b168a2f263d687c093f728dc4fd865b0f5a0cac08587bf0ba20d3a4f6c11f13d92c2e5858b0f0cb61ec43f6871f0dc92b6656f8ad90f6223d43f6409995b602648ae8b0a95b7457456d4a4fa2ba293a5e2c20b1dd52e3e10592308a83117c8028541054e37da586c44727cd0266802845f22de0b642a08df7013602640f5921d262d2b760bb8a518fae1e2431a4a078f763a424f9ca51161a2b744dbc45f013615024bcc6cd0915252e02a80ba92671b5c49989b70ff21d044858afd171e0f4c63c8ae312f22f243d2894a92f3101c17b8b430586257e1958cb092971efc4af8bc49267252c4bc89b70ff2242c57e8933160a27cc08f8a4513fa400c3e149f985ee0b0a4f9cff513db400c9474933929625e45c78933140e252c4db89790ff2242c49983d315fa1d044f6840705ee0b0c101834d065627e24f6c9ed13e524ce4db894b09fe24cc7884f3da73a2d72499c31712653cd608f89109e233c4408f8353069e080c19482c7079e025c0ae81929e232c0456b845f0a823c449a34f218cae4e9a78fc2f708153c461018097058d27b68ae89ec936f1b3c4db4e5d87a6101a658c203069932be2bb85830ee931b62e4817d0c6931ae27f9004967f4e7459f4b8f87d63c42553c791224926de138894b12f213fc3fc8afd1eee1d045c78aa7200a26dc644915d190526de80289b7148a3c945b249b78e8226dc802928f22ba3f02553c741171e31ac5538c7c98d731ac4b18c7a98d7258c51b8f2516bd2e3e5c78aeb95d640148ae8b1095fb0fdc3dc87f095d72c344b18b0a922324442ed4aa799a632744948a38948316d422f85d6938711042bf852a93831e5c1e549b78c0e32548028c9092f305dc31a89950b92111c144852b2216255e058819e92970a0c4e880e09267087c161493188763d3a485c9570fe103867bc80e0920b0cac2dc878291fb181c51148f58e3e45ba479c7c3154d038614180e1079e1e2c83e40e181c2060401a8f950a610c6e1e481c30301038614180e106351ba600e897881c31e7404a851d0a3226540be817b0dd21b3494c90fb1eee186c07046e986161ba410b82c28dd30c2c01c80b505890c6e28c8283012a13fc7bc87f91e220fe43eb87850fda1c7c18d89c122de26da18dc30b262603b2141c8f306361ba418d88f314820a0a18dc8f3063623cc57e828291e724cc141449b8eca1fb2141c283093609c4044893111ea23cc8fc894a91eb02248fc890491e702240438192893723cc3ce88f50a8a15247be849a91eb23d424dc8f309363e3457548f589363e3c47a8531015e475247ac49b156a0a1404a8f8f1ef523ce24d8f8d1fb1126e14482830112021c04a851d093605f44e1879d0fae242c05a803911ea23f40c988f29217242c24d49c3850609c427f89c31ed63cd25d4c6090f7d2e8e35d86dc973b15dc2d74b978f661aea5c8c5310aee157a57bc79f20f92ade3cf91189453182464a49e98fee3cda141c28313d22bdc374c6e9145126960198035053e03ac29846e984e213fc374900f134927c60ae91f8934b27c4808827117223d345ce89a507a60f543fa87b916b11ba64f8901103ee448c13884ff17462e5c55b8ba90dd21c846634ba9a02233325cbcb970dd21bac80287210ca62b946684ba3a022332a514ca2913e207dc891827109fe2adc5828b071ee62c0a5c8ca210f0a44625c7cf1f16292bde14189e906352b86019915e93d327a4141827109fe3d8c57b900f171d29065d18af7016e09c427f8a4115c22e425d1cb8f15ee09c427f8a41200a1bac3bb87bf1743181c6484b8f94822e3c57b4ae195c22aca5c7d12304e213fc7c68b8f15622e5c9e286eb0ca61ddc3bf865716c233443db8ae50fea08b41e98368972f401466a4af795ee2e3c558939f16b1168e2d180ec94830a2405b8a41156b00ac55a4b95839a102257bc0b709fe3e3465b8af719112bf605b8afc972340146354a419482511c2bb853108923d3a5c7c285016e02542c18e030a621edc0158447089210eca238b8f078e0f143cc87d11e792e3e0ce80ff170f076c0764b85889a4f5257ecf111f2a3de41e28fcf15f3077c0ce4af79ffa2b860ae819e956b03942984ab187ee2bda520c09508e6121401c8173033d28ae07f819c945313fc1388f3494431fec3f649e985063e8c4f4831b144228a44f881f7224609c427f901114562ac455b8a410dd21bac39087770f82290a520ca4722ba2902558cab115661ba4375815f0e42194c3bb8ae525f12ac65588bab170e16dc08f92bb172128ae8028a2b15661ba437587210ca62b945d0815f146d28ae63f8a3b20362e8a514c9f103ee448c13884ff202228a455a8af915c2403c5154af9a01e31ba570c32d023e1bac329877d1f0d2ad68078b969453401465886e90dd61c843298ae5195d28861418fa313d2) (ReplayFast.packedGroup 6 0x2a9e5538fcea0230fac2134ff5833e277c8a4802301792e465c8855c9fb315747d6c0f50b5d28de96f8a370bc931460e28c50946f3eb480883eb146d3eb62f2878f0f2e3f647d687f49fb31e3c7e78a3787a61c4451b86d11f37333454a934317c128de96f8a369ebf1fec1f5913d079a37de17687ee98f71e9c3d48b4a96b305dca2f851d0fb61f8c9b88f5f227928de5ac85e487170cf41fb87b9146e0e2a5accf9b1fb23fd48088df718f62d62808c7970f1e0f241e581c50ca203ac2c488f5201f1f4c3f74c7b8e220fac63d4ff58f2e1e4c38b945f258e1f8c89383c9038a23d47f8c0eb0ca13f663cb878f07ee0f244d0838b1d22051c2f34f9b9f361792492c3c9124a1e627cdc5e70f1e3f3c7ec87111f36180c5ac8c7b8f8631ea7edc12522ea074a7ecc79715620fdc7d6c3c905da3eb27e7c7fb07d61fc27e3cb5321ae2cf25acc7c316b131ee5a98b5b167a296463d8b249f5b1e5c3c787f107921f4c47a4fa3985632dc64a4f9b8e2e3a642f286e90f261e5c2e185c5258e449c0488f9b0aba02cc9684f9b81221c5c2f28793258e17142e185310aee286c96847118f3a1c4483e4f9589023de621d852a9ed71e741a1866b0f313d8e6668c57185e3c46284920a9d5701848d74e998c2a179a6fbc6030bcd34de2d985e4996f1e9c5d44c7d8f763c4263dc2fd0bca101c2d9879707a63f1c86b43e987d20e5c7484c5181ce072c89e4a4f8f6a0cf41e489a1149d313630b85e697f30bf47d14bc9881e07340cd4b47867a0fdc1e54b4584e22cfe19e83f707912c462ea87c494633cd45184b0b8e3e1d6a3aec2fd0eb92c0e17e875a95ef082c97f4aeb8f6e34da573c43b0a5d2b6e0ae862893c31fdc63e46ed8dda1fec4f04ad9934249822ddc44d0b76179a555c7a70f812a6e5498cbd171e2d62546c7af1fa5026636b809919961d048ae8cc294ff0c3c13740998dae0262527c39f1d2128fe10589f694731eec3388798946f26841e44a1b8166120c2af49df879e0f2c17582988133277c50d80990a5e10ec22385e494370264503c79f21d527f63ca83c893f7182464849f793de19fa4f9c45b27a9277e367809913be27cc58489fb152a082c2e089f693f727cc66040e1873603824fbc9ef268d27ce04c85c113ee1f1430189f293ef17042f186030f7e1f0c3d287f90e822bf45af49f3970a17824f7c44d0bc927b619e83f5079127ae38a8af693bf1c5457b8098936f18542f14933855e1f0a482c7bb1a6d0abe30185e28183170402c85e481331b5c06080990ff21d0457e82ae81331b5c04c48f592660a6204cc6cf11ea030404c8741120a13fc4ef871f147124163fc8afd0a5a12643d187c118de32045a48c690cae24121e8c33d07a1242e17b8f6291eb0304576874122ba2b9a060c6cf0dae02643a087f915fa030447a8cbd1216335c5b28fad196d242e06087f915fa1d046618bc916b123d658a8b1117922aaa2a0c5b70b6a323a060c6cf11ea02642a080c1136e1fe457e8741156a13fc29880370876277c38f87450532242c8b78f6b146d242e38987f90fae242c3c58f79130216948ab48f5960213fc47a854113bf1c4c7ec49b78e263e52060c71301322ad404a80c11ef23e541854541813213fc296852f01d612647cd80370f221e8c4ef871505320f3c0ae89eb136e1efc3038a850a8231324dbcffd136d27ae4f58ba1198127ae7fe87bf1965277e04c8f950a5927460f081a0936f31442a08a8c9273117c22e8bf8926719ac49c428388ba175a0cac059091d03861208a068183038414193c0813313fc49987d30faa1c54388871301321d0457e819501820abe6418b4717923222060c74101820abc6fb8c80855f1d045a240c195ce2a945e48aec813324cc38987110e2a1f543e984ff0e8206544e8809901820abc522915d147d0abe4f68c5d19a626dc54e40c193e627ba04cc9330e2a1c4c4e887d30faa065404c82af13be1c4c38884ff018228f42a08a1c81831f4c57e87410e26030427f89eb0a8227da4e8c9d11d56160c74c49f794362f244fb49eb8fa62bf43a0871125aa27ea4efc7410e2a13fc4ef89e315362744138896293bf03044f587410e2a13fc802915d04e227444ef49eb8e221c5496a89dc855f1f4c3ea8713032a1d04388871509fe0abc4f58adf0a822c3a4f5c9eb0a822b6a4f5c9eb13a209c457542af949e29520cac7b11e6e3e6c3f6852b27be111c31a83c30f31026649987d315fa1c4c38880c1122e1c5427f8099023e0abc0ca9473167d0abe08f8afd273a296204cc7d30e821c4c38882af0132150456d8ad893c30fac4854099876a026458542af8e821c4438a87d3055e3f3c52a42af8e2a1d0452741958136047c27f819302ba065431a8995034a111c13889a10a56258c15682af0ac2511473949338d9e1fe44fe89e115fa24cc53f8fd90e3e1d0427f8a3895d305ec1fd86350f1e1fc251cd16f278631ea4fec9e11fb21c7c3a084ff15d24f0c57349e18d9e1fe456e8afd12662c0c7ed89ef13c228e45c789fc9fb73f6438f87f915ba13fc3a0916f146f4f0c51b4b03960613fc7f887f915fa1b5c08f89ed1fb53fc67ec871f0ff22bf48b78f6a9fb31fe48f14b038e822c0c58886d722ba2c52581c7f90e8213fc58187bd1f9f1ec43f6871f22de2c2a581c74116121f043d28b029f47))))) (q (q (q (ReplayFast.packedGroup 6 0x31340cf85551fe940ce3cd88f30f62411432b903306520cdc84390ab069a082c5458a59150a16dc83f50ab94fa2e3c5a1508795ea2aa45778ae30b6e4902822c79b01c61fdc3eb8849208941fe1959240a0eb0cac3d79272a0af025c8da50218c2e178a7bbc7131eed2ad69b789de90931fdc3cd87d702ee415c55a8797204218e494f83cd012a153c31e864f07f2067442481df01d941ae1059061869a1dfc33e505985fa4d0c1e98b0b124540861a183c120413a6632b86e695f31fdc49185891e6d11de23b8e98956b415c55a89df079e0f2c01482eb07f62be407650578c9a146431b45a38b0219422cec59d0b45414601b85caa08b1b5c38e50418fee1e6c36b903d8e3a1f5a58fcb1f207705dc7db5039865616e4920503393be0f3c0199032a06f111494b5033806e172c9b9502192460bb414c4f41866e0e947a040e39ed6038a80dc71f0c7a27827fcc0eb05da3eea7dec5890ca13eee3fd93a08ebb0bf43ae84070e3e0f4c4914f6b866e3d7e1d383569eab45cc4554f41a24e0d525e4c63d07a627a259ec057033d2c8e28490d70c4e1df431e86e50e3e2782590c7211605293e0a6819a91e70fdc52742f985f220c2071c6d111e605dc0718b1f87d63d7a071c0e311e61b3c0bb8a9517c2333417e8bc888fb160429540e391e605dc5a3847d01c61b4c2978b21167a1f0c58f8b23163a3a8622c912c96432cf43e18b20967b05dc7a2819b004607344ef84090f2e0f4c31c8ea107992bfe9d48aee91e71b4c4794aeb8c7a1fc2552d23100960cac0858663146d2a8e1d6815a946f43843c190d7036219840848f5491e7038c51b847d0fba23cc56f8ad115da473457f48f3946e038c23e8f410fba2a944798aa3239a1f0c5504aa38f862a8a552ca3708fa3d043ee87c3154928de7a080e3076a061c23e8f6b167a315c617898b195a332c51b845921c22bac7c6c63d0e812cf659e860b201a1c445f98c1b14da25dc4bd850906561ea42db8ffd069e0d3487087830212048410281b10cc23d527b5c47d1ed53e1e9cf8b2a9ed731e49cf8b429eab059c8c7880a967b1f0c59e8b31239a2d4a7a0c0e31e8211f45a3815d18ae262c65690d719953d160cd819f01e202f24d0c023006e122a1f4d30513421ee41f44f4188fa32ae29787c497531d0c3284ab38a122aca5acc71701663d5251bcb5d198e262ca1b8cca931732b44bac5b718f11f765848ac90c162b8a388cb430c162cc2071d45f01c605dc38887e307960f343cb8345012618e45ac80b3033d1f6e349940c8e231c5c7c689d48b17023c04a80d101be4e0a071c0e308f211f42c5852f003a25d483c898a8b174e6ca2f87fb0e2211f407184790c361214239844d1e823e1c0198f45051e1e8c3dc87b70fb61f743ec913d096e28dc0ae816f1ff203b47b5858b0b1a14bc5d4944119562f5c8658a8a9ed713fc2978ba90f7e3daa5d4cc6318f22ea46014f878c923d041e487dd1e893dae7fe8cac9e8b00cc2e58f6a9e2319241e4452f9e223e1c2974f1198c631e43048c02956b024401789de81cb03fc8ab40e38da61c4438b847d0c360394071452f985e181464c40e581a60392071c71708fa38e40718031006a19a4345826304ca14bc0ab8a37a61a04ec073913c8a5f00d41fd813b02ad038ea2f8717172214bc04780b30f221f7407183c88a5f1c5c5c8852f011e02cc7b58f4081cb039455a85af0aad23d633582150d15038e47a80e3051e3d02297c7930f2e172c3458173224d11f651b848708fa11d4297833727360d6410c86e91e8114be51b848108fa3d14388852f089a2bd456b8b05160e3c445644fb9a2924ddc0cf4fb78f620fac7e789230b12194406d8c509f4714b47cdc5810b0627827cac3371eeb088c1ac4f638cb61c843734f61a03e2c227a5caf515ae435c5824f49837a066a297ca370a5e3d162e0894902ee19347ca863897bf0f2c1e680930c912f060488093079914be2978711146e120423e844d17821fec1f581e1034210a4079937697832f745eb8bc117be3c445da452f946e1e7429787f728953d06324803902e6277a297c52f27361c4451b8481090e11f423a844d0dd23e8c3248ff502de194406c937703420e2c5758dfb98f61f02575cf6319590e2e1fb87b907160f2409f8f748a5f4e6c3888a370902121c23e84750f3a1ba47d18e39203619241e583c902ba05bc0b9930d04e200e4147852f0bc63fe42d9878f01da3f1c3fa832b0e3e1d3c57593af198e32de649860918512bae3738777196d14be9cd86e90c92180c2ef8f9b206614bc9ce464986860d1401c452f9f4640cc374852f0b4e0f2c1e4809102de05cc9868271134200e45759373051e07c425b87a30c92077c076858b0e3e1b9c65bc65b0f7e331a324c3d907b6169c226818703424ddc07980ef01b21d4c3248cb71e823ef265bc363196e3d247a28dfb098e30a27a0cfbb1f6e3d047dc85f9020e02349974cb786c63d143498f4a8c93101465b86491ec20d8c8105033a03e2d727cdc4031f36407e63d87bea03728dc240871108060f4c1fd8f9b18f61efc30185e30b8a04ec7fc9377172a06827fcc1df034203bc0a94e39867a2b661fb87b915b20f2265bc40503523fe4a128e388c9315b40d581d310b6235c32486471ec6142465b8bf29f473e8c6654f5f879a0f2c04987911ebd) (q (ReplayFast.packedGroup 6 0x1e543c683868dd31ba44e587a70dd21f044e5531d9c461a4c71f531b80824db474746e98db61ba298bc5f900094c4e3fc921aa61f0ccc1ea8368a60b3a64101827105854be638c88ff0d1542be38790ae920301144804efd835e3bf2808c7fb202140fe384903ea5eb02dc7ab4a018e362802963c717258d37c60e58df09e6f1fdc79b52e980c650a2282c08d0a094b9e0469398a33701848cd43e183520f8296cc2d525b146ce34991b300b94b6e0d39134a5ab1334968c04300e523b64398819235a001c93e4005a826131c88988ed002e00149a052bba08a4bca79bc7b10fda0bcc79b52b58f6e1d443f752a382760cec1ab529d81fe47ba948c7ef05da0e2c1e681150301472e17e840a8e871d0c8e5528f8a3218ca944c2e726ad49ee1f983f101d949e6380891f0d7549ce04780950ab949ae04880950c71490609b8386a47b03bc05e521d82960682905d18910291ad635a8798a15b192485647118e222d727fac4871fe947fe2e085c522bd42b686790ad0071478e0dc915ea3ab05d40cf51d38682457a8e6c03902e62f7a8e4c4810abd470e1518406a35f11d42e185e4a07f1ce43804fef8122024c1e74941a07e25047f74ae195c20a5a89ec095227946560ef81a0a31b072c1e5499582ea26528c2c2e105ce1c028bac2e1052d3d760248f5ca2af0cdc1ab51538386457a8a4c27523f144fe19b92f6a27b10ec01c513781d60a5a89ac107025d442e175829e962b2c5452a50fb8dc609f2872c4470a5143760cb815aa17317e49b450b582e218d2856cfc702e604640a0819aa15700fc039506f88724112829cf0d02a1401e83790070546414a84cd03b07052c5655c82751629415e382873f052d411619c833b00713fd623a8ff4a0770cfc81d504180ae4a8a81dc341007140ce2bd85a8a01b018c84c4ff5a78e0d6419c80389f8f433c2f14fb78342067c0ed915e9d8b02dc2ad4e459c8a4a947624f8f8f2e0e0a7becbe1178f2f1c3058bb49eef1fac0e48380970f077c5c34de183de37827b0c5930ebd26562e486349263199c387828d0e0224c40bb89950fd60f32498c9310e1e0a3405b821f058d3d2e8f3885a9e831c3c88c4931851a199c38787050e02160c49885289e572e142f34e39889a1a02633d00d181218246334c6198c2182c3038c0e98c331843048c009bef151c3eb4bd7a61a066a549c27115252bd60bb863895b30aa49524ad78eae4ab2554c71f1d312a4e27f86ea9517080c9a34a798a6a4ffa52cc439096d292e1d0929c947f31441aa491d88be247251bc7211e55271e901859893732a7c1058b16936b328c5208c5c92930e94213493387f605bc1e5491d88ba2ff236ac45f08ba2fc2249c65702150fa63908b1e87170fe46fb83c881c72474301849301c61b54660838b0f2e2e842f18c708717124c0718ad71292329c48e8cbd151e1b5466083b51ebe2c044998b5714960fa459f838b197e2f6c1389057034124ce4dc89b5030e1ea41958933069e0d342d982050412324451b860918a611dc613491d8926038c36a8cc10e3b41e4648449389260ca419b871d160a32c4549471d89261e5c56b82af1552271c53c8ad70cae124c19e879701c60ed448e8a3f14b22a2c38e8a849553124c19b8a79067a2aa253cc6d509260cdc584879715ae29e454a4a9b83c22f5a4e3c49315ae1e5c0bb929f0c9a271c31c4a798cae28fa4e3c5e5033e153475b491ba5fe331a249caf512362a4c07184931535246e71c8af501c6247456b8949076a271c5428a8b0e3a2b6452c471d9236061c38e87c314f2182423b8a6c938f2bd471c84931bf519be33789c69c731b5457a8f7d15ea1b542498a94998705dc1e54af59c72330c56b8f5f12922bbc57a85b90c122b2423b8ff502ba3d2a71cce391ebe2c1271cc6d51e8238e47b04f418cae4edc1ac4e5d88e21792661c6d51ebe2c22432c8cb10c92ad64008f8e89272cfc1c582710342025c24949f784160d343bf89f6929305dc1e5879f0b8225243f48ab498a3084c110803897bb18f427f862297af0eb494e4ba98e26157a56bcad701c62ea463893a919212ea656b86d501c63302592c56323052c8e9018594963f3bac3ad82a31d312bfe138871f0dcd2b5e7b586d5157e2b5c57f8e3927522a145c78b4a95ff3dac36a8abf15fe2b5a554c7c315512b5e36a8ccb19322c2456b8e3916b92b5e2da865720fd2afe63c8aab18c52a960ae819a94971fe41fb87b9168e2bf43f7816f175126ee22f845d17f523ce22f845d17e521262bd86508dab2c7c4798a4b01c621246298cbd137226d40c383b516ae1b54653914b1602324438ec32b069e16e43d78aa48dab292c07186d518e221240bb85c1129218e43268eb68dab038c525884918a61e6c64887f70fae1c7436a8ea1184d21260718a4b17b62a3c7bb8cbf05fa21244dd8e5d0fee421c6288f369497292c55f8b051526082c97f86c719852afe55f903b1e812afe0718abf1eee410255fca4b17ba2a4c82c8cc8949741147db9033208a05bc84383d302ba23cc8558a4b157e2b5c1059231069a1e047e34ad795ea2c8c56b4a4b8cae292c5458a5920722a1255fcf77157e4d0c5ad8b8f160d2afe32b8b2517ae2f3c81c8abea15740cc822816f210e0f0c97950878fee3cdc57c8650a06740cc84387972041421e3fb879b0fae) (ReplayFast.packedGroup 6 0x54a6a94813f1cdd54a60d2930d1cd9549e9268038aa4b017473f552384da39e2a90c1431cf1547e349842f0ae612ba34ec6a30d39547626c89a69dc702ac0d04e678ff203b43a184990af61dd272ace671caa131c85b4e67897e130c7334e959d2a3b8aa8dcceb080a33baa8ccbcd1412047c5604e979d2e546474a8ee8aa33101474a8f089e5b546479685391d05546629d85351d014ff69fe939498b7316c66855018aca13142cd54e5aa023732a28c05909214fd602b879d0f3e4fd2a1bc535272a1b8c46188b70a1d4fd621d94e4a72b14d4a1b5385a70a0b1a93bc1ad24ed125e0f48496826b13449fe859a823304d408c52a1a406165a76fc05725413ace00b84a69d3f0f3c0e183c8868f439429483470f3126ae08a817e933f008c4b2c037091d245632d939482a7056c76f8152920f241c48a495d812a024c75c4959933e181c4d549478e2e4fd2483c90712ca25744ac8947129f09d44a74e93811e024c74f494f812a023c049809101363acc749850902be253a9fac48124e54e1600f802f062e08aa838c2751d31386e04a809327e9376e0478093270925f62b5897c88f31c5c2c5847924e53766a288ebe9baf376470d8dd70546376a70dc2a5054e386a715c0dd01b61b2c2004e19812602448384dd99bb238641548e2a868f00dc01a8346aa2f120447f92c6aa2b00d42e395138c7251c4319551197be0a247884bdf807205f45ef550f81260254753499d8e32121c4ce550d851a256ca85c2c701e602ea335c66b042e4b1a198c33102360d3aa84c6c91f41541e3ce87870f0a1e6c36e82530d75541615a91ecaa07131c6b25501898e3702a7fc62f21fd04c60838130a9fb16042c486fea9f71dfc1a654f991522332a7bd3cf0cf553d603994f3a4724f22a78c54901ea15dc2d554ef8d923192a76cf87181926a64d494d0a9d707a4a74c2cf24f9539e601811f141d533605782c8a993098c67649a9810a180c4d494cd299150ce454889ca7434e84a198072a9cb153424854e38aa23f52a70c11f15bd537e3ce879b0f422c3c08f8a3ca9bb091413754b1836644d2631c0fd059126a63ce87870f0a1f443cd879f0faa26a4a648c63193232440ef85d527aa457464a8c930e8e1fbc3f6870129624f32a6dc53727fd536608f8a16a9af535c6dd8da1099209b467854d78982133c6d1826d19e5535651a811f18f1534e36c94d18f361e7c29754cf8f421e6c3cf87dd0f3a2a541058cc0a5431e743cf92a09547078455154cd8336056c0a9839b2619532e02693a0a9931e7c3d08a2315de047c6314dc38be617bc6e154c78cda1c02553c1bf03722a9a8f2c72123ca4f12a62c66d29871d1c38049f987aa4324203827113f1530617b9304a97f09d485f54bd888e18ac29854bb8ff60fbc80554b987d61092a5bc289079d4b0e01192c2a96b12042f052898b124a22a59c74713c1275629089d4a96316242c08faaa31b07148c64905a0762412a57c32f069d52a602f82cd106146ae20282d1235500a601b802f0052008c7885227a44e488aa4ec9e120ca248a7edc107034e3f6a9fcc4310a1e4fe4233523d80a248f281fc66d207d3a56a54949d1d2919661548019001221bc410880d1bd2083c32c84550cf552b6988872113b10e3e1c781608e731ce47d554ab81260bb494e54a9831e3a52a53c2db04693e3e3c78f8e9d1b15cc74654a5835220d2a51c7530b121fc2a50c2ed053d527e2bc84b89d2b3a740c48e94a93b06347bf549b8cea1c1aa4cc86111150d461968350a92f00f404e5495821a04baa49d373052d52462c0862f27e1523e0e183c51d4541e630e8646941b283483c8a16a91b16049f8548b8c3a0602a44c6892861521e9b990d2a44f489c17f518185a24602a42c2db11c5520e26a8f84a8ff10cc2b584a8a8fb00f403954798f4e2cb27bcc5771ef151de0bf94678042519aa38c1c502fd51b68c4885c8d0b1a14a1844b383d60a8c2595467806a1232a32c037006a0d1c9265207834e481c096546381160b341519166a8c3062c023809ea8bf229c414545d8afe110494b545b916212a4a2cc013003245b2a2ac4c50b29513621d847ca6e31c2c9b847378aea1cdaa25c7d305852ad61d68ab4a877148431c4e699cd201ca941c059250608aaa1bc5630b2d50c602c822aa85b41141ab54298b0214a246cc64502d2462446c54258e1a0efa8f2c5350eb132be1388ef68e7b32bc39e86fe943f16948f243ed83ba0fb421148fd91fa287aa11c38d229d50861c68160a60b195c982867ca83f016489e52ed8a924bb2a0ec61f1f155066149828501c5468e0dc809101fe468aa0ac1b902fd504e02f9232911f0c042cb88cb111d503e01f8109031205a49058072a80706d42f79134a7db15c4a0353e78aca17cca03526f81f6019c0e5926ea7c7024c17480eca79315ac21984a6a78f135443653c3821206940b4429b899e14e425041ff85360a5c0ff86fea77b06ac0e953b3821e23da992c03f26494e8621784c127331754232538389ee03ec81953718cce1c029b7c73b0e014da637887d6a6cb0f4c575536387ae101a94fc66d215d40263c8878f02ee402494f460187360e022dec1070b7a18028d9c57303d246ca9aec6fb0a554d6e30a92e0a6831b7c3a9533f83a247768ee80728dd31ba44d4532fa04e4c8e2fc902e9397))) (q (ReplayFast.packedGroup 6 0x159c743822f2b563752133c4e51f4108bea978e7311da3a0c0a785671d0e072c73d81c91cd60d8c0df8e6f038a4c9c1339206829f23b474181a3045e39ec0e381c3039639ac9938e87029e3a142f7812f109a237c77f414f9c4a053c6ea422f845e38946ea959722f639bca978e7300c6068c16d883110c2075c133c40504cd565e8068e7f2a5e39cc074808d011203147408e6d088207040e181c51cd639ec74381330bde445c2728e849c4b54bc73995970112000c0078e6d0382070c7358e7b1c4a3b5aacbd17b1cde08bca978e730346492c16d82cf244a2064430840703ad45ee117952f1ce6068ca9181b9037a37547368e7b01120b6c925422f8d1a403473f822f1baa139c8068e7f01d212e2117d5a52a5e39cc16d822f1cf645ecacb55a58d1a403473f80e92b4a398473e55a58086569a8b4c073001212a2806c8ed1d0640347358565038239b404481a32a5e39cc03181c71cf60b6c47188c103923a1c8b48dd5098e1654299883111a603a4323861d0c3e3a04a0993f1008639f28b4d00d1cd645a40a295a4ab6312fc82a55a591da3a0c8068e6b03923a1c74284c50bda30428b4c8ed1d0615948068e6b038239b404481a32a5e39cc03181c71cf60b6c41888d303923a1c27d8e850bda3bfa806c8ed1d061594a978e73034640342fc8e870396071473d8e6d264e0b6c1b18089233540364768e83201a39bc2b280052b4140364768e830aca54bc73981b9037e06f47368e871cf617e48b448edab4254bc7398063034623b473d81c70386072c7358e6d264e3a1c04495b1201a39fcad28e7904d23e1473b8e7d059e010c8c855a58aea15b474495a51d0140364768e7b038639b404481cb1d0e071c73593272a5e39cc0d185710bf2103480691131cee206491195b2ab6312f427584df1cfa39fc0218e25081923b64769580ab4b11044d348edab6239ac0dd8e6f034610140eb95b11cd60704736808903923a1ca978e7305b6018c0d1885b10c2238c47685710d1a569473f55b58eb24662ad9c25f1ce156c6a978e7303463ce2ad7c7690b5d45ee8bd9224ab4f54bc7398063034646440448e6d0382070cad355ada6e60a7aad5d52f1ce6068c0e481cb1cd656a679c8e7aab4f492473d55a58ada517474055a39d0a3f8473f5597838e070cacb8e6aaa9b553473d44ab895639f2ad0d5231ba9567e12b8e72ab3b13747d0559b89ea16baaccc2551ba9560e1699582ab2f439c7365595a44639c2ac9c24f1cf152f67428fe11cf938a63158e29297956462c39296ab1f071c09d558d808255ba929c2d105be39dc74481010afa494aac5c5f3025a3a140d3814d1cdd56261cd8e78ab0f03f494255858ac610c4287558384a639da12ac2551cf1560673b957f84d239e2abec2f3134e161c01880ec846f0edc0b64133836601841b181332376475c8ef8015046d04ce00780110265447e3ab82cb05de0bac7398e752a8a39c44ec911f2aa155ee3ab8f32aaf33a04a2e8e7eaaef0b341519227108e4822abac5f92ab143c62b390f0aae712f474180fb2ae348946ea556f9cf20924738556d8dbe0a7a130c2611ce13c0603380f901d9004e74380130bda426474240139d0e54b4454807b094e004c0048e7900e60dcc1b891db1ce63c0473d54a783520b44471525981160b5c8dd407b80f64264a539179827e39e284cc1471cf101ee0a2807a827345e411a4081859e0b5473b92591ce901ee09e807b02723a0a03dc14300d215942b185691cfe3a047448095088251747d080810f761adc03d9098a94f056c1b994a71ce555ae99e95678aca158c2b48e7f1d023a24a90c6a528b9529e6ea835d0ac23a1467f815b06ea0db41b88e7b02723a0c2b284d11cfe489481b88130d1a529a09cc1370272548407d8152aa4304e4034835d1d0a33fca908dd502b60dcc1ba836d1ce6559c73f84452ad3137c7fb54a7a316529aab3c0cd0ac213242b585731d023a2404a80ed05da39d40f79565846245e491255638882431a040c561012a15942b385691cfe3a1c7448441222e020482f55619cf20dcc7395319a49a4c62aa9c2cf0aca01942c485831d0e3a0404695531cde06ac8dd91b72ac213140a78e84aac34f242fc85ed1cd6555e0a28e84aaa702342b280652aaa554c8db91bb036a555aaafd555008201cc40988a92a663a242c485831d0e3a049e485f90bda39acaaec1411d09556e1518e74aab304ec735526f8ae249bc7435553a792554caabc13d1cd5554e2f9955284cf39dc1338e78aaab131c2628dd52aa7052c742555185460c02aa7c3731cf155361b78e78aa97018c41a916d117e006428a472f8782036417582b3190e0c9c36f874b0eaa1cbc7445475811651d2aa4ce752a8f4c2c736552780b233fc0d181ab0352069c0d28e871cf639ac736857b00d202440878651261a1fa431683792212549a6f5c235233a462c0018deaaa8b54fca9c55438d2615cc8db91df0952550600c805c829f053c73c553f85ba131c7464f798a8a3de2937c56b0aca3a04741809524dd54f63179122aa770b3c031916d106645940f381ef11ba0a8473a87312612434c36f83c113bd54e66ea826184c239e26e5c0030022372a924d2491cd554dea948e78aa6b092473c55339cee0b4c2638e8d2a6339cca97c2571cf154b673c952b8286051c6ea84c91d09) (q (ReplayFast.packedGroup 6 0x3a240d8861f1fca1b8c41988350d5e204c421885122e222fc883835f1da24dfc57d43b98d623a0c0628e73046e39d40f7856100c6043c73680890102041435a8e890b12160c7438e8103620c6441891bb22da463c8db868f0d2a3be49e483b90be91ad60f78561021e39b4040805d0d2621dca3a88b303621ad474384330b023a02358c2371cea158406c81431cf60314739810f1cda0204016857900ee15ec73f8e891d0e1a4c0d89474846f050c73d82371cf20dc4a9442378ac203147398063021e39b40448081106220cc8dd8835231e45c48db88bf046e3a24358857f0aee39fc74186932a821ad62b084a911d21314aab8dd48d63043c7368089010215840628e7300c620c48c78835117e08dc74491bb236e04140198e810d5e0a7c1da8ef91d0e161473f8693086654b425446af9d023a242b080890102018c41a88bf2376476c8db883311ba1b7c758835f0c3e3a1c2c2857b1cfe3a0c34984330e6212a42c9850e86bf158401a80210a2a144421984310a6639fc73e848d097a136cab842378ac2041401985870b12160c73f8e871d02187c77c8433190d050e0628e7300c6043c736808902220204082803307a606bc0a186b5231e08dc2b085870b12160c41a8e7f1d0e3a0445f861f1df210cc1db86b10a2908de35a918f0286043c73681af07a60314739808902260444040803319fe08dc34686ad1cfe0d9473a86af06be1b7c37d8e871d0215c430f954a86cb06bc0408105006a07bc1db947513b205b42b5886f0c3a3a048e285310dbe0a021afc6af0df221fa11bc02d004e053c07686b5231e050c0878e6d035e0f4c0628e7302260444082803500661ae498b835f1d02378435791051cea187411b435f806a050c98b810f1cda06bc0628e730222044c0168027029e03b435c86b5112e463c1e98105006633fc44586af1cea1f941db8efd0f3205b41b2835f0ca64a02445c06319fe1b7c3f287990df2222a98bc143021e39b40448081035e03147398063006a0444089802d004e053c07686b9106a22fc35a918f07a604140198e87262e3a0430f8ef9076e39d435786df264f14542198872a62f39b46f092538c6a14c26f0c0630dbe1bec445cde11ce91ae635c8e870ae221ceac88e7e8d7333fcac88e7f0aca3a0c35c856b1d011ae692985a50e7611f235ac143021e39b40d780c51ce6018c04481130222020467f88310d6a15942b18e7f1d021ab4a2e46b5806a044408981431032043c73681af011202040628e7300c620c40168027029e158407686b91d0e222c43983d3006633fc741933d24e239bc73b840506061d5435a8e7f0ad63a04929868d13b239d437d86aea4a71d4c8b4c6f710ff1f943cc46b599fe1ad235cccff0ace15c473f86b58d5a55cc9fb46b18dbe1abc73a41439d121ad40878e6d011202040d780c51ce6018c35c8835117e20cc46e803502863a1c35886931cfe517425b95691d021364741861f135e39f2358c0810e6e1b7c35841438d7200d47c98e7f1cf20314739869300c6043c7368089010206bc8dd91db236e050ca9591691ba91ae62b9856f2af11ad63db86b48d63043c73681af07a6031473980630222020401986b08d6b1a34744810f1cda06bc1e980c51ce6018c0898111010200cc67f87990cda1ac63578e7503de0edc35882810dc63a04a3a8035004e00b40a785610ad215cc2958e831cfe16747fb46b181120204082887f238a463c909816d0ae615bc30e8e7f22463a02357c3cb053d0316aa78113022200cc67f8245018a39fc12ac6b10d721e62062ccff022604440198245018a3a240878e6d01021abc12a8dd50d6a06c4743857b1d06094ca994c878a2a0ed4ab646b599fe031412a8dd51d1215cc03280890d691abeacc8cff022604440198245018a3a242b98065021e39b404480810d5e1ad6ac691908d5f00b4013814f01da06c40d28e871cde4cf49ab953281030b2c3578e890066020435a86a704891ad604095931cee0b44aa646afab06020218cc4c72b41031635786b481030b2c08280350042009c0168033029e39cc16e82db059e0b547448e7b1cee39d40628f011baa02041da8649078a39b418c8299190e0c2c73887eb0ea63a1c92985c90a623a04911920b1df1494e67f869c863339cc16d8e7b05ba3a2418c92078fd63a1a18cce7305aa39d416e8e890df63a0436f82db1cf602041e28e6d076a0b3c73b814f005a0b2c0628f011baa033408280350c3e3be4429885923b622fc28a8009086639fc4d384bd00e5020673982cf1cee053c01682cb018a3c046ea82db1cf6009c7768e6f01da020474182d51cea0b7474480cd006a00cc67f829f21a60c6420083410fd647bc3a38e870226564473593171cfd031673982dd1d12160c74085871cfe10cc2c48e8705aa39d41678e7705b639ec06380c505960414019874b05320a7c15983b5078a39c473681e91df2214c40480412b41020616e8e89029e15f404051ef8fce1be43cc517b8fda1e3437f50fb8a6643b2878c1b5035639ac806d1791cdd22560d590f087cb15a42b9856f1d0639fc740809511dd0dbe73781a706ba034473b814f00de040c73c836f1cf6494c20283e5112a476c12495949c4b15a416f91ba91db0b9c8f7422f85b243ea0a7d5a1029e23b4741900d1cfe03a426884cd2979053e4768e83029e) (ReplayFast.packedGroup 6 0x20401a8027005a053c7418fb30af639bc07681a701f63754328861d0c5e3a0404684332426487c45b80430082143473e8e710a663b32356d30b0ff64f6a181c3032a610ede0b68e6d006a00cc045808d1cea0edc74046958df65282325c693046d0c0e0628e6b036a095473f85f902da39b40408035006608dc3498e890606022c0468e751d020bb41dbc5830df60a7c0be8530860703147358081036a095473f85f9020a22b211bc8b128b212ba0b6c23702d9096e3f58e88846f096c744952f1ce6031473581ad0112095473f8081020a009c016814f05ce08dc07681011d06159485c919b1d0e0d8c130c7eb1cf508de12d8e89018a39ac0d6808904aa39fc03080810ac2160c2c4857d106a3a047438e83116609820b6c25b1d12031473581ad0112095473f8061010208dc41a88b302da160c2c4857d1d023a1c7418261886617e418c84a682db031473581ad010202240308237106a237ca978e7302da0d8c73d825b1d121fac74382551cfe031473585f904b63a240d6803519fe1f84325861d0c3e3a048818530846f0314735952f1ce605b41b18e7b04b63a2412a8e7f0ae2481a0b6ce7702da54bc73982551cfe03147358027005a053c11b8e7b04c215842b2926f01da4cf46ea88eb1cdd098673b82371cf6096c74480c51cd606b404482551cfe020408291d70bf2481a11bc16d2a5e39cc18182551cfe03147358027005a053c2b0856501da3a0c07d933d1baa37cc737416d84b63a24a978e73018a39ac0d682551cfe0204082803501d60bcc1768e7b1cea0d8c1db8237060605b42b5861d1d021d34298425b84aa39fc2b9952f1ce6031473581ad01120184040883322e2096c73b826100ba37542fac0072321096e0628e6b2a5e39cc73c82551cfe15cc0d680810112018441991710d26096ca028e70860703147358089035a0414040919a84ab1ab412a86ab1ce50956a918dd50d5a1a3412a835d018a39ac01a8363060639ec73c81b5034e06b47438e6f1cda1614209930b1cea27648c588130d290c0e01a80c51cd609541b18e7b01021ab434686af2a463754358835d029e39e41818e770822100403094751cea4c2c736808922da492c41981e9097a2374738872f222d0c0ea918dd50d5e1ab43468081006a0c0c2c39117097a372c925430381021abc356868d28ea39d40628e6b04aa0d8c73d835d1d1217d4a9d83030112100caa345f59d1200d43ab85f4860754ec181801128d22222358c2eb28ea39d2357c6af2ace3a0a357c0350ac23dba356c035252e03147358081020a15842c2857f1d0e3a040da808d115a15e474180c51cd601842b085851d0e06d4040857f1d0202344718813006a17bc25b8e8509ae139473e92d51ba909560628e6b0102041401a82550ac216142bf8e871d0206d404691d70bde3a1435684e3096d1ab612a85851d0e03147358561036a02042bf8e81011a018441991710d1a1aac11a8e7284ab00d488b84bd04aa444c40c868faa4655c21b2c073000e08c212ac0c51cd61a3c06581ad1cda045408b82551ce60d9426f8e8286cb0d9473b8081006a33fc94b868d0d5a08d474488770eae226c39a468f818a39ac082812c8967372c8ce4365818a39ac0308081006a12cc17182e505c239cc73d8e750366022c1b291ba896703147358081020a00d4013802d029e33fc0768f0101fa375473781a7025a466c8898089000620647368073022a045c25e911084ab0314735803519fe06d40d381ad1d0e39bc7368fc3022a095494b4365a3be4b5c6fe423790a6477c0f783630461031601a84b31d120d9443980c509663a241738e77021e39b41798e7b05da39d41db8237010239e41368dd52a5604fc9128e6f1026101444883e286cb03142598e8905e239cc1768e7503de0bcc73d80eb021e39b40898111010233fc34686ad1cfe0d9443a927c896703142598e7705c20b8c73a8e730d1e21bc357868d13b11abe347886f018a12cc73b82e31ce60b8473a81ef2a4a03140758035252d1a3e0878e6d018a12cc73b82e51cf60b8473a83b705c639cc0f7823701d602040828035238a4624140816d0dbe1b8c30e85311d0112ce3478e73021e39b406282ef1cf60ba473a83b70966101480644b3896655ba130c693288a098234ad225097a445a347c0350d1e15a42b98e832ad239fa347d5a1046e018c0878e6d011202048dd80c501d600d43478e7f2a5a550a347d297222e1a3425e924a846f031407580d7021e39b40898111010200d4013802d036206940d78e871cde39ec82f952305de3a246ea8e73046e39fc74684c92ab908de67f868e818b044c088803519fe08dc0628e7f0d1f443c94b45f5aad23a0a0a1ce810d1a5172062c1431d1200b4013814f046e03b40628e73021e39b404086930ae61a3c73781a50be91a3ea91933d2aaa3a346ea45f5aa5a516a188c3b51df1050e0168027029e08dc0a18e7b018a39cc031810f1cda022408981110102041401a803319fe1f9c3f587991d0e06c41dc8e810ada4d9c30f8831106620d4442918f22e222fc77c83b50bea0a7c73a9475220e1a341ae875308021d542018311060639da2fac6df0cda4c9a1dcc6f724a50d7e1b88e78846f031473982371cea07bc2b081431cf6018c0878e6d0112044c0408105029e0ee473f85850afe161c743863b1d02)))) (q (q (ReplayFast.packedGroup 6 0x7409d835d1bd5192e349864a803b0954741801d0c9701ac744401d8d721a34a918dd52b0254bc7398e6b04aa3a0c167814f1d1a15cc32584bd003a51d42fc8e751d0e15ec87b932d22b51ae6ac0952f1ce60b3ca918dd500be1ae474486930ae626fc2fac5f522d91ae612a806b1d05095624a95812a5e39cc16795231baa053ca9f8255098e159474488050d1a1ae473a809305da03b40348e6b0e5e1bdc04688f91e523a02397c1b3105e39ea35cd52f1ce6548c6ea95812a7e3a2424a82550d7239ec179872f105e39ac70980911cda06c4903482f836a481a3edc76322751cbea978e7301161594a918dd5098e560416786f780be1bda35cd52f1ce607bc04585652a4637542639581059e017c35c86f791c61bda35cd5231baa131cac0952f1ce60b3c35c95648def204c91246b9836639ac1ae95368d6315142d546af91ba1cd2353c4c700e51a862c684cd1e5a4ff421880730e42204c45a850e8d1f07a40208073041e21ac40d436582fe39b218cc565097e4ae212ace7f1ce60954738868f1d1254fcad04255859e01942b08009029e551474485830b123a04743808d08660c6412a883311c646ec8b88813236e129caba835d06ca54e212ac1ab036a39bc735952304aa37549e488b3103a4892347c2cf05ee160c74085891d0e0c6404685612aa63754020955f282606ac73744abab26161473b9297087239f402184411d021a3c74284d10b0a01cc9fe87571d120bc4255468f89c63c8a0fcc1f906f6091225ace6b03664922255c81d1196204c45a85631cc239f49a2804327fa10c4933850f0eaa4d0474443b78cce1a2a174d18b1026488a035ce792b3e55fc73b8e7900d639bc3b2871f0b1a053c03182cf04da098c6ea8e7103d20c24911835d1026206c8f3918b111a49f417495b50d1a39ec3f595771d0e39d40b68e031d010c0e9af8e6c85d31c7c17995b51cf509860d4813280d70dbc74280ff0eca15f413083031cea204c8f382e91ce60bc4035436f81fe1d942be959a8607548c6ea857d244a133c2648e7d1cfe1a9473042e9829e462c4ec91070d1a04fc73583631cf60bcc20987530dbe4b62130d5231baa03fc3b2857d029e024c17694ab250a01b400e8e6b1cfe053474285f3244a48e49e48e811c061bec3468f79095501ae0a7806b0d4e4f8c12687531cea39c436f931084b710e4a8e42558bda557211bd15f1cd905b60d59366826710140eb40c5820223b2013cdd5004e0984065806b1e7239ca013c081029e009c173927081030024017801f00620254740856b1cfe1a9426f84b4804f39bc6ea8e77004e15840a780ed010239cc3f5836f1cf610146ea80cd2a6a39c4353922710f2556a040cdf304c1009e17882f31ce637cc73d400999fe00d412a8e7f02da39b408a8117001215842b985710ad63a247438e810c5e45a42984009818a39ac0408105004e00b40a783031d0e096c09980091d120edc2c480ed046e4cf417442378266002474483b704b603147358081020a08dc174c6871cdd08de12a8e7f2aaa002474483031d0e548c6ea80c51cd60204030825b02660edc350882e8013095473f80091ce61a4c1818e870266096c0628e6b0102009c0168237034e39bca918fb31baa54fc741413384b6002473982551cfe0314735808105d21a3c7448693026639ec17282eb1cee39d488f89d91d0621dc459936b2a3e3a048748e7c8d1f096c0048e73018a39ac040810505e60bb473d8e7503660d8c93142e984b6002473983031d0e05b473680c51cd60204082862f1d0202341748e8905e639ec0d9924485d305b473683031d0e18bc740861d04b6002473982551cfe031473580810d2604cc92b8e7b0dc60bac73a425b84aa39fc0628e6b001239cc1818e8702da39b40828027005a096c0d381b3025639bc73d95230fd6375435a8e891d021a4c21982e91f663a0c47488af2226562c73c42e981ae03ac87f83f102ea3c9a12dc0091ce6095473f82e91cf6096c17282eb05e639dc73a8e89011607bc3ed425b84b60edc3578e8884b70314735825b06ba0ba473d82551cfe018404091bb23b61a3c0048e7302da39b40628e6b00c20204019947522da39d40f483c526124c2c73893510542100c8b38e768d1f1274347425b85d239ec1818e870d62096a174c2551cfe031473580091ce60184040836305d21ac474483b72376476c8ef86b9093a37941b295391ce11ae60408009233a39ca358c0091ce6095473f80810d264674357c2551cfe002473986930e3e0c0c743816d1cda00d4045808d137e39d474085810c5e14c437e8ae485d3002473983031d0e05b473682551cfe00d407582e90116023473a8e8105da18bc2988e890dfa1a4c57289be85d3002473980c51cd6018404091bb23be0ba474482ed220e39d2174c2551cfe0204349823480130c0c743800905d239d41788e89011602040628e6b00c20bbc73d81b3106a22fc35780eb029e1942357c16d1cda095473f861d0c5e3b7474046a183660982004d59904aa39fc0628e6b0d5e020408280330d6200240d98e7b06063a1c0b68e6d022e04540198cff0fd21e64350958904891ad62c094fe8d630c0c743816d1cda053c0468e810b0218bc328400980c2466c41a921f06ba22cc00482450d1a23a2357c3031d0e05b4736811704aa39fc0628e6b00c2) (q (ReplayFast.packedGroup 6 0x31264388eb8937726ec605845b189139c627a85a6800b15940024e6f834e074a4a4c7ff129139b63fd8427084a4a243f74e6b80da41ba035c56f00d5398604b82a51281396e22291169c430bbc90a4dfd81e202fa6f9c0571f9137ae39d8e329bcb03dc9e64de18c1a233446888a910be129c06581d29bab15c42f684a71b9753e43064cff9c421fc2646c1c705de1002643c5770a512f5e26f901295f7133c8ee93bc93b30424992497d85b6504a47cc4c329e923b62b6933691d701540cf48b1811a25f206dc0d101b6079244dc2751ec5225e38a907291170e4c8a74889888a12da43ac705058e160c9f948738e1a512214ec037052e0a74176896690d7148472648518cea08da421c3c510ad20be1d3835a900b1c3c14682c68e6b1cec3f740758e7e01d237bc4830bc91ade3d38c8c8d43086c1c7464b8e360b222d1c33528420e348fa84248a2315dc2a4852c896b02542c09354896707142d144ab867a474a208c49d208d0f9672a84cd1cb50dd633686670db90dce38a871b0b550dc638c868a86db1c7c9b843658e1e1bfa1afc83b02490c263038a4086072f5c0a842558e1e0a3438242378a421972069c0d301ca03fca0f855a8463155c2ae81d981ea02e20a7c71b1d89050e2b381b711c5030e17993588103063c8d5407b85ce1da4193406b88624cd2013c057227900762a480be8027146c008c70d1f5500262a69376800f54c473c8007059e09a473b4007800e0024ab580092a46009c003810300223a0400e82548023004473595230ade15b400940278012032c0088e6b000e035ca918dd5029e04041f28e831d12159c0138e871ce61facad44027803a39fca918dd50ace15a47438e890d6e12aa00ec0111cd6001ca9185650ae615c4741933d00273a240138e86801354c400980111cd6001c06b95231baa00240a7807b1ce207a404088131032479c8c5886104620d7473c801d1cee55dc73a806b0806104c73781a703a2464c0c38089060501aea918dd5029e01ec73881e9000e035c00980811026462c118835d23ce007473b95771cea49f40088e6b00d64c2c97481ad1cd9020603d8e712a46488c6ea407b84c639e2035c0111cd6548c6ea808b0112030c73a8e6d03b245f200ec013002239ac00395231baa03f473781a722fa39e41ae8411003a022c0449548803b0044735800701fa39bc0d381011d060364a918dd500be238c8c88813008648949608e7d098e568a009c0111cf6548c6ea952f096a39ca008c009029e04ecab0806b1cee007473f8009029e04ec03d835d000e548c6ea805f045a0b3c04086930c963a247418103098e077c09f92252536204c8c58013046200443f587b9237639ec74881af06c902060358e77059e548c6ea801d1cfe00240a7813b00f654b4402406b8012053c09d806b06be39ea035c009029e04ec1ae95231baa01ac73982db061256ca035c009029e553c09d401da13200240a7813b00f60d7400380d92a46375467f801d1d064cf40808e6f02b639dc1b9837106ea0db47398e7b206e0b3c0d4868d1bd500767428009029e04ec03d835d000e0364a918dd519fe134400e8e7701fa39bc0ad824f06e20dd41b68e731cf640dc16d81a90d1a12ca00ed5230b1a001c17b91790205001e00e8e7f0286001c2c290f11d0d001e00e8e7f2b0254bc7398143000e39ac0d98e7b029e06b4736809100da06d4743905f1d1201ac7418757265a39d4167823710362234aa88e7904c639c2003c06b1d06020400e8e7f00da5604a978e73059e548c6ea8009029e04ec1ae82371026462c8838231046a39d4003868d0126517473080ed1d0239f417686a11d1108de0358e83003a39fca918dd525aa489473e84bd2589050e0358e830102007473f95812a5e39cc16795231baa08dc73e8043099a504c6e5808d028508de040801d1cfe5604a978e73059e548c6ea805f087208dc8dd808d1d0214443468dcb0beb12f47d04511803a39fc0468e810afe398211bc01d1cfe08dc88b8237003a39fc2bf8e81011a12dc34685f4846f548c6ea84bd253501ae0358735003a39fc42186f71d023a2400e8e7f0af2053c036873510a220bc9968e750dc654bc73981ef01025604167800913b221bc43b91c5116e226c1408731076a1d542d585330a2218740b1823690a31bdc740808d0bea007473f873510871a34a4f45f581025604a978e73059e548c6ea805f0be920be73d81b703523a1c7378f2322b641b239ac01d09be39fa37bc01d04ab1cbc73f408184aa020474142558dee3a1cac0952f1ce60b3ca918dd504aa12d473d801d1cfe01b42b485631d123a0404a905e8103007473f80811d1215bc740872f89be3e82040c6f71d0e5604a978e73059e548c6ea8255096a39ec00e8e7f00da020482f46f7ab0254bc73982cf2a46375412a84b51cf6007473f806d029e159c2ba856d1d063a2474082f323491ae6352935284ab00240a786b8803b00240a782550196007435cc07b02750956004814f0dee0d74aac86b92a463754ac0952f1ce60b3c12a8e830c9620142648e85034e39bc0a68e788def54bc73982551d06192ca918dd52b020b3c11a887711361ae40358e89100a130c73e84c91d0a12f41848e712a4e39bc0a08e6b036a3a1c83687550e691ae6a978e7304aa3a0c3259581059e548c6ea8009029e) (ReplayFast.packedGroup 6 0x7bc16a827ca417447c905944ea39f135c97551918e1e19d41458700a2ef0a3494a50fb8b064d7272bc0931cad3c1e04492469dbb158c0b692ae9357070c1e189aa9bcb017c16985732321323606a80e90b5d21ee1f583c890c7182c53648398ff21dd43f680fb09f240ca379c0530921030e1be8e9080cf030c03380f7037a0fc40f2414989ce3e82033c14901ee06f403381e5082e39f437980ed07de38aa379c06701be149476e40c381ee019c0ae887b1ce632346f2809501861bcc31a879310711bce0ae887b1bca3c1c3c386f310c53c762b4957a9e0f057403380f710f637946468095018639cc41cc8390e01379631b86390f261fac3834c8d81be149431b863920be1e4c383487b81ee019c0498de50a4a18dc31c905f0f2621cc37f88398e1e20447a2427b837604ea034cf1b1072455c43d8f671f3a01a41a4914f06b60d5c9bd833b04f6419c8fe9351048e3b0c825902b008a06340f78063191a10b46284c8d82120224934880a84f70d6c10d835710f609ec84487910f2e0d6c78d883922ae3d9c7ce81090692369c64694871d86412c022818d054a3c1a13dc35b1e3620e48ab887b1ece3e74084808906920b440d793b5191a3b0c022818d04f6412c48f934f20560bb403190a5024620dc41d928d11c63f9441181690ae6427c04f861d21f6425a43dc87b06b6086c6464ed78fde4a243f8487b86b6086c78d8ed71ed2455c43d906726a2091c825902b1e3a371c8444f1d837a105c1728401066a1ee41c3487b9e363b0c0228f6922ae0d248bb81f1123e4d3c869902b01ce42241b18f1d1f3a0634083887b21cd3c7641c8f1d06ad45de7618f1b1dae20e48ab8349209645dc0c68f9d282a04541ab5177854a3c6c0228f69020e3c1a646c83900aa323405c4ed79e363da47e8883922ae0d241ad83570f2e1e4476b8ec300aa323410d80b89daf069c0838045031e048c8bb8ed71076208c04e82a125ae101a76bc1a9020e048c8bb8837080a465c8338ed7048e40aa646c83901e23f4478d80ef1c8600fc079906722ae0d2496c8f691ece3e740848189034a048c8bb883d0806101440c9089239e323481552d981e23f4478d80ef1c8600fc079906701aa035c0d38f1b020e455c1a4914f06ae3c747ce818922ee100c202840121113e262618f8890730d6c13281871e360d24721803f25b23da40838838a5b3453c9868f1b069200fc0c38f9d021220e641c8122a5af041c0228da7024620dc41d919710460274152904b123e521c8158ed721114b0604582cd23754ae608085ae9f1341540218f889cdb1feca0b438da7120fbc1c68e6ca5631e5c2e185c518a20d62415c55b1056155a948c0b70e362e421b8c21f06e14a163c787eca4e3396c35d526f82be48e2933c1c5030546a66f491a92379498e3a38faaa4af1adc3e0525380b21a24958524b8422087401c524985fe52640eb52458b6e24aa91cc3d5246d177622e85dca40f519ca8951f585b60b5c80c4cc990f20914178937098ab1e443c587972b5927ce088958e89a71e7c917406d80da185488b8fa10b0a12dc4d386170c061e443cb84950e8228843fa93db23ba1f4c37b8fab0bca113424384d3184e1c769ea8c2a89a7134c6658c5713e63302269cc550e3a134c2c993d51991315662993d518a9477607480eb01be192481d8400920b04dc4824ec58cda3b12796c0ff1e5942e695590b8a3af0694a074afb80862bea8e9c51d2a29467604594a88e7b1c2439e4ff981ce3fe213dc1af04f5466e2b59442a2fb14d4ac24659820219626f2c0671bc945e62b295b0a2db1c6c9c34c8d86fa323239ac7f90e6901ee080807a8d0b0e9c9da4395872a52ea0fac1f50d0945a62bb92eca27717b49f6511f83124f0a887c70926dd0fb61cb83ec8e731c2439c418583820612882c0f529c5415e1fc92908f671c2482b46c58f661b127fcc3f11ff12ba63278ae894730cfc51c4f859f423e142ad49978dfe1c142c38996a20703c47ea44d589aa404a2fec0f10bf912ce31784b2a1ff06b4a4a50b383ba108a858c2a5292d396603081b31065395602b843b0a9a1232358c5770d61394e0e1932c883310643eb4e518c5e4412713c78f1c4d0f961f28e55099213142608e5287cb0f9472884cf09963962728d0b109a239421f2c3e5216543c6a1e90968f9f1ffc3e750bb85f61ca43ad50b9a1b6038a1cec617073942661d69010a0df0e54741c7fb1d0541a63ce93a48933193424c503787de1092810c80120e5403611e82410ea53f0e1fc83cc8ccb19949634f798f3a50aa7b7c71b20e53ce63d491609e5b15f406148e587aa4d0c98788e521910f961f290ba92cb25941154191823e0642794d04f1d8e0a948344f018e2e1474239855c9dfb021c02f94568cb315f4ad7420d83d2018c1548047010e21bc32c8821101a201c945833104193be632786370c66070c3c787f49dbb03b4326874b1da318dc3198ea30f1e1e4c7e78ab10fea4c2c3834ecd81360ac2762c7471f561c1c387891e9d7309bc748c2ef04891f3e1d283550f221f3a744c655274d3a1e3d88ed29d0b48f40a845a387de168a741ce6d0fe13a061f58e6d1f9d39fe1e987f4876f1c2c1db4e7d8ff652e273dc603284d393e81086171c9d39e62b285969cef2a2436d8a689ceb0124232945f013d39ce11b87932875))) (q (ReplayFast.packedGroup 6 0xec4728857180e302c6008ae10fee0574a5d8a67247241445818b2b0f021c7c5cb921a8c4300ec4728857184e117c3108c2708be23945d686ef21f12eb6613845f15c200ec47288570fee05745d693cb17712eb622f93cb2882180c91c93d916692e5e1e983bc95c300ec472885718a22db242bc7b10f3652cc3368857038a4c843cc48e580761b7c36e868d17ee2b8480d8b9717fa2fec5d688e516512e5e80d803b0dba2b845fb868d0dbe2e5c6058c0d175e2cac472c7a911c9406e5b78b9716d92b863a3866d0f6e090435d90ed0dfe5254a54870f03860ff45704b9780761b745cb901b061330941848c0ea03705743624bf78e8e19b43db87fb14421fbc0e5885722a64c8401a879928521f5437f4b9782ba3074362c7470cda4d2431e8ffd282a13fc9a0444586520cb41aa8ac4868f4f3c9d3403b868e1e243c787930f2e2fdc3fb8869007652cc3a392631d8a2e5c22285850d8900ee1a38bf70b6600ec4bf8b6c80772fdc1a387f710d21e2401d94bb203541469e5875d0a6a163a80dd3691246434c019905098a32ddca5c8b6e97ef0d1c3cb87930f1e1e245fb87472036498c76287d30d761114628501b8f261e3c87290ed25b203ac0748ae50fea09049764bf7a92e2fdc91448698f1e439496c886897ef0d1c2d9948f08be4f2c2eb8bf59876181c60a497f97ea2fdc32a92ff04064b94561832d0f061eac5f746ef8c065102310d3cb183d0d1e31084ff28ea1e6c3fb86c7068e2fc45f685b70fae1bbc4f0863d0c45163e581901b0c450d1e6018347281e30721a3d4d9068e117c3fb94bb29790d1e7cd852908921ec43fb879b186a52ec537858f176e1f5c377897f1c660d1aa6ccb7729733a245bc54758c4243b4a3a8bfd17da52643d287a917ee2ca4336874704822b92a3ac62121da1b7460d87470cda2b9412094ed0b6e309c22f91ef8a5e175a310d1ef295252e43fb94bb00762fec5328bf70c422eb45fa92ff0406082c1d7835b158518865fa8b0325fe1c7c101820b0e0e538c561403ba9521fdca5d947529521b7c61394d916de302c53394f9175e1ba460389730f624bfc101820b075e2b141aa838d06520ce47418b2b07a63a443d683bd0076188498054f9a952301c17e875d279614ec1588b030406082c38f8ac50e0e538e1d4879506a9536622f94bda97a4f2c538943f159952f6a208603130b0ea491d497f8dd226143d8838d074a2ccc741833307a625fa4c1c74b13c125fe1de835b02be08847a28a108b1f30c43ae858f0b6e260c4bf8b0321761c7c49189e107a618f48e5934927ba06948bf54bb8f364fdaa5cd1ef0dba52a633687470e0d525e5fe915d17ed47be8f794970f361fdc9b48922a9331efc3038beea92f47bc36e94958f6e1d1c8079262a91f301461b8c3125134a246095475983a3004a07cc1f0daa4f2a914cc0d22ba301a8f7c2eb23de1f5438790ef292547be1759229052e07fc0fe874723de1e6c36e5229a4520d863cd8360a45348a43c3940f0dfd48a61e982710fae1f8437f8fab0f2a48a4a3a8ef716e951d656887dd22aa2b323b1c6670f3a21cc3b192aaa8d302a42ad49fd851a27f412a545f890e1792a2cd459078a50eaa2cc70d0a421fac38149d5a54e27543c99458a8b7309c5988b8f14d951662908237291e18daa2bcc0d123a30daa24c3f701c1510e4388798a63f079c98f48718dd221c2a1ed1db117150e6a6c8c0ca53f1d1c94f4a3f8dd228faa15c4b30dfd505e339942886db09c41b654158e8e4f6aa07c7470db94ff61f7893a96e32dc43038b6ea7ef1c3c3eb53ed808650e27abc289016e4fb421e84471ead4fb637491cd078a067a9f1c66d0e8e1c043e993daa7870f140c152978f764a5a8f1c0330512478a5cbc66d0e1e1c1c48f8b96946f196c51b4e8d85ba3a328d9c42f23654e9631e871f14414dfe97780e29d1f462c747537b8aca129a9b7c61d0a514dae30e8168a6cf0d649aec7970bc9470e1ea91c321914d6605b864aa6ab17943cb8356a0033fec3499000a6a319b43a38ae4a6831f4c37f5161852a0f3a81ac70f051a4afc1e6878b0f2a1f5c3f090ae9d03170481a4e398f320f1ca494c7b87d62f047404c518f6e0dd43a393db109e1aea015d2f725ba4d0419d802b16331ba4628402b98f62c641d693b5267a185c96e822125ee1e5c72e8e3900564d043c88329075a1fec741915907a626ac93d9161195a0ef40af8a34a2c319346ef4c7b875a453c63d916126794d1693d8e82a2b30eb48ac53418746453c365533da5ee1e5c2f14a85950a18245365337849a2e8a79ccc3326ea29ba769c6ff0e0a0bb4a494c5585d63152742c3d31d0538e61d1914f1e8a07840d0930d1d092c661d19143229e1b2c97b92dd04060cec99b86e91632016401c84751c722e6258cc3a322864bdc3cb914f16321e447698b9f1e72178299bc33925ed0e763da839ca66b1ee407183f70e69239e29b88e6a64f378c42a91ec925f024449753178fa210aa987c86315293a961518ea4a5db288420052e98872136c06c91169d57022475552d98c56160487244ad8ae612b296bc7bf0ef2189435b52038ac614dc2ca920301414abe86785e4a37301942b991b88b9317242e38038a52b15a43ab859aa513181c8aa52698fa60fdc59f8aff0fdd491e12a8583215d43468688ccc83df) (q (ReplayFast.packedGroup 6 0xc262db8ad113ca4f7431e91550e822b32072c03b01ca1e6c3fb830906a22dbc6028277158a436ca128a67178a302213bc6e912e61ec41d282771d062cac1e98333088a299c9ba942518110d4618480e50f6200ec1a88c23186a16dc1d883ed182e2ce43d7838d159e124ca128c3c871b1ba45be898918463a0c1e983f31f02115450a43518612039401d838d072a11841f68351183a2b1c9cb8a6a87db0ec41f793891c66421c7bb825307d90d46613858f07621b2c1a8458f8b6e0ec43fb893b284a0fbc2c7832d0daa2e3c33e46d594ae2f1459b458f95420ccc2c745a38e1a530a2c7ca490daa2c12230c6e900760394184838d072a1ec43fb83a50b461b2c74183f308c211541a88a6b165e303c19985b50f5e1de43c193011842194c2c78c1e86a31ba43d88e8307a616dc1a88f81141d0d461a889f48ef3195c13a86e70e421b1c60f44618dd20e943d88e830fee168c599833307a6509479c4395872a2dda22ac1e125ee4c840cd4395a84a2dec52e83e90d8e2de21c6c03b088a03921a8c39516610c2607287f70f3600ec1848c0b180a0d4456290db14ce082c97f838c86a300ec3fb916d14ce41645d7430981ca00ec1a88309088a118460e8c2317662b1c535820b16062f1438f8c210e1a1152230c461186a29d43add06b159d163e38692630e8e3e8493c44618b6e11842c786ef94c241ac55d458fa0b216dc3de8a49065a1b1c53893010f5639da230cbb714de2b2c2c78b03065a13fc38f892307a63ce43778ef6872b057c1ca93dc888b1fdc3cd90da86130c242228c1d18462ecc5358461165e0f549a144618fee0cd41c9938706aa1c341018eeb184111163fb844508c22ef453a888b167251ec3888c3c8ddf09c4386870288c3118419985b70fee4e1c38686ef14c21ce636a8bba8ddf0ccc2db83d5268619f653986570f061ebc534446191161e6c3fb85b70a662c7433e893716060bf42c793870e3e15bc386892313c22cdc1e9863d04ea4f5439291cb08c24d22222cc35176e41645374395979248da1a8c7f70f362ddc5be8b6906a22abc86d8a5d0d8e082c22243518612416452e430984364b92072c0e5061230146068351158a3e1c1ca894d14cd0d46606897304ee3e1a1a3c6e90ddd0c26072803b068e2dd41848c250e722b443ad8a7704161f0c1a887788f871edc97f8c3a8ef31fec3bc87ee86a3082c1e9835103c22a948f84351a8720d423bcc20b178a4bfc61f874718751d6e56887fb184a436c3c2875b26924d948f8475b82ba057c50b80b727451ce63fd8c410b6e26343d0827716760ccc86d8a770daa30fc388c70d270d1b5632b8b1f26ea1e0c38f8eae86131ba4072830913121b5459c87b90ddf0fbc83746d58f86181c60b43098ff60c241f78e330e3e1d6c17b91f686134e7ca3c83088d8b1fec86d46b78f72168a33ed0db14ad111697f8b7881cb03942224627a1922caa22ad0bf0cfa09c43298700888b30343e087a717fd039660d803b01ca2dd41a38cab187e3bac1018bbf0c4e2cec9ea844d088a0e3c56884550baa0d3a22ac5b708aa1762313c33307aa432491c937504e2057c53b8a170c431c6c05b82c688c753043ad4461855a118c8e043bb96223faa1a3cc3702ca1f12072c0e5184a1adc63087be81cb16dc01d80e516ea1c341a387b908c2188461d866d24c61d1c38084ff04e2188c31e87f507a60eec3bf93b7088918861c887c50fba3fac3e085d5241d11865ba83470b6e4bfc101915d088a4c043d58c1888ab080c1c78ad1041650e453b944725ea4d640808b9c888b0cb41c78ad0868f16dc3868347088a11545df87a9178e1efa22ad0c904e24e7ca628c3a888b2cd459d87b70cda498c3a3870109fe09c4311863d0fea1c441e987bf0ef60eea1a3c5b70caa0d1c1998eee868f2cec3d283098f7e181c59640e5983a2ddc1848b33068e30c40b286e90e1a498c28d84ff0e8e19b438087b90b6e1b14311944102ba057c31e844d14221fd41ff932d01ca066a1a3cc370f4a05943df4309986e05943e1416385d607fc43494868077058c36b803a84f33934a0b910e82c709e40b18c1d061230020b1c03b068e058c2228c09181a14248ae8c070e8218f431187790f81111622f8f21187e319ca2043bd8a1245ba0b1c16300760ef4606915d180e1d0439c915b207e18f427f83d304e2188c3c083ba877b00ec361834708be51049e58bf4868f058c01d8c05186e16dc1a38c330a12435c870863d0e8230c43d2865b2456258a1a3cc370b6e4a24618874117ba1ce20b2cc370c0e304a0b1cb7716fe2dcc5b7845f16e2510201dc16300762fc45b68bed0d8e188201dc03b184e059460086d508890596613816302ca0d1a1c6c6c7180d0596790850922de1c7c0b289e0868f309c01d8163181224e49e586c71871058e0b1827997fa2fb4a4c87a717dd09de37487b90719058e01d834718022dbc4b88c09181625b460285090dde301c3db816282cb18f48628bfe82c714249ea900522de1154230827904ee1c7c391816321ae189c3c0863d1cfe0ef20b1c16302ca460a377d3c5181511169ea8c20868f00ec613845f27aa0d1c61f403b80762394570844517da215c5f886218b6e25fa222c8e50076215c57086210dde2ebc6028c070f62057404883af0dd24bfc10184451d0a0ef2377c621180a) (ReplayFast.packedGroup 6 0x2ffe5168a8f197a4de465347bf969e1efa5d0cba118e12d3e3d28b4e97e30e9c5f84bfd93560d5a5fdd35506ae2fde23f846f10d12fd61ad822112c52fc6042861502b6055c0dd81e4969f1e9c3d48b4e97df08642c74179844620ba08cc17902312f7e38b938697bb039c7f84bc981b20c9a5e3c05503412efe48581a0977b02dc0cf4bb987fa1d149894bb78b9218ca5dac0d701d616b25d9c58110552ec62d2859f01d92ebe06c80e903c92eb601b829683ff07fc3814b97a5be51dc6ef4b878f3e17043cc4b7f829a05041c34b7d87fa03b25bdc28905850fd61c1838707ea384a5bcc439134d2dde2ab8df30ab52dce485815096e3072c0764b6fa71216247194b6d872e4ff25b4c47f0bc90d061a09240968b1d443a780ec96771f743cc4a6fa73629ba56dc0b703392b0e56180b715b509de13b8faa930b185c4c241638ff21cec38481630e691d063a08b2d22b52ce63288cfe966f1cec384873525261e443c6942b07950c961929140912f1c2483943bf912e1e7c9bf42798ff20efa0b1c16304f12cd61d78a7096670eb48054b31a9461fba01dc03b284e2cbe61787c10f4e30421f6c15f271500ee01d861707d92cae5968b2b12452cb60e58ff108012cae3d887f70fd6528c073908696530c1c18a80ec963f035c87a4b1d8f6e1d1c3fa4b118f7249a2570c3131cd92b6e97085e30b8a3eda568c7fb082e29b2567cacf15a214dc29a8ebc95a3423c29d8ec0959f3b0c84f853921212b36166901895874b842f185e70b8a170c5614acb84762b92563c617284d2b1632a91e90bc904a63d887f713c23cdc0948cfe9587123402b8fb687db180c1f64abb816e3eda557c32705ca0b9c3fa4aa18f261e5c938438d83863d22094c0e90ea500ee01d8129071a0fac55a4a77875a29c24c6c31f13190e3601d812907d62f041d690ef14b904a61c686d702511ba637492ae94eb1ba472b492f8dd224ba539c6e92689172637485c894e31ba463d4a6f8dd24ac2536c6e91dad29ae374924a920b1ba44824a698dd247724cbc6e9132d29963748f2c94c31ba47294a5d8dd23a0a52bc6e91e9d29263748c48896b1ba425a466f8dd219ba03ac6e900e9287e374957c942f1ba48d240278dd2009a50ac6e926312846374941e818b1ba40624a0d8dd2399a4fac6e92a2127963748bde931b1ba493649898dd252724c0c6e9295525fe3748f1092f71ba493d49778dd24a724b9c6e9234525c637492ba92c71ba4a1647438dd21d0a49bc6e92399242e3748b8691e71ba485648e58dd244f2435c6e91f8d21a6374904490af1ba47fa47dd8dd240ea2cec6e90b39192637486488f871ba49e647798dd249523aec6e926ad1d6e374932c8e731ba44c0471d8dd23bb2185c6e906151bbe3748fe28dab1ba47d9467d8dd2417a2d8c6e920c903b637480ec80731ba401c458f8dd2433a1dfc73b051a09e43f6412998062ed41df858f071a00ec3d887f71592539c9ce8b3107661b1c19e83f715fa304491d8c29070a18f42da86030f5604a21dfcc2d071a1e6c01d87f72172309c2c783bf01c616c45618a6504162e3c85f8b45165116c622f93cb18521d1c49183f728b62b221dfc38d0f3600ec3fb90b9184e16c41df462782ee2d1a2d8c38d0f361fdc9fb458f871a452c01d4461a4621156101935912164c0a222c871215d0fb63e28c2e807700ec36b838c87271c4c39d852110d621cc0ff878d06130bac39a42779f421aea072c73b0ff24a4c3f6878f0f1a1ee431a930b221d00ee5ba838d07da00ec602839301ca299c13b8308872700ec60283ed071a2dd43fb879b21b6299c9558c0907262f1456243938fee1e6c86d8a6704ea2ebc1c98eeb04060d6a1c9c3930c4d00ee616803b071a0fb42228c2701ca1fdc53684550a421c34931938718522bdc564445594da30ac1f48454888b30b45da838d0b1e48ec23083ed0a661114301897712f629b450782fd0eba2c0c38f856912460f4c60891cb0b6a073c2ec85950ee6230415682d911c5163e1d9838c888b0fb4222838c88c30fb45ba838d0fee1e6c86d8461186a2ef453a875b270e0e443868b3928f630f2230c38d0fee1e6c1f690db16ea309c2308a610dde2ec49c392f30b6a1c34194873888c330441c68b7507da1fdc3cd90db0076309c1d9923b0c0616d42eb844d08c21c7c49183d30fee1e6c86d8a6d05fa1d748e5858d039a16c40d08097055a0ac413a820304160d6c5824461960629b222ac6c718510fb6601838d184e39ec5f98a4118210efe479871c868f1ee41a3438d995630ba072c71b077d00ee01d86d701c90c269cb8ac482cb1e443ca83390e6a434c887403b8076039438987f902ca3014606830914ce25349c38ac4861300ec072816516de0e34505852f1802057c606915525ae3e3460341658076039438987f9270e2dd418483ed0fba4c3c9cb816487db0fb438987f9270e1f14568939714ed0fb63e28c3686132dd4072803b06a2306c297830887631ba4717873b0e261fe43c28787062e1cd43f6910f0e7a1dd40e582eb24690e363fc90db0f0a0c5c9ac93c103e20e341cac29f29420bac3f7438d8dd21fe486d83171bb64f043c387850e261cec39a873d050e1dd450f87ec861316dca20844d061202dc97a819f09fe2b6a1a8c7130ff24e1a199c66d24f10c2618492451419)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331a735c45f1915399e23685170895398e16082c90e1e56b271ed107046a1a4c8234c5398e211646294c4588b611746224c1f811e025406880df183d38de7b4908906c640aa65ecc1d1cd50eae01a848e80570eac0154c979c6e4204263907680571fec01583a383c20e8a525c4d309190586a02927d059e420a015c02b02c1283e60e80950876258a1d2cfa1074917fe7d093531d610cd665e8e2282c30e841ad826502c1086640092ee82c30e8410c942122420ce40b08801149505865a5821928421b2c890886906720e847f68161066a09bc50785ff03c6077464b8cc90db9325e11f80ed0a463b12507c7ff0d8e2f9219ac16116960864890879506760ce41d08fed062645d471e8c9728421b2c4348a0f00761b74731833507ca3e8435287069cc7283c30d4e3d876e23947534a0f84320c4c5a583a11fda448419c917506761e540b08a0f0d8e1b445118c97129200ea64bc48911ca19721d2d3530e0d0cd62d3865912cd08661d082190c36325c2ff4219874248ec0b08b4b04be0e9412683350d9608ec339803504361ffc8ac83a1084a1b1c10982230f8e4bcc8a587971446434c71e84890432197271ec3a102c219cc365844b0a4629ca662d0bd199932f681384c720552ff67d086a51d612f7e176829690e31c04381809510e10e961d287ff0855292e19086c317c9109e244894887470e8c5fe842682c30e8c5ef83a302c2292c36b861b192f07745e54c1786aa0ce45f24bcba29e305a3e7cfe91d520a9c80c4609a6a6112a0b0c16107570e8c5ef41618756508436583a122420ce43c8816117961f3c30486bf0ff629745f28c77882e056a304ccbd0c12334c01d8ca3191211748954bcb82c22f2c30d43ab88060d240b082230755305e9518156875718241d547bf8d52396a2ffc3a30c36056a0b0c3a3182e05842ff87bd0a5e1efa60bc2230bfe18263de86090db92ffe2bc92b88433284421d8219091d2ff61ab89f302a12dfe01f803d000d0cd68a683350f6a2dfa5f2ceb908492f7e132835a941f1ffc8ac8a0f21ee15f44f04949a1e22524a298e4297a7429484f86e320952e4e0f4820d29d12e0e38b907296b71e542254a338f2a0d5a511cf2326a62782510c6d1007517fe2ff8a210c3614bc1d187fb144642846178c79199a42f49eb8bdf1981288e3fd8c17141d28866178cc71932309c66645ff874648eca1185fe941f4ae4589842a929350bc25f8e3c8bff1b1c2ff8a0f145e288c6138a328bff1b1c1d1913f0f6217fc79b89e914422ff438f87531f361b4401d93b506ae1e5c194863b12924f5c5ff8b98929329f46389071170517fe30187b10d8e17fc3688f23074644fc3d887ff00762d2c36593b522b208ec52e916b017229cc33e8f9b0c9a25241e986030746105c1ab879706521e54225844d16b62f4ca208b9297a74dd49eb8a8e96b731cc53e87211e5117fe5ad8cc5192e30b463b87af0cb612742da85ff274a1a5a4a4c7ff12922f9421543ab960a2f4c1d54e6181fe16b272ec2e70ea52f4e36d8cca87572f4c1d54cbd985631d43028c9497a72f4c6654be586b62ff48fe8e9497a72f2c30b933c97971b4401d86d1192a31d47b88cbc977711743bec5d70efa19ea1d5cbe917760eac30c923a97772eec3688be497772eec4c28bcb08ba44b45e94b919f62385a298d517128e120438b91af17220154374866b0172036407a85312261395e9ac862105c256b24d2d3592782511c0a781f10126016421d8a11126e26544d24d298f7234a2729c2ef1c530bc43f74b43a73e2d0a6f9cb4f0f812d0e5a187c49bbf024c04782c69bb71c54049808f270a0b12694c7f90fe112163ca833b06721a2c2398485007132ae2dc8fa49907295c3ba4c7ba8ba13f2633c48125bd2dee01b831714d61c545bd4c5588ea21a2623d44711ca053a604cc83188e3c0c6044c518ff251aa624c87904dd1efe30487be971b02ac0764a87950e51ec5c64c4194de179242bc289281508a6111822882330d1408c43258e260c92224c58108910ee63c983b88453215c9cd822897f74e6c5fd4c3f83864f0a61ec3c118a927ce1bc89f290eb21d4380497d808225f261dc563286d034e05680d2916301944584c3985a63c7214dc0e720ad0126024829a91b306c446c48f9808623e261bc2f71cc130d60d58e628893111c71443b988920ee24f2cbc113c930ce387950c98631594a2a4c2983560752431c863152927d65e089f492ff2f044bf4c278f5628da549c62115264bd2431c86314f9215e9cd885695431e3c55046098d0a1822612c26926b1308e38d80af1a51308616482c7060e0a7a5cbc0e9172d182635f8608947f1e5c2e285c3147d18261c88608983f16bc2ac46098d921ef4304802b19553076110835a8c131b2430487c50f7a451429746098d9200ec304901e8def1e5c72e86f6950b4e6c5fa847126a9182686190c10c1228a4542947b17152d5e9cf8b5697df2c641ad46f78dee21a239cc3fb07f21ce211dc3a712c5080611d820086070eb40f0830284534d9c2f2822917dd306e15d9306982f15ec2be93da9697088496e4201851208025a1cb4b168530467a68ae2981f15ec2be92ec981b3a041e74c0b8b1e26da5afc1c9038e1fc23d4c7a90f4a2d7a5a5c6071695301e30f920a980b05ec60086370f2e4632600c17b0c71) (q (ReplayFast.packedGroup 6 0xe3e1d3914f071d11b648d8cc0871f054c1c78e7700562f845cf8ccd198e2a545ae8b211796332a1c7ce770056057e5cf8a3517c232b40af923916b90c263fc8f4d061224e2114c0230171054e7b5868502a61e8466c822886733cdc3a94229872220bc11182031cee054c1d383570f2e08a44db8540845320bc11182031cee054c01582290a5e253c4da83ec845320bc11183a70406054c9aa844d1cee00ac10dc68107d9054e3d08f1d0d0a0e440bc8153074e39dc015835b183a080c10d86db17c22e7c7a2815d2472330497f8b628437054c1d3835706721e5460e8179043639dc24486b7071e0ce43ca939b09622fdc4b8421b82a60e9c3d0835b26aa2fec53782290426086c1108357141e266423687911da61f4c7278153074e2fec114935528ce11ba0a9c953074e054c7f68223130a254c1d381531fda088c73b8e6c930b1b5c36d923b144609940b2c48902ca00ea4a9c3a72286054a4a7cbc928ad24e63fc873b1e721cd2483ce6b18bd054e1d3914f02a5150636c854112a6399a2a0ccd319aa33444838f6282cb39c44a4415382a600ac1d393b502ca4b4c1d085410db648ec01d8603105e080c49c8bdb18a6247663885d70b6a32745438b4c87db0fb45f349079d6e334a2a0c3a702a6059496983a11cee4ed40158be118ba32241ad820307da117c73343ed929e2d821d0d35b0b822b9c96f416582a600ac1d393b51cee0e8436b86cf02ca1b641f68a451912150448e91ee87db31646698ba5147a32cc1f68c9e8743054c01583a7276a39dc0b28179130a1b6c91d87f70f62288c7d184890076169c59c860313421c7c4d989071d024ed4015835506722d6c1d0807910d126864f08b2d124526165228a471912290c62e8b55129e117c9e58ba724de32d24a7ccd3174a51ec54b416582a600ac1d393b51cee26144a78b8702ca2d94660416584463dd462a8ebc82a70e9c8a783a7134248ec0a986db0076059424486d71ce2335a4d9c9b3151e26ec5dd93cb19092a3e5dd8b0314f926ce65f8b03151d268673b816502a60e9c660835b04061a044a9d2ff18b51ade244803b0a5e186c2d38cc482a705941d393b500561e8436882230da6199c367870b1d0a3dd44d091290f2e1e4430d86b71d820e8c13580fd02a505961d38b87276a0d5c0b2898512a61b724ccc7930ce612342f249539d0a543c62a8f74929f275c4898953124e26644a789b299b31b4436b87f72079335e5118e81105d2ce606a80d916712d9666b803a96ab2c6c5b08a5b16aa4e445b24c8996923224541947b17112f661228e911c512f0e3c6910e948b28245e18bd516d62f641f68be89487278c5228a4307d228f265cc3d514bd291e66c8c5f194a291c65c83ed1755335e62e93d31e06195c66b4a9d953a4f5454b4f4da1be45ac3f74b198f1a1f6437f44b1a73612c2237c22908de1b72378c6f116312c960468b249e93193c85a45238a463be63a586fe9da33be47684f39a42a1fb2796c0410d4d3c863f294290dfd3026191882a88db1234a3388e508d92fde2e48c0892bb2fdc4ae4a498072149c5244f1181f609ba73bc3a7229e37ea64dc7a70f4a326a5fbc79324d51aee01587b70e8e19b470d8bf117ea1aec01b84411cee434ca4a429da7360a725f8c66d0e8e1edc48f93e30e0238848074bcba4723c448644b878c2a00ac0428bf101aa2f2a58cd4870fdd0e962e087b70cda2e1c19d83a488df4e6c620846f17ee2c641ac43338e1a1edc3a383330021058e3fc873b02c61fb2199d50906653c763fc92ee9e2309c40ae8e729ddf09c47b14bcd99122a0c5c48b4928f62f32776c0eb04893b5e5f382fd152d33166628bc9216d2b9e57392069d8346141934c55890e315275ed35d06a93ade5d28275152d2e765d78b12972f2e742ae4ae795ce51345cb8eb6999304ec0a846b799921adc03c826e98bb31745c04e839d7a3eda1d0ce8307420bc413744b186763edc2588f451d7b02f406a915e9d734d2c01d4c5d97862d0453d947b18b93abe91e921c96b71e5c5ad4c0f981e1aea742c223076d0a765fa8673053a39fa236c67308d93a0e17383269d0309944a44c098a4e112a5f7d50b05852f265e48bef190126d69a389b492733bac3408939181126d64da8c889ccf4bfc9a38cd697bf1c3432e8bdf0dfd2fbe22c845d18b12f2622d845d18952d2e493827512a51ece85e8c2e8d6f0edc38588e51da50e969c683a517dd145e0758bc889630cdc434829d1d0911b638487b30dfd0e9601a8e808747039c06a832687430c9ca6e438f897244dc1d2402b8ff61adc01543659dd64bfc66b402b8ff600ac04283a3227e3a0c5a586cb047600ac36987fb22b202141b283a1071e086c05c84b108da145c607c79106ad145e52e8a7307e20fcc60785170ab112c601580850ff645643698b4b04760e3c10d8eae871f1fec01583a10f4244841c787970f221e541898a730962399c81e4eaf8f4240f21b2c6cb0ff60e845a5913f22b208ec1b2879125f6448475e80371d5d0d96339803714e63ae43a5852306c93ae65388a5d14e6434c75c4eaf8fce434c757897a9d7b1fec8f94eb98e963abe2918e769d0b1e5473f886892b325644e74e838db200aa740c5272a25305e0da8f9e871f0e3c01583a10d92305a73fc51f0cb939de33987069cdb31e462b8cc11d12) (ReplayFast.packedGroup 6 0x4c825dbd197115217e42b88eb308192e9e0de81bf13d10eae01083aa972f035c9214b8785ca248a5bec05f00ca38fa4c4c65913112dee79193530fd92dce70783a71d392d962c4927e969700cc010822a965b409c2b8902e93af2d2c4eb4abb806a02dc7808aba8d071a0c30d4339867227824cec793133a163a569d10915a51a0e3dc879d0d062cb25b1c48125f12d6e10183b696ab2ec42ad48f58902545c47a82250dd11bc612085410e8e4d443e987d527b616143784b4d8cce21ca4cbc57f132d2ceea1885e496732ec45d44b2d890e177c23a8b3a965743648ff4b199506047c4f14ae7972e169a572cb3d0bc92a8610594be90ab163427f88548de309043dc854126a21d1c364870f1f422a8437845e1867a2a642f041d980aa076256bcfa11f0a157256ac6390ca1147e2e1851e8f671ecc6664ad3a6e62fba54cc33d07ee405a338c67100712a3e9ea868127962c141058a98950f1eac94341ff8a3607fa542c76d0ab529be144802894bb0ffc5d8405b80f2016a0fbd10b03ee0e0a523c26b04ca4d62304c01f0062123c939405b816a120c02d451f88e2259c28f8608948b3bac582407d8162087403e847f00b5286e3868a1b0e7a1c34238851f0aad290e916922493a3014c24749038166240a49dc173079d200628f803884271c3410990e31001084e0bb8212871b2adc0f0893b071a274251fc58f288528ce326928e93a327440cd855523fe1792514ca29182e3cea514c1ad03623db24b4c96726560a5401c48018a422bd23a8c7511b8110ae1d6842a8e7b28a449b43f387e60fc4400897b141a1e3439e48058e1a0a3440280b5015e25a4047864912fe3a7c39c83090a361c0a4fdc329040627ea515c0b5091d28a614a897e944b16ec5a14a19875a021418982c30d92312243ac52104aa27f43c9887487772aac35d83bb1921279e3fc89e6941f0ff411e921b05ce09ba4f3c7091dc915063dc874704821b2413b43bb8b7600ac2a094f70776279c7f5811f0f821e9c62149e795a64ea456a43bb93ce0eec50c49fba02e3f044ad4541805653dc22d85bb0d76150401d45bb8b7653da2a0c6c90a81275630e90ec93771b244d949b5a73e2d324d9c9fb0075268632685251da1266636c803a930b326c3e0488f8eae223a18fc31f061a1b2c07647118cf21c421acc7b706b119c60178b7a840319c410045238ce6148a4b8c7d316310c96400832488931e4c22443b98b060ee24b4c6731cfd254e02f93ec855f0abc297491da7362efa48dc01f16e5244e2188c3a84030d0c100488b81263d5a43ad45913a921a60d68eaa905f12f47be47af875a42ca3a8c4c31b791bc693194a90faa1bc23a6ce19068d1d060d1865086370a3461983a10042009496f87410f2a0c6c95f474184aa491c294471188b600ea37bc2d315ad1bb66228c528d771afc34246a191ca2eda342c7c10f4e1e9464945e187ee486c7ac8b308b9328a461545a38b6a4a1a2a0c7c10f4e1e945788a251ee63192298d2d90dfd12c637f92d90fe910ae0f0842a87df0fbc3dc8a5c890b18542f0446d83ba078c1ab43ed851a21d21d4c52110e608dc14580390b9218e4953811510fd0e9e90684a2874b0b442029248874330cc02b880487230714076427b82b609ec0ab438f89de186a1b2cc4b01362a0a1adc0ab14550d6633685a30cda1e649f192d929510d5ea87830886ab0ffc5be433b8afa15ec3f9433789661bb213bc66d04ed09e61468bc304f10c263a6874b01d90a766608ccb00d24f5211fc0551835088e9b9839484431fec1f892b484371af45fe42138a4250ec31b87930fbe21ca0bcc17916a21eac5b141798f5a1ebc650415f98ce14c20a9d00318e904a639d87091c9a1bfc3c6830881b73fe49a7406998f2117c62b402b9ed604a43638391074e4ed409486c3005601a406d8e7702f204a41f68bcd0d9214bc5dd803a80d301a41d381290b824e340bc935b276a4b8496f8153150a3d7c1ad8f4914663abc9619467197a284409d863302a21934485823f0ea2303a0a9c06925be11340158e77074e4ed49c6817902a60e8437b83550406086a0a9c069074e0e940944069872239dc1d38129005601a434286bb02f20d6c10183ed179a1b2475c40db825239dc35f833302a501a61d393b500d22a147af8c41183a0cec7418fb880d30e9c9da802b02521d0473b80690122023c06880dd1c56244c4b480db02bd01a61d38b87042605e401d8e77005604a43a08f5f0dee291c2d390bd00d1084e9da8129005619b43a38e1b17e20d5c5728a3f197a17920afc3271d2d054e36486b68253057c1d49157072200ac0af86d70f42054c10987f725561b4486d83a924762a1430186db14464e6c1ad835717ea080c094851d16b61134340891d17b5084e14e822302be0ea40a9802b0dae48ec3d8812923a63c2c19b815f0da21e8410982210b9219dc434879882532cac0944337a5ca057a14ec88b02bd088e0af87f70e22054a0afc22302be0cdc73b83a708da0d52111cf9502bf1a141c88e7702a6057c14e802b2736088c1d3835b04060d941f6422384461c5c2428358853b1a140a9815f074e0a721a8c7130ff21cec7178bb11905057e0a9835102bd08ee586855c82bf0e9c1c7802b02a61c6c74986a11cee307411d91d302bd11be4318a8317762a5a236c20308d9))) (q (ReplayFast.packedGroup 6 0x40ac81785670d3a036404380011ea601840da88e3106a230446f85950a6614ec29b9025205243b430e86450bde31567f0902c80030124815902f0ace1a7406c80d701a200047da80f72b0e388c80e803d00e64ffc40e853b1196409494a808384b640c2006ce23007a012481585670d3a536a000c087009240ac81785670d3a035c62a88b5186a017c000800d1c4603e480e8083205214dc901850f05420aa415286df1fd2405480c408380be388c0418fa098ab1a74024902b102623042ca853b0a6e40948148fa109b62c5a34ec0492056036425e869d205a132c2629025258a409a34ec69d097a1ae434e80d9206231547f0902498ab01248158569099a388c07c80ef203a3aa43ab853b138e2aea34ec4bd009240ac19a902701f203bc07b80650aca12fc80e8ea91f6a4094043869d1042128c81882d318a7484c5b1c1a71891128e07c901d00ca0124815856501ee3ed40778ea9010e1a7440f94a72046128c5b14c49828a3d4a251c0f9203a03bc7548053009240ac07b8fb50d3a207c8f38c491052232c2b281ab0b321d542514c49809240ac06c85330a6e40a4622c43b21f614ac24690190dbe1a249888fe88d3b014c55d8537205210ec34e8efa957737a41328fe88947014c0778ea9010e03dc7da80f9203a0124815856500ca128c814843b028a3bec7a981070d3a208c40f91a1294e103455d469d948e24043448fe88947014c0778ea9010e03dc7da80f9203a0124815856500ca036406b8d730a6e10cc1328fe9008e37a4154881f237e22d4a5382cd0a1e408c80c86df0ea630f43f386bf0d3a493460c404981ea03ec7548e230092128a621cbf52031309625e86b896b3133c264902504b6409a024c049206203fc7da8b591032218440a882110264a3407d8e2301fe3ed407a8ea90202407406b8efb031e240477081d121623fa4150840520324d3c0f89023076a4c240678f8a96c71fac8174b59835606a455dd02f0aeb1fac811404981f6388c07a8ea9007a2aec02493bb00e6012481385730aea40bc080901d05a603ec711805f01ea3aa404380ff1f6a204c5ac88e3034a3e2a024c049205a15d48178abb204a040480e82d301f6388c02f80f51d5200f407f8fb509ba3e84814856f0a7247047c58b59094515d6080901d05a603ec71180f51d5200f404380ff1f6a15d40d5921e962f51f4711404995764094080901d05a603ec711805f01ea3aa401e808701fe3ed426780731026012481785750356238a024c10101f603d475480ff1f6a2aec8128e23007a133c0398b171032218440a882123b6017c80e80d901ae35cc5ac8f8b0316069402490b1013e02740e88f052052406429982a1080a15cc96c934f2046409c1e0844109be44425acc8151042204c55d90250202407416980fb1c46017c07a8ea9007a021c07f8fb516b2529c4719023034e3d4c0878b630a7240a431793b3030a061c8588c21878a40625b1c0a1013e0a940c3935f20312d662b790290c5e446a58bc815104240747f489011df52aeea4190270ae6040480e82d301f6388c07a8ea9007a021c90f80ff1f6a03d40d481a5034e408c7c58f53261a0fdc8ca8f66948f1234500c53313e337bc77d49718f361fdc85c48ef8f7a2e843ecc6d30a5d1a0e25a86d5029d19a60cf827113e111e60bb903488e70f545ca42138426038a1d4c93f162d0dc61ab8752822f4c0c1b88931157602dc0cf81b906e2543c3338a010f3a4aac49883a91f6e4c8408b87990fb225c476a851b12150dc638c81db03be0dc45ac821f016e067c2ad862126b21de428c91e3184205cc62343718da211cc523837088e7087c61243718d9e11e41b881df016e061c38c82a108e619a45b186d315ce1a0c2978e448cd337ec367847906e2076c05b8533054211cc310935905c223bc12986bf198e26043348e49074e3b1a334d31d074e310a239c0b70d12085c8ea929086e311cc334837098873afc3498ea898830f4c4bf4c3b8fa602ac6318ee2972b2e549814903850a0b122cec71b0b3a240c6234a4982fa29224b7c96f0dcd30ce344848893ff27fc08f8b48985718bca1442f9831a0114084808900ca15cc16988312426463c4108169013e1874299852884e720942b6808d1dc220c40e8820504e60be41554b718af62dc260cc5df091d3056045925a96db2db460a8e15098a385a60ac4c709923f9a5b6cfdd1c2213447ef430384d60c0a58cc26b1c921a4c1298e2286072db418148d9aa1e0d1a449c1090c3e23621f7cb1914a90fb63ce87fb11250e8686687c0846f1c643338931051a0edc1f6823707410e661cc83ee9827306c60a8c1322ba3062609cc1d0da2304a60ec6790075306e35f803a844f131c5bf4217844e085c01c4909820e24225bfcb7f00e523f647e8a34982f3a2c1b18ea8981f03c44a54bfd8d2615cca064a3980ca02342b591ba90af0b3ca4042439472090c42b4bfb811e02542ad46cd9c82391c30f8e0688f71c4c2d086cd17ea11ec02a855e97ef408c71d90851d1a422a5fac1f1005608aa549d3d51dd611341018a9284ab4afc3ca825497e31e2c1e744638e42118a42ac20b17e11b963ac88550dc92fc60158aac97df015407a8ef520fa16b25edc53b21e60c625e6c0d701aa10025e5c5630a6a49425e4c4bf1cf12f0e8b28f33054214cc91e4bbf8786) (q (ReplayFast.packedGroup 6 0x3e2c0c581a503aa447c77d41d58aca019442c918f251a232c418885b2a020bec0ea444f809240ac07b8fb501de3aa40f8902d1862230c41089f085f303bc7548049205614ec61888c51142532c77d41f1800607c4813859b1d52113c17c9025009240ac29d80f9203a1a7443f9031247e230c4108aba90ff0194024902b0aca14ec2ba80f71f6a03e480e8087294e207c55d44a3983a119a17cc44f01ee3ed407c901d0b363aa40438049205607c4813856500ca000c06c84a30a6614dc814843b291a30ac30e8f8b034a3bec88f82f9231e40c441888df1599128e22784f101f240742cd8ea9009240ac0f890270d3a21fc7f48de91052232c91f84a3206121fe22784f10d3a1a2401d444f8b363aa40f890271c4621fc024902b0aca1a74227947c90ff166c7118ea90d3a3174001859b01a2036406b81f1204e040c7da875d203a2314299859b1d52012481580030a6e40a496c869d1ae64a54818816ba7be21fa081cea91c46012434e81cd101e040c411885310be0bdca3e816b102520d67c587e7a92240a20b5c087009240ac2b28065223618744f88537205218bc7c5818b034a07440b5936311c5166e34e80ef1c464894024902b03e2409c2b2869d10262074465859b000607c407887bf204a3ed4079901d009240ac813856500ca1a743ab903109de15d41e98405294e108c4aa47bf81e23ed4079901d01de388c024902b204e1594032869d01b2035c0218fa900e61a34409881d23b622d446587bf0eaa1d5c81887eb0ea6408c36f81a924b245f480c86fb20511efe024902b01e23ed4079901d0aca019434e9395205212cc7c58089034a529c351d20120461a563f5903083e3000c06c8d7309c61efc79140a385420aa41528fe92032016441a408398ba22e2001d02f0106409c0018ea901463ed407b816d001a40a20b6c0f71c4600f40b680492056159c34e93ff01fa407407b8e23009240ac2b3869d01b214cc29d88df204a406421d852b0dbe07c462e887c83e30a94166806504fa4c440f38fe91422317496081b1036a3e2c0878f52814705b40438065009240ac2b3869d01b206ac0518c352376484c460880f238a165471185330a6e14ec07c9029204a407402984f31889028e0b680492056159c34e87e71c4603e480e82d1059a408c80c86a3118a230c8db88b71042028c81484330a6e4f24476850d0bf23e2c30e8f53078a0612051c0492056035c37d88df1bd23fa40f890150d2a0a841e28c5b0145237e299853b21f610ec81246a38d3a01248158d730b2a166c29985370eaa1a8c81447e78356012481585670d3a036440788c511b6165429985370a7640a4812907927e105b6024902b0ace1a74818816d203a03e471187e7205214dc2ca880f11891f9e818816d203a03e471180fd00ca1a74024902b0fce237c63191b091bf05b480e80fd1f6a06ac07c8e23009240ac2b3869d01b21ca45ed9025101e231446d85950c8e14cc469c61d27e1203e34e8c5c8fcf3ed4043804920561a7461a8813162d05b60438065009240ac34e82d30eae4a5444a88c51f6a476c07b8b168007020c8138065205e1a74024902b01e603c480e8fb5000640a4046816d20620b4c3ab889482db40a40778e23009240ac817869d0fce05b481247e78ace010c53c416da05210cc04680f11f6a06ac079901d01de388c03280492056159c34e80d901ae05b480c82cd2582203c44a91b70d1a1d5425387530bda3a9c81684ef007505b602b902901e23ed4079901d01de0124815816d0fce0adc41ac68917e91f9e7118f2d1fd105b60d58065009240ac2b3869d1026206440e816d10c2232c2cd82fb03ad000e0788fb5035603cc80e8065009240ac2b3869d0006204c40e91db1152232c96087e70b2a4a5480c842d0a6643ec818400381e23ed40d580f3203a0194024902b0ace1a746b980030b2a166c94a85330eaa40c43519019258220d48db87e68d4743ec70186a3161920d60778e230d3a50423f3c69d009240ac079901d252a40c42b385950a664f7c2cd875501e23ed40d580ef1c46036406a8d73094e23a42fc868d1ea6380c80c919d11a6191c30e90e50a521e6401a87b90275000e0788fb501de388c024902b0d3a000c079901d01b235cc16882d3059a408c81890190df620d429587e7161920d60778e23009230fc8154083809240ac81788df010640a42208a011d5203bc0798e23203a0b4c16688352062406446290fb23b630fe2a68c58940340bc46f808320521a7450088231052476c4658835203a03e458b4a01a05e237c0419029088230fc71180f901ee40747da82d3059a40c480c8a0121f5318e4628c5da3b651f261fc08320520324024902b0ace1a7461f8813103a235c46585950a6641e48764c5b83163e2a61fc69d28f9020e024902b0ace1a7404188c51186476c45b8821187e407407980f9162e3aa261fc69d009240ac16882cd2046406462d8ea9187e4094a3e92e91c4530fe4d78f5d0c3a187c0c38c3f1f15316e34e80ef244a388a62cd2d52049020e34e80492056165429b85351d524094079901d05a6020a46fc049205640bc34e80011d5203bc07980f11c46407446f9295106a40c4814825b1796409246fce231f6a0124815869d0007017c46288c123b630d40018072906b1a74024902b252a548481840018092) (ReplayFast.packedGroup 6 0x158c22b41d5807a51f440a88191042218404f93391c6a14cc41a418b8002480416890310cfa408a0b6d29b1c4504ce2198a3928fe143c16587290dbe40c43f594a281f317bc427902e81df4b5429a84311c0a205206ac4f52059028e26485f329e651f2045c76f0b4d01262018e23011235cc02487cb0842408c80e82d12825012602b8001057e15547f49377057a0ae480e946320310036950809e800b05047a940038a7639d2000c08b1d5203bc711805f01e64074002902f001a3ed40d58049205600042b380030d3a035407b901901460a8491283a51026206440e902310c2232c5df81d723623e2c17d8f0681ef017c0d5856725364b02051c08b1d5203bc711805f01e64074002902f001a3ed40d580492056159c00187950f221e5c06b8d7303fa0a5c71c83c11f16408c04484052301022e77d804920560014817800d1f6a159c34e8045031e0cfc812808b01432c8c04f408b8002012481580d90a6614dc9f89028801b0014817800301b2035406b86ef01fa3aa480e8efb001a214c04582a1054a166c80c8f8b036207f414b818d02124b3a045c00d1046035406b80d90dde3aa407b8e23007a0004024902b1d96239c0509025205214cc9f8400d81aa035c06c86ef1d5203dc4078e228003001400187970c3a18d40008187009240ac002902f0ace000c06a8115135605fc81183c7036e40640068ea901de03cc0788e23203a3ed48ce840510c2075a006c0030002061c4d59023022a03540bf83c72032001481781b7009240ac2b3800d203a03e4711805f101e4962006c0030002061c08a80d502fe0f1c80c808b1356408c8fa8005205e06dc0068e2301ee3ed40ea8132801b01248158005205e159c34e803d2825000617c8fb501ee028c7548005205e062c0648001001a409c0b6902883170124815869d000a40bc2b380a31d520be47da80f71c4603f480e86a3067e409400186450c8e3d4c4f9902305a2062a351cc5d11b5191e002902f01b217e42f78c55204d0cfe29d8b231eb90be6002902f0356074c0eac005205e06ac024902b0ace216c086c8d70c8d028e024902b000a40bc00180ef01e603c4711901d1f6a017c05189f32046108c20282d11852216c4b08142814703c47da80ef1ea639bc42f91db05f10016001869d009240ac0518fb5004e001481281d51c464b440218813102a4a34410833f1f161a8c7ae933f021a3aa2351c0a31f6a0cfc7c581891df50cfe00290250d3a01240ea8e2325a2204c45a86a3000640ac06a8115030223dc39941d581463ed40778ea903aa0cfa351c0a30d461efc077819c8f7f1a8c7c58187000a409400180a31f6a009c34e80492056388c96880430b7e204c99f8ea9251a0436079901d080a446c811861d13e605a40868f528d47061c00290250006028c7da80270f2a1e443cb869d009240ac06b8d730d46388c02f92d10b7e476c75480f30f7e02ac056901d1c724f9480c90290ac64b02351c187067f0014812800301463ed4013869d009240ac07c80ef203a3aa429d8f5d104a20a443088cb247e40c43f581f1a4ca408a002c00500fe388a0b5d01d1f6a408c2118a04804f06a40d3902313e63d4a002c0a31f6a012481580d9067e3d4c013902d000a05ac81340058be60012081d1d71f15009e0518fb5067e3d4c0d3806f00be000c024902b1326409c2b2810301e640740f891db258240640fe86a3011a02248148f8b022a009a351c06f01463ed44c99027020603cc80e805f067e3d4c0d38049205615940f891db0d4601bc0518fb51326409c08180f3203a0124815856500be529c40982f8867f01bc02f80a31f6a000c34e8049205603544f981110276408c19f8efb02b600fc4c98073204e204c2b2810301e6009c80e81f3a0520234a5340a38fce409406880d901ae1d7480e80d50dde3aa407b8e230d3a012481580a30a6614dc814843b18563e2c0f988591db507ce00180d701a20a8415482a51fd240640f980590c920a5a3f3c0d901ae03543778ea901ee388c024902b0fce3e2c2df8859831a3bea3f3c0d501ae03643778ea9009240ac29d80d10eba407407b8e230d3a166c9c047338c3a1cca2cdc0030f2a1e443cb80d71ae60a84152859a8e6726bc814459b9c72406217cce2303e31a74912418b9c4600f4043869d2825000e0f8818b00063aa4078815a82d710e426c91168007166c812816b01a2036400180d705f23ed43ae901d0316388c0f8902d0d3a0124815947d2702204c40e82a105520a9445a88cb1fd24064965901520621b7c37d917d2051166e0b580d101b2000c06b82f91f6a1d7480e818b1c46028e34e80a32701113e2b1902882d7034406c800301ae0be47da875d203a062c711869d009240ac29985370a7640a4812944d0dbe05ac818856905a61d5ca3e881311c21cca0b5c53300060124815853720524b646b9816a85f3062c711803d00061a74024902b00e6205440c882110c238d47c582f9204a27c429985370fcd0be60c58e23007a1a74039881510420124815853b13e1062e07780f71d523ed40c581d5831e3bea0c5c0ef1d52012481581d5204a14ec0c5902701f2407434e8f5d1052232c91f903109ce1ae20eac18b25d2409a0c5c0ef1d52021c07b8fb501f240740f8902d0006012481582f9204a113c2998537205210eca468c2b0c3a)))) (q (q (ReplayFast.packedGroup 6 0x388c77d800d020e3d4c0848f8b0382005c001902b008a025c00087cf0ef246b440988151152208499c90290d6215fc2c09027205e4dec55d85ed1f6a019e0a0902c801b000c006902b1df6011404b8087000201b4816822708760d7c0338e2300be1284a3e8edb0a66204c40a82a122e6049409185cd0ba20d242df90270ba63fa456c87cf0696082c10282e110060c9c21a85f70912124436486db004645d43a686470f521e0a323caa3147917de35d86d10da61eca2e9c689250516fe0018647044d019e00182271646019a050c43b1bf243b2033d02b000601b4816822706be3bec0229027014214cc2df8125106e210494688d500ce40bc2f6860c80cf10ec77d8c2b291a11f47c5861d223e4fbc7da81af00ce408a2dfc0a10a66000c029822708761734279848a814340ac813856500da40b4113835f1df60114050435f898a17d4813422780da40b4001902b1df601148148537013e20a446582271c460d7c262902721fa09ac12d901d086f1d5c818435f9df6011481590290a6e027c41488cb0ac61652113c4d1094101b68158efb008a01b471182272052488499c422780da388c001902b012e135c8138335044e204c8cb835f1f6a10dc817840d000910de04b84d7204e089c40e88cb0aca10ec04a86a309661bca1afd02b1576000a036c603000611348158efb00a613c40a58fb5028a3d4c036902706be40a421d81a7008a1dcc7ed8533086d0d7e0228537013e379c41191a125b617dc2eb406d8006052c7da81451ea6069c8158efb09ae40a429b8772800740ac77d8045204a16fc7ae8e231046207c41d91a1116a000c25e84bf0996409c816806d0d723e840928123206240a42e9917d0dc2052c0a28fb51ea63b2483f92da800740ac8128f5d104620ec2df8e230a763bec0228097000640b4036812306be409c2728fa10ab22fca1afcf5d104622848db881f0a76021c032842f0632119c40181d5840e4bfa036cefb020e3122001cf5d104620ec2ea8f31002e000a006d02b1df60114036902d001a409426585d51eba000c411801706bd00363aa902b1df601144e3869f087201b4816875520563bec02285f503aa40bc2b3800d026a14cc71190ed00a6136c6fc41d58d3e17d48158b171f6a07547118b2389b63e8258bc69f0bea10e44bc8e2309b61b0c9754979812a3bec022947d094214cc8768c2b0de7187434e8f8a8d3f01b4816875520563bec0228097204e13142b2800d0a6614dc814809508761a7c7da8b1718564b64a468f8b0bc618743798e230d3a089a379c43b00a625e43794b17a056409c2b2902d098a1d5481785ed182604d42798e228d3f159477d8045098a003429b90290a665404463886103a638d40d58f8b185640ba036c06d0eaa40ac77d80450d3e409c2728fa1138f40a429b8563138e027a523c14b1f691a7e3aa902b1df601142b2869f204a14ec25f800c8d3f40ac0368efb02963ed40a28f53020e1a7c81485371bce173436b838e8d3f3bec03681451ea6041c0a58fb509e2014c022843b0d9e291c24788230b9a0d7a036c75520563bec0228e230b7e4094036947d0942204c40e85330a6e4a344659029012a46c481784b3291a3e2c30e911f0d3a3ed226bc4d71f4101b68158e230b7e40946b984bd066a2964354869f0d8210e430d85df00da1e62358c4bd000217d419a87710d612b667118fe915b24072566c54514092aee77d818f03a929e60438efb0002041c0da88ad226a0b2c422892f104237bc7da469d9df606340848813102a4a34410869d02d1298677d8f8b031a388c81285bf13b240ac8168577135713d4908469d9df6063400081b1035e40bc81185810f861c7434e44d59df63d4c0d384d50a661dca424c6c3293d13567a984d5107609cc77d8107031e073442490251e6240b427b880a90933d4ca418155204e4e0c991480b8002404c40544d584e63bec00088231bde14cc29c902509da1354405d033265d09ce0d38efb020e01840c78045011a000496d88452342444c410917310be37bc09281230a6614e42e6902500a613b42459033085a40bc139880a904b15244d58ea91046209441080872342218471a8f8b2ac629840e2862f1091299696d8f5294c3409c0328efb000240bc59681ab10b2484c89a82cb1ea6070450b4a058aee000427a85a89403513c77d49f19df6062447449ab9df614cc2a489619bde3aa20f8c2e705e607c480e49558876014c2768e0891d306940e948e78c3a43a246fd563204d236e08385f9214e103243fd13b1eaa3cc21d2c001012619f48178efb14ca15f47da8a6103563e2c0c4861f03a651b488f41f39ea6041c20640099df600040408405074a3aa40eb82a1001207cc42d48598bda17e4624902c90a71afc52c484f8a6614dc24580571d5120d677d81c9037e07147a98fb51f160624737480fa5aa48b45e547e789c63e823dfc4e714151cce2798c128d4750a4299859483fb12f426d81fd1c45113e299854d089e16520ead47d03aa2064817886127791a7680c90b12039191e26c8fa08c8b06b48cb928d11c6439c99982cb07ba0d741da84012045166e81882d32039129e6088b0888af35cc3b744218eaa1dc43b2901d20620b4c8de433f859603b217cc58901d90afe26c9024857b01cc711412f9152465c2538017025d07f6299854d2052) (q (ReplayFast.packedGroup 6 0x3d4c09e8fb4817f00641528ea900aa02dc77d902d0a9a40942ea85492056132c2f3800f1f1611043df9025205a40ac265853301123bec0c48fb5027a3d4c03081ad09ce09ac4d3901d187240c202ac2a51d5200642a685e7204a000477d800f1f16042429985492056015405c8187205a3cc441e881925aa388c42088a72996052481340559df640b42ea804d0996009402880551c463fa496a881510ce45cca65846b1c5a409c1058a670d923e4a00ccefb001e3e2c1528ea9205a000400c9025019202fc91e818713b2388a064cefb003240940268581001e3e2c0848089054a3aa4816800105420454012805100aa14a423e8e231fd2187436f805f099e475c7da84b505960a1c80c81eb04fa21f48ed880925aa10bc064902a822b006481285811df6003c7c58109054a3aa481680010176061c7988837251a0a047da81150a5a18740b481ad264a3d4c09e8e2285033bec816800f1f160424798883b0869045636f81871f1600046b9819b27ee12d41439019221a1f8c8114019a5b2003c1528ea9012a00049bb8057087651347ea85e30336124425a81bf06123b52007c2a51d5240b404a8001069640ac007902f0b0218bc0e280ed27e60b2c81284cb0032061c47b8183004200d408a80bb0172394480b8533054219f41729031203a15a44474019869640ac81682a51d52003c81785810c5e4fcc81284cb1df6175402681c500020254076833f1ea6041c79888371082479c45488a727ce409c876953d0a66119400c828124ce065c7ed8fb485031b7c16583b505260a0480c433f801e40bc1528ea9276643741528ea9001e40bc9d9862f030a043c2c093f3204a0714000809501da0d2c815902d00a20cfc299854f086e3944149873d0cfa21c221bc4cb1df61754026842d0882119481383f591422314618433f854a3aa4028800f205e18bc0c2810f0b02071404a8001247a14b4170c3090889003e1a5902b054a3aa481684ff1df6089c1fa8437032e3ed40d5851103a6217c42d91a111a2500c7a981c1021e003c812854d06be0b8404a800101da14ec295400f8356074c42f88d11076216c04a84ff1df600042658f310016003c170833f186910de1fa82a51d5213fc1a5902b044e40b477d8de30a9a40942f385d50996021450543f5854a3aa427f834b2056089c028902d0ace025477d8001030e378c299854d204a01342ea84cb0b2a23148db91a11142234489d940308ca11ac30890271ea610b4512857f1ece4a5c3ee83f486970a9475484ff000215241a5902f086e061c2df4437886e18c400082a51d520d2c8178549205a151c85a81b91bc644147da8e2315f640922a3c001054a3aa41a5902f0a9213fc50b85470b7f378c1134547886e00041528ea9069640bc2a48577205a025427f8197132a3ed40d585110a56089c29dc6df0596014491e803905420a1c0f39191203209f47a581f08a233bec216843b0882409481385d5098217b46f0443780020a94754834b205e15242bb902d1df64fcc8768529204a409c21685d5098237521a5c549012a18bc0e28c2b0a2200d4012867322be02f418490ae854b0d2c7da82a5205e10dc1a58fb51df6063c001902d0212069421a883b1e6227c4812885d21d246249b5443590be23a21a5d02d012a3bec1a58e23086a409c264947d0a763e2c0c689d90d3a000c47390248a7713fc1a58227095b1ad4817443589fe0d2c113902f1c4610d421bc4b31f1510d62208efb031a17d44bc434b86961104863834b164640942bf902d1df640ac001853b031a3e2c09e8f53086a53fc81744358ace17bc53c434b886a40944aa834a886b409c81684ad027a3d4c2f98efb098210d421b834b205e501c83685730eca40c2256c4f9069510de2ea8dca886b500c88a913a8697409c77d902b000606347c5813d1ea61ad48178565036a236a152c4ff044e3bec81681ab031e000c0e9895510be40948db913b11bd089e8169029012a3bec711803f0002089c81584d10ace01cc4098819103a22a48cb88e1113e232ca0185951ea614cc17082a5204a44ec81389c321da517436f861d0d1a1a94081903101da0b2c39b42e1915240a42bf8583204e40c42f684ad0d221f0430742a5a05a089c8158e2309a2159c77d803f00e6207446585950a66206444f93f10c3a4b8415284891f42409c35d85ed0c1d0a96711902d2056134477d803f00e6204c46b856709b2409c2f6864282073bec0dd81c102063ed2113d02d1df6388c01f80010aee089c2d484bd00e6204c45484eb000240b4812913b17ae409a113c5771df600fc0008d730a6615242a285471d52409426780730942204c0c3818f031a22448cb8fb51f16500c4978f271ea60b2c20187cb1ece408c1da81b707c50326397902680db520c8134017801a12f47f482a9203a000c77d80450ee209ac2d38e230a663e0a006cfe9055240740018efb008a13ac3b8826b0b4e388c29984a08007032480e806d1c46000c00b80591df600340848f8b020e3d4c34482271db60a841528c42844f388c02c8091205635cc25e833509a210e4929902d096e4c342ef89048193097c00b406d84ca005e00b8fe91df600340848f8b0122041c7a9902b008a0004135901d027a0aa49458fb5104e3d1c040888d019206ac8118301205e19f421b4017802e4a94711401795b2) (ReplayFast.packedGroup 6 0x40bc0298e23007e01cc40e88cb10264a348cb91db010e0014814800f204e15ac032808d205602847548057004e3d4c08381a7025a238c04481c503963e2c81183dd019d009e817808701423aa402b808f20560064609800f204e0014814856b08663bec0298e23007e01cc40988a909521eac40e88cb23b60194301808d1ae6072404481a5004e06a47c59023021e4c341bf924d0072079c2de88028113023c00290290ad610cc45484a900ca023400088e30596062c076901d0b1240c460a8729203204542cb4053810e006400080530112028475480bb030e3f5405c803b09023de43fb861a817702240508ea9205600640438b63000a40a400790270ad601940e6808d01763e2c0e2810d0b1240c406482d30eae2f0a086c08f000a40a42b58065011a000407682cb22fd02ee000814502ba02ec0cd8fd4817740ac77d8f53020e01bc00290290ad601942998aa5021a02ec6f8902302d63804a829018821b306c50940bb800a40a4032808d20622c6461c901c81433bec0c7800281130004043814500320014814857b0b52154426a8ea8810f02242bd80052052003c813856b08660064812808710ba211440a8efb009a0194046800100e6388c5b19213059605147a98107025a028404780ed16e207148118f8b07b24762050c001011215ec00280190ed616a2044c0052052003c813856b0866006481280871186205404484a900ca023481592d10a6a4e547118c530eaa1a3477d804d000a40a41658729206216243a986df007619e49fc408980320014814800f204e10cc455808790ce3bec026800520520004043902b0af616a429984a2810f219c29a84a2803313bc27a9025097a0014814800f204e10cc2b5902b0a6a13ec71192d51f52204c40e91db0d1a22a445a88cb135e143c5e4861d0eaa1c8481887e50fbe16243a08132801f138c79186c70b0a445c22189930bca186a002cefb001e00147da80871d52063c001959d010e3aa40028fb51df6063c0018019204a01340078a050a66209471193bb0941021e04390270fce003a043c0051f6a021c2a4902b0a663bec00c9025021a3e2c0448109034a06240a481670176028404a8001059603b40e5902305be47d41689031203a1bec15a82290531059e002810d0335052625f8565085e019402688e32376460c41b889d236e048c23381d50631043625980bb810e15248158019204a12fc2b28533205e16544628a43236e052471140a1810e15248158019204a12fc2b280051f6a14cc77d85810a3240bc0b381ab03a616540c3818911823e2c5db8ca91ea5021e0028fb50032409477d8001010e40ac05080e90ac2160481781670356074c0c381891bc602ec7c58e2300424b54086818081430634043902b000a3ed40078efb014206c481390ed1f424f9430e84e51f16475c71141b18362388c6f1818d000a12cc0cd41b1810e40ac00c9025031a18f40028fb51df613fc96a881311524a348bc84b31f1604240d28189218a05a20c6c0051f6a021c8158019204a000481785670356059c0e981871bc602ec711802525aa14a4086c8130c3a04320b3c019204a003c42f91db25aa388c0b38267204d059e00c902510be476c96a8e23236e40bc0a4c85922f1028600c9025097a12fc7d09026810f28140074005801e021c75480050aee15244d54005801e40ac00287e7204d001600780a10009045629993608143159400780bf003240940508e2325aa204c8cb91db00be0004206902f096612d47c582cb011206b48dd40bf9df6041c00240a18296003a043c019001e052c04384bd1f424eea043c00f00323bec0438f8b031a052c7119025009a12842998a60810f021c0078efb02823d4c08386b5205e06d40508973059602fc8138b2d0bf222b2064c26b203902feace800e8143003c0a08f530d6a40bc0da8efb020e01840438019204a0134000902b0142159c813857f1f4224bc25e84e50596458c15e40a1897e159402ac40d0bf2213445990548033003c77d80191d52135c81380550006063c0c68fb51f16052c711833516fe204c0a08f53176e12b202acacd001d006600784ef0002153400c902b0aee16a200cc0010a9a4ddc02b80bb0876122c72a86790b9a3bec00c8e23007e061c00784d7204e0a8404a84c700e620548b9880d024a041400a8217041e3fa200cc0570a9a003c21d84f10916395430b86bf0d9e281434287b32055003e1528ea900aa014405f800f204a153426d80a0801f03240c380bf088215fc0078f8b003240bc0d88efb02120a94754902d009a1754798883710824a3445388d502d2059c30e83b50a52448c29985492056132c2358611144a1bc4a2e40c9854a3aa402a8051003240bc0078f8b205a3bec00080bb0a9215342f3902b204a132c2ea80c90c1a18442f787bd1ea623f409e81891f69032677d8109119e23348b991971e62500c0c480c8817f0a94754805500a20064817902d1df6000481385ed017e02ec29985490a9a40ac81291792866532a05fc019205e40b481385ed00aa3bec0078f8b0212061c43f902512aa40ac1af873280ab006481784ff044d006677d800f1f1604241528ea9205a00046b980190a9a153c8128055016e02fc711932503123ed425a9119163d02fe00c82a51d5215348128549205614cc8168efb017e409c1fa94ca8193))) (q (ReplayFast.packedGroup 6 0x166a004c00b1df600247a9800f25b6444c40c800d289e388a006c0091ea6002c0078027001a12f40029029000209cc75485512082169c2d483170afa166a013c00b00123d4c0078efb020e0014814856d03560234456400f8bf201b2004c0052052002c2b681ab011a3bec0048e23007e003c7c581c1004e18740c2921f00f7024400082cb01da15f481882df05b230848114027a906409c00680091c46003c7c581c101223bec01f84bd000a40a4005856d03560234000944f243e204c16588b501da466c2be85332062169c16987712039003e7118efb000a40a4603800a8013003c0029029001615b477d8145205a009c00488931f150026048806d0016003c00290290ada06ac046800100ca09941358fe9203a00248bf902305a601dc81840278bda01b2006c00f001606ac0e9885d104200346b985511df6002c0d5800f002e388c00cc4ed0115003677d800b0356003c00b8e231d52099477d8ee1001e003200bc03f097601ca007cefb030e063c8828ea880170014814902f001615ac2b190272056003c9e39024801f40bc00780052052002c2b590270ac640ac2b79031184a40b477d80171c4600fc039881910c22054433881323ce032c2b080010baa10c423285330a72140c2808ea923ae023c7c581c514ea03b4062901903e240740c3931112963fa200bc0052052002c2b590270ac640ac2b7903109c21ae200ac1cd02a9002e00a9031001e40b40058b591c4612f40439023035240bc0e68005205202340008017204a05540e4886d14ea409c80c91f500ca20cc446826504d63fa4705901c802f0054818800f205a002c25e84c10d72409a005c0152062021c81181a9205e0014814808d1df600040058e23007e01cca09881923ea218441a8a748017021c811800b002e0b44064400b801e40b4817800520523bec030800b00ca3d4c81380192056027481285d50a6a02ea00cc065204e40b477d93c709c23fdc81293fb0baa25b200bd02f002a40c42c48087204606a40029029011a3bec00092131066238c410888d10b6005c754808f00a200640c3818901723e2c15081c501da0b9c8d3901c803306a40029029011a238c42d92650191005e0d48efb031e0284770926503a20a8480e840300f500560439023035240bc0029029011a3bec38f82df002a40940138ea9008a063c050801728264f1c8138065086646e47f28b1910b6499480e4017802a4094007902d205e12f400b8e230992006200bc0271d52028477d818f002a4094043902305be06a48178005205202349e3902700ca484c4108265002e3b82013c015204a003c8178001021a12f4013902b0af6152a086c08720460b7c0d480052052023477d810d1c46017c01f9232821b0054812808720460b7c8178001013a409c032810d205615ec2a88816821b06a40029029011a0004a52917f119602f60c3844f1fa9027626d886c802b021c81182df0352003c81680052052023477d844d0baa0224711801500c2002c0328f53204e027405d85352056179c270896c8177001481484311df60134232889d114622d441e850d024a18740c3818919523e2a04ec44d013900560029029011a003c8168087204606a416f80891c46113400a84c1204e027625e9023001e40b481781cd04d6179c80e84231e461014363882e802b003c816808720460014814808d03520b7c0448e2308623bec2ea804d2376484c7f2883b1142471442d84650a6614e475480511bc648f40c382a124ca3cc480e801526c208bc80c408980be133c8b192d0810f003c0e6815b1df6003c8168089204a175481780052052000404390311be219f475480910a72379c0848f8a810f3bec0449025009a40bc0e58001010e15ec3ad9019039a001481482d9013a16c4048808f1f16066474a8ea911e214e48e0409d800a40a480c86e3204a000480e84f904ca3fa49888883117e01ac29985a8811340bc04380891c4613b40e580010af61d6c80c826504d63fa480e869503d600148148efb00021b8c74d8ee70eaa20b47544089810e003c8168089099201b2044cefb007e40bc0e58001010e15ec3ad901900e6205441080891d52063c04e90b10f9e097c80e4089902a45cc40991e71df600fc0e580010af61d6c80c80052052023c82091050cfa2dc42d882a1030e40c49dc82cb203a08bc13f9311002a4af2043c00f205a40bc00290291df6000481580a11d52023c33e9031010e388c01f880f09a201cc09a9025102620743ab805723ce232c80e844f017a4d8411f82a120323fa40f5822e810f0284754800f205a40ac817800520523bec0138087204e0224812853507ea02ea044c4f3011102ee29a94ca811309ac00780a11d5240bc81580270002023c33e9031203a1d5c61686cf0075021e000808f0cfa40c40e580052052161404380ed0eb60b2c1729019203a4a543ab88c91226237481287310872136c8214027a05a12f426584c5204a00664369026801f40bc0029029011a3bec007902700ca15ac01380192056028419a84bf1d522d8c812826b04ca051480e8fe91ea6041c00490231be240c416987570d0e12749734087800a00046f881cb0eb64ee2029d199294e221200cd02f0af6006400084570b5d009e81780191df6000404380531c4600fc03988151042009c2bd85a90a6615444b040279df6) (q (ReplayFast.packedGroup 6 0x17cc039812f1025002e2998005205200247da80010a6e14d4754902500ae440c9bb85fd030e3e2c0d68efb020e409c0048fb5000a40a400588452342462451c81690596187c81781bf0dde162481882d305b2407415a9018801706b42c68efb020e001481490270ad601940048fb5011a44d420685f3205e40b40df814b1c460cd401f80730092191440940099df6000400581ab001202847548017204a009c2998fd5030e074c42f91a1001e409c03b81f2801f00240508ea9002e4094013853300ae003c21c88530919009e0048017204a003c815802700be0194711902704d6096c80e90310eae27143618a58804f002c004902b000a40a42b681ab011a3bec0138edd186a46ec909917f255a216c8d091c5030e06240eb8f8b00de409c03b83351ea601b4a0d406f801202847548017204a015c8158005001618f477d8439010e3d4ca01806f205a40c47f0875701d240742038ea3121e3102043c001001202847548017204a015c05c82a1011e043c6548f67007227d41da83c503ce482480c4027801202847548017204a003c005902b000a40a42b681ab004e3d4c043807716f240c416982d9203a406404e890f0eaa061c2cc886503a501de004902b204e02ec19a84c500ed02ee00290290866476c8db800920563bec9bd806d2156388a043c00901423aa400b902500ae023c005902b035618f400290291df6000442f88c503a6075c87e818703120bec05c8f8b203a0ad415d810f19521a84a058632804f00240508ea9002e409400581ab004e40740438755013a40c403791a110be074c0eb8187121e47d4203406f9df6041c00b9025001e01bc005409d859600240508ea9002e409402b80011ae60b7c16c902320324d8415a855508320c9a043cefb020e005c812800f00120284754800b20560014814856d0356166446288c9118e468446e8861280610340e9902d204e061c7f08a59121e161c346903127721cb2013cefb020e005c812800f001600248158005205215b40d5808d0dee40c40138599118a4684037c40d16f2409a013cefb020e005c812800b03560bec0eb825b10be409c8d0840c802f003c00480a11d52002c8158005205215b40d5808d0a6a203c7118017099612fc8169027028a09ac7a9901d00c21bdc35c9030802f11342ca88c710c2074c008c187264d003e005800920560014814856d1df612f40089027001e409402684310a6a203c2ca8e23118a139445093992059003e0089027097a00240508ea9001640ac0d58efb0002136c711801703fa003a008c4bd00120284754800b205606ac0029029000210cc0379025004e40b42f6937b115e46dc430801080df0014814843300160024815856d0a6a203c2ca8e23118a01b48db937a804f12f400480a11d52002c81581ab000213c40b6885f0023231405e81d2801f061c7ea4009801606ac00290291df60024812804d001e004401384bd09ee1374711902700e6476c51c40278012409400581ab000a40a477d8027010e3aa2013c011001e002400581ab000a40a477d806f204e28e405d91a1004d01be03785cd013a004205dc00f1df60024812804d001606ac0029029147246dc8ed8073279201b4711409d800235cc7fb80250af202742a9837325c502763eb85af0ffa186a043c5390ee501be008800f000a40a4004902508623bec026800b0ada06ac046800108ae169c2d785330af2409c03291bb234222842328027a776051442c8a64802b1b0430d4011801e00148148009204a002c2b681ab011a3bec6b9902d0112388c0088f8b00de00540138c130982409c3b790a880df0014814808d00124094005856d0356003c0448e231df6175421884bd09c237548134027838218f40028d730bda4c3481385791fee12e422193150c6612aa008c1090312187c7988df5223d003e0049025001618f400290291df60004165800f0022388c013806d204e15e47fb84b90062110c076806f205a00549fd86c70baa07047c5863b0c3e3184637406f8022388c005800f004e000403690271fee0b2c2bc803101da01bc7c581c320460b4416f901d0cb240c2037c0111c46002c0078027028a3d4c0029029001240942188efb031249dc45d88ed0a66202a036c8590015009e27084f7204e17b48164011801e002c00884df204e17b406a401180de002400280011ae6009c9dd85790972003435291fb0d5240c40088e5b05be0b648118c3d2031009e004806f0596409400581cd0002009c81385791fee00c4076806d02a1009e77d804d00e6204c1658005205215b40008fa9176e1a347a98027203a01b4043857d0ed20dc401d4087a0621ca40068c2c80db001481481c1283a040a007cefb0012409402680052052003c7a9806d1c46021c04e9027277653d204ec2cb000215e47fb84b90062384c81186a505be40c2043cefb0012409402680052052002c2b684bd00e6204c40c88a9113e415481384dd265240b203bc145205901b60078f530192009e00082d1059a0b4c81190192062024c03b400f818e0b2c0029029001240942188efb009a002c2b681ab011a041c96d8f2f108a22dc0078e2304e63aa40368027203901b602881e7000a40a412e8fe903d6406415a9361053214cc36f850e804f001481482d1059a0b4c8119019074a40c2007d11310322802006c7710eca) (ReplayFast.packedGroup 6 0x1f0a008c00b09ce3bec812804d000a40a4218800d205614d4007902d0baa132c23288a3107a00247da801917da04f42ac8f53020e004479840198bce003e0048a46801b00247da814b0016520c0048fb5001a04f47a9400da05a409400584e10af200247da8d7304ca3fa40068f3f1d51003677d810700c200148148431009a00247da808d001e006c403888d108a0032007c005205210c429c8efb0baa013400c8469020e00247da8207024e20dc007883e80333bec0048fb5114a2274007c88d232e0036a01902f084241b2005c0091f6a002c09e80091f6a002c8138e23001a1324033400d9df600fc0068005205253d4813400d80123ed400581bb204e0004006800f205a17b481781e5003240ac88092e1247625641a380091f6a06ec00293e1261a18e200cd027001e40b400580091f6a003409e8e2309920014814856b002f00247da800520523bec01f880f00e6409440e88cb0b2a14cc29b91031d51003e0048fb50282002a006c0091f6a002c0a0800d1c46061c813902d099217b4817800f004209ec00c8f8f002d006600f80091f6a409c01380451d5240ac02b80192049003e813902d0bda40bc0068e23001e409c81684c900123ed400581bb005a4f8400581131df600fc0c380091f6a00148149027086601940468f8f004e3aa40478197008a3e2c8158109003201cc8128813087a200c0f38038805b40b491d82ae801f003481380091f6a002c0dd804927c204ec2f1802d006a04144b1902d0bd217c471184c91df600fc002902908660194046800e809300247da800b001a409c81685ed205e388c2648efb007e061c0029029086601940468137002e3e3c0138ea9011e065c7c58109008a13f421e8073263e00e2022c3fd0da9009e0048fb5000a40a481384330ad60004001947d0af6440440987c30c3a1fac45a93b90a29005e813902d0bda40bc0068e2309923bec01f818700123ed400080171d52000c250857b220214cc93585ad17721b5200bc5e3229e00247da9027205a17a42f8800d1c46132477d803f000a40a42198065011a065c7c58109001f48ec2538073102622a4401947f0cbe0cbc3c1400d80123ed409e800ba04e00247da8f53001a002c2f9814b2059002e006800b1df63d4c0029029204e00247da80172792003c42288b71042466c30e8027205e187c7c58049030e0112024c0091f6a06e40da8efb020e0014814856b011a060c0a5902d098a40ac03d88ac804f409c0029029086615ac7a9800b002e12bc0078845116e143c32d919b0c3a212c44c8821231200247da8001037e009c53a901900a201243f5902300aa3e2c0c09267004200d44bf405588061c7c89987ad0d3101460c3805500a23e2a02ac18700123ed477d8045832e3aa4022809e80a300247da81bf000229d480c8efb020e41ec2ba4027a04e001481484330ad63d4c0058017095e003c42288b70a1e196c8cd884b1132003477d810700ca023481893b90e561a441328fe90096201c0f6802725023e2a024c0091f6a06fc00081e4804f01940029029011a3bec08384330096201c0f380091f6a06fc2b588b70a1e1b7c8cd861d0002009c81181b30092079477d804b22e620840048fb5030e065c0918ea9040a0292024c40307c60ed40f08182804f0f14885400f800a40a48138f53001610cc2b5800d1df6041c03280091f6a02346b98131081a43fca58835d205e3e2c81182651fd2012c007850f117220240f381eb2032210c98582eb078a4c2420b841b0fd2398c15c87d6801f0004048867d00123ed40028d730dbe003a00bcefb020e001481484330ad600247da80011ae622ac45788b72226143c098840d21fe52c436f835d205e3e2c81180910cfa003e9dc884326160f1420d87e904450036813800520523bec711803f001a53d40068efb1c46002c7a98107000a40a481384330ad600247da808d097a0cd4264902d06de40c4007902f036a1034422884d116e22cc28784af0e5622b2007c0091f6a35cc6ff400d804e388c0058f53000a40a4813856b00123ed42fc85f3205e40b400784bd066a127483691010eaa18741b7800d233640c435788bc801f00247da81bf1df600fc0029029204e10cc2b5800f205601cc409881d115222d4465947f2336143c00b8596801f409c0048fb5000a40a4880800f0c3a15448cd80831d51009e77d8e23007e002c7a98107000a40a4813856b00123ed481293bb00aa40bc00c902b220218748cd92c9117100660048fb5037e0014814856b25aa204c40e8fa9116a232c8be89af272a005e390861d1f7a40c2007c00109ea40ca005cefb1ea6041c0029029204e15ac0048fb5000235cc299800b2056003c81285391d52023c00b93bb00aa40bc2bd86d50b5a2fbc53f40179df6041c00290290ad600247da80511bc617f40a581871f1640b40d684c10be63cc40978836801f3d4c005902b0a66409c000800f1d52005c71184ed206640bc0da80091f6a005c711814b205a17cc2768efb020e0014814856b00ca02340009135115a4684135800d203a16ac782857d2061005e0029029002e028c81640179df6041c00290290ad6023400084e90b4e40cc405902f036a0034456400f9ea6002c8158533000a40a4813856b00123ed477d8d73220a065c7c581ad0032388c01f800f205a13a4045400f8992))))) (q (q (q (ReplayFast.packedGroup 6 0x3c601583a1011501ee23b807b0c061e7c1dd80e30bce386423f886b048616ec4c2407b80f60eec30192f10bce057c2e4844d27aa26ca03dc39b0c06178c595807b0bce11340cd81cd01e20f4c35d80f91556325207cd3d5155610245e840f18c06178c2e185c51656179c59e939b007208e47c7407b872e01ea077d11d00ed035606f866f16c9032e1738b8681930b340f5933a818f101c8f582f7040632bc16140c18352499205fc43d183102f60068392803b03d400e40bb899e4b4205ccb4f02f1004e3a48012816b07a40b040af8f1e12c2054c78d1e41029613890be81470104747885681433bbc1e4408d8fee1ec42f0408b81160284564408b95de023458494270c2e022c7b880088143023436d8b08813b42fc1b68b02811b1f043d38aee81171b44580408784162fe2041c4b51d8a2d9203bc08300ee2e7a041caab171501ee0f08b2b033501de36386d117321b6c5ba8b9b2796113422e8c4d001101d652d8cb914c501be83f8b5c80db01ec52d406786ca026ca70401593fe2ab2006c7f9002a084c0068713270e0054037852100da1d8c5fa847b00360304033406f801a1c4c9c380150d9e006c03780751ca21f5c3c5912680eb0054367800d0e264e1c00d86d920e6019e3898067032a155a037c713270e026403740678e2616840ca81d90ab900363678067001a01b6389852112ba39cc4288703149205ec39f8075176251a2006c71300ce003494c878b10f50036033806d00ee37ec00640778db21c4c00a80e3067a01dc57483f717721ee46948e1907a24c4c5d88b7713a605f43a1855b0aae11c4054803903f6498203bc33d0e260054071878924d6300431983c913da1fac5d88c090ee90036389806d001a156c2ab8057089a2fec00a86d70db21b0c0338ae900762964269848f075600dc2e386a10c722bd451993e923da295c30d852f0eea01dc54e8b6d192e1fac202900680f721545b0407797d24f545f3400d8dae1b640368067002a16943b8876504262ba40f2800d271a17040228bb10c720fe498682f504b2095c0a8406fa1c618ca036c71300ce4e1c04c862f17e248ba006cc2f08de003464c8f711981019e03385210e2601b45288519012600543eb878b13be0f2c8c6828f17621fac641406d8c5e1f5c3d0809880cf1c4c3eb80930e261e243c587851802019c036855a80cf1e2460087850f16024c033806d87162ec2033c78915ea18e40be801523da0f1404987130eaa1874299882b0aae035c07980f101521dd412d80670dbe0a5401c842d00da01bc03b805f289e34646918d1d1a4a348426382d1011a158c0d48f3280ef33dc6758cef19ea33cc046856300ca014a037c813103622d444685131b3246646d9406d9a26338c6a98d551aa200fc353943d0a25019e3cf8299006e17ea00ac71300ce005460287f920d245b46ed831700da0b2416180af050a29d45d8877480db005438987f90fae41a48b68ddb180a019c0368285056e2d52036c3170f16376c38982c5079202bc33e87750b3e1ce200ac0670e2618bc28c801500da01bc3eb406d8f160c5c8c683cb079e1d6c05785a500d901be18b80150a3a02543898a6b0592512c05a828900710056033851d0a3218bc04a8713006600841a289e5231a0f3c3ad830b050a02bc1648b390ff2008483486d90029019e0338c6d275a18cc3c485c700de02d4338406f980a1c4c2ad8a8512062ec2036c713058a0b245d482891421019e43a802b0131015638a817718a240243fc878b062e126456e8cc30e721fac1ad877480a30a142ce4049843e08da022cbb90ff21c4c3ba8a5d243500b602c848d0c265142013c0b70cd2188200dc037004a08aa00cd3110082497200bc0b10589005652581948023054c665400fa63a3922005c70f1df100260078abf001631cc015800915c5003e3638abe801b1b5c63c800d00562b8a006c94d0d9e31c2005c6d118e1002683093cb22ba31e43cd820b14fa19e43fb86db1806436c3764005a0c22912001c7fb1c950006000800b057e3bec001902d0baa003471180052052002c000803f097a03bc26f902a80070004271800a80030044007902b0016002488b84430972000c812800d1c460004267902d0b5e179400a40119df60034711803f00e600148148011000640942188efb001a388c01f881510ce128a008c00f2056002c00085332025003e002902900064094218800d1c46133429a8c1d286900260019025001a388c0058005205215e4407902a80073bec0068e23007e002c0048fb5000a40a400084392906296488b89a72056037c07585612062003c81684d100e6005c09a881d030e1d543ab81e11196000c80e85951d520c9c35f825f109e015c561820111e5003e0058439222e269c52c80091f6a02fc0a0800b0b0a40bc0068e23290640ac81885610d1a3bec01f8005205202347a981b50022003c80e82d3243d004681880052052023480c93b905b24fac46e8736801f002c2c2902f1ea606d40068e23206203a4075805f00123ed40029029011a3bec007881323b6465c9468e251212408c1ae84170d5a10041888f8a801f00345008e22801b003c816800b0022136c21c80091f6a000409e8f5301f23bec0838005205200348158563011a096c132826b20623fa480e82d30eae22b474d81b50366406481790230b0a) (q (ReplayFast.packedGroup 6 0x1ec43db8cc70f46062c64c8a37199502763d8809d02ae062e3678ccc82af02743d8898b027a1edc66387b902ae2d9c6528a8d19a9055e00487b11316020c36c803b0506330204ec0090eaa1ec44c5813d0f6e331c3dc87a3013a2d447e98c9f02ae3c9451341578f62045c1f681bb17a902763d8898b027a1edc66387b902ae33043db86d30bfe1ec430d818b198e020c54a8c2f093a0fb45f082fd013a097c83b418b8f621ee43db8cc7027a262c0ab8b5d1982045c05441578caa01ba06dc78d0f1e21cc3f292a681533c9451a408380121ec4033808319821edc66393cb0f62019c0418cc10056129c3dc8b5d06561edc66387a30b9e4c02041c7b10fb1019e3dc8b42801f29dc152802d07d62f040338347001e1e4489283ad156a07049868e7d066e19348cf826b02ae186c369829c80cf0fac0f181e1154e003c3fd80670f2221ec8928ff9030200cc599829880cf0fac5e087fb1f9e1fbc14d8112805b1ec459a90f90d8e00b41d786d70da21b6c7388f2300763a1c0a58426805b278487c89e908260dbc9c4934d0d8e003c36b83390b0e00b40a590f8805b1ec436886db007643e43cd87fb005625249619465005a2f92007c00f03c61edc3fd87470fde104c1f58e1b282a19b4110808314e5003e1d682bf001e1b5c87c86db1d0e39c40a5803b1446109a007c2a503c6077400789cf0611003e15f82bb0056003c033820304be39f40e840679c6602141528a19152a07846fe8e3303ba019c4d0831f1cfa036a033c1e11bfa38cc0ee806701524d3406dc2bd04dd02a63fd82b680cf1fec1f58bc114e2070405487f2801f38cc15f82bb01b60a9404284bd03c200ac66381e303ba1fec3878dfd031610943f787f30d96097c129830d131a1e3c3c884b50b0a00040078bf70ac2400402082db152a01b4039822906c620541ef882103ea449498689b7182e38dc69c8ed900ce4ce20facba504162ae20c5c1e10e1e37f41528e33057e0aec06d8cc707e20fac9a6818b28ba1bd454a81971bb23ca412686930001062e7198085054a1fec015818b04de2f9448f949a83174d3c383879303ea1214567818a81b71b6404281e303c207743fd8bb51cc215ec7388a1716de0cec2be89a10fda31dc8bd83eb0f1a1c3c383887901b609ba15dc1e30ff61b7439d8709137a0aec19d9210857f0a9436788d90da21b4c663846d0b4e1ecc9b88eb1214a21e4a2e80010d26425a15ec91f032f25040cb8ea51d690aee3848e2f1bd60fac9a683f2854b1aec15242b98fe216243f742b78fde1fcc7dd80a98a4602a2152c07b0549043e0ca810e8477493411d42af8ff61fbc192897a854b28945ab4293860610aa0e0c3ad03822a9c80841c1875a263473e409d876e113417e8667052614cc9638b030ebe1c7c2b4937110e6027413882ad008e0bf438f937104e20ab475884ff13160a9489681c0854b268c637934311f618a416f91c085270bf485e875e851f1eac2d1418b83162b7a100c1b5040101163b8876500890a1e18e94cc83fb545c30d40c183520b44060886103f90a062e1888081d7039c07583f10e8a3eea03dc7c10f8a01ec3d2828119361b4c65b428180f61f1435d89ba80f700ac3e087a50f4e0a0457894490f821e9c3e2807b00561e943788af085030a04a2487c500f61bc4140c7c50f821e943d3877b0eee0d3c301867b089a17542f38c6484ff1c5c8e441558f0e1e745d1410d82aa0432029c15500a502260aa808884fb05545fe427982aa44ba13bc15512a509ce0aa917e84cf05546f2425d82aa3962121c15512f908fe0aa8c34828705540a1423782aa2252117c155230508a60aa9412844f055498d422382aa5112109c15526d908060aa88ac83ff05541f041fd82aa20c20f9c155242507c60aa88e283db05548dd41d982aa45920ebc155232507560aa916683a3022c8f5807683772a2465281bb193e070636981550cce0bf420388fb035226c4609875f16063d842c8871f05be313c90993711d622d34410827109fe323c85f82ad040651849638ffd18d106ee6528a8911f6073417e80870416289c1588097034106e6a6287d506b106c60e181c513d106ae5638009035639ec5dd41ad8d9e26620d5d257195a1b6c5104197928230dc1538ff2831b1a9436e418b943a312c4b58b80830b43443908010830715ec1c8417b8f3a1c2c88c417988be53ec33f416d85fa2c2c9b8416ba72627ec7a8415582aa1f043d289bf0d7e05ac0aa87c10f4e00ac4d6894d125905ae0aa87c10f4e24640aa816d0f821e944df816b15321bc20b6c155273e05543e087a7127905ae0aa807b0f8905560aa89cc82d309e43fc83b121b5059e1cf904c82c34afc1468345079a0fec17041558fee1e6c3eb802b122d054e146870f256e27f2093c0eb03fd02ce38685570abe02cc0934149929a04f6015808a826f349468c87571a5503be077808a826b3cf40454133816e2b9ca234131a42e0b22097c0390c9252da096c75d0339049e04a8800824b087c6ef412394de038a08acd1b0fad044e0df82f881af035c90c410f8912123c02b864a821b018ca424103896e12e401b8eec81f31c7453640f18f7609da03dc07b11de01ec0a9802b0f7a129c29793d515561f047f587a50baa53ba03dcaab0d7601ec51289b480f7180c35d80f1040601ec2e48f2b1365) (ReplayFast.packedGroup 6 0x20610e879f0106533a00ec7850fa200743f840719b8a37446df8dd3085e3ab200ec7870f0a1f443ea801d0126025406e87051661007608a815b038a16343ce879b0dba12f426f81c30176007403880731026205440c881b23b622d44108861111a0204299857b1bd2043416882611aa234042a48d53233628e430e8740821b14cc3c287d11b5e36c4684842f0a9236cc2b5919b0a1e187436f8bdd166102261058ac080e31e6c017879d0dba14cc26f84bd022a07146788ce319de33cc672951b05a206a40c68065085e336c2a48cf50ad628e402981f303aa46dc45088b728fe119c1f4850e803b04543ce879b0dba12f426f84f5017601c400e40819aca35846a381a92332099c3ac407180e235a467c8db71aae0b4420280811c3e489c0868d0e80e307143cf81c700e2022467841c78f3e02246b140719352071c6a78d510be610bc6a68d2d04ae07240388d48838f01cc40d888d102a20843cf8901011236bc6858f0f234e04360c382a11c1902262ea800880e3028c113835d020a04ea00ec1c51a2a347c6908d1d1a26337469382d103521014044922700e215ac15082a9030e348c00e8006817700bc27a84df097a04546ca8d9719d636746a58d931aba10bc05d81a9102622a48c58d9104ae35c40f49401021a12944d48d1883871e6c3ce86dd09ea137c25e811502b6071401786d5176a14cc0e18d951b2e33ac6ce93a11a31070e3ce879b0dba137c08a815b038a071c0e18d64838f04540ad81c50f3a1e6c36e84bd048601cc40a88210daa2ed429984f509be1f446f482331b82071c6864233822a056c0e281c2838f08cc0e342438f3a1e6c36e84df022a056c0e281c319e507160e28cf1009e33920e1c6d5176a14cc3cd879d0dba13d425e815b022a070c6728d631ad201cc40a8867299634520e1c6d5176a14cc3cd879d0dba13d425e815b022a1f440c681c322d208cc0e38cf91b9201cc40988b517ba18748cd42338daa02dc5998b1e838f1e7c0c5879b0f3a33043cf879b0f42071a0e1c5330f361e7436e84f5097a0454017879f0faa1e841648d0b19b6343c2178073102a219c23381c3038f2a5410584a6838728941cd8d06831b1e6c3ce86dd097a00bc3ea8097055237a4164882323b651f454a8ced073637ca0adc79d0f3613ac36e411584c6056c6d08ced0f3a1e7c3d084eb18660654299811500360a841d34139859e04e4039415b99da056c3cd879f049a00040c684df043a133c30d8da8831b36b43ce87870f0a1e6c99b8da3097a3a320adc24d031a1e143c58ced0002368c02184c3085e087403986c909ea204c40a8da9115244ec6d587eb0706367c0ad8e031b0a4b344cd8363020a3c34699415b9b5233b43c48da511f217cc699815b261a18e4880418d8f3a1e6c26f818c822b36842a88d06805f097c0e18115005e1dc45ff41c5808601046b141c3838609a46d341c384d600bc10e879d0f3609a412982b705061b7208ac02f0ee21964a8340a98316253a017c7d5015200bc12f8dde805f09a405480930faa1e1c04a87050f163fbc047801f005e1e743cd87a1045636146838d5f0d92275c153915d124104265d08cc08153097c12986c9010a1b6413482d9097a1e6c3cf815b071e138c27a80a9021204546a6800119da357c6cf8da31b4e06a42b28242822b00046768d5f1b42368c6d381e9085e46cc2b28f8904ee36b408287eb027636ac2fc8d3282131e143c587d10faa1e241ae9261068200046768d5f1b42368c0f48233085e46cc08a82d504ee36b46c281090fd6380c6a18633078a454a054c0a9038607240e280011abe350c6cf84971a6502a604284bd038e02a20e1c1c31b550b6616c81cd05ee1e143e8879b0f3e062c53683d308162f8216cc78515a10afe3c387d529f90af61b58d1c83871e143e88aea8153070c3cd879f0f4233b46a68d331a8648944098819011600248cb927721ce43fc0c3892901510aee3c28a72856f1a3467680011abe131c9118da310261a948c594051b590a762998dee853703f40f242998f3e062a119c1e904663992141c2690f3a1e7c3ea8ced0ee21b646d3821d09a213342638da91b42368c24491cf1dbe156a12acce719e61a4c67e42259b4e131c6d1422184764a4210eca21165d0856218822e83c74b1c2408225042a1ba201dc0090316332c0158b050cf21b6c01d845d1461078612b8da883a3024c04a865c83830d0c8b04161851a1c3c0e882c722ee0c5410e81c104aa02540b041c1851a1c3c0e882c7043a45dc18a80910381074604780ab016205840e0c17302de0b820c5c07b168505a636c8b9682af11e40b440db85722ca2041c60b001101be007909880cf019c3d887b7198e01bc04180db0316055c6658c9919821b4c6138c2e82af00240c5815700de020c06d813d0f621edc66387a303823f5c65141c18f621edc663865506561e8c7e983e90b6a2a249c98a93144d062e04187b10f0a062c8758c8a83171ec4666806f0106036c3d88ccb0d9e33049eb86d9185d055e3d887b916b9020e3d880830012326462b8157148233020abc7b118ae326400486d31d4230ba04ec00f202101be03787b11316020c0048c570bae117c22c8cc10da630ba037c7b1131604f43db8cc70f7202740ab818b00de262c7d28b508317195432d8cd282af1ec404e86d3185e))) (q (ReplayFast.packedGroup 6 0xbfc1ed859519de14cc179891d00d503760f491c5101a03740f740bb873633e405d89a919b902ee67c87890be617b466f8cfb261a07242c48ad4810302d410e801909b233cc6738ce503d2030ca748b9310ee336c4598080816b030c00c801d005e1e743c2879b0f3e12f405a8cf719ce0b3c05d8cf1091214cc082826f19ca1b740f4868d29d22e4c437887723be45c466d88b711663b7c9fa8cf302aa33d42b284c5086628e48cd84af19f2190467d87eb028e33bc12e8cde820b02d4a6440bb816a532400e80b519ee12fc679879d0f3612f436e86a519fa15a434684cb19f2030c00c8ce7005e09bc67281470446337c0d3814d19c502d600e80bb097a02d41318da6816b1e743cd801d0dba1a3400c8d7d018602d46b340bb897a030c00c879d0f3e133426380bb1aee35e42448edf24a6096c2998d051ab6360c1698757235102ee26384cd0176098c6d0879f24a6368a05dc0c3059e134426684bd00320074017879d0f3609bc36e81050176358c6b48edf04b6264c0a38d031ada35ac6978569036a3bf2082c68d0169030e0178d190532056c061879f0011030e00e802f19d61e7c08287a10f3600540178d9b018620644308d91075a546420383db081e074c08f808a830b1e743cd879f29be32020adc299020a00740178d9b19d61f44215879b030e030c40c886117c22d7420383db03a6103a0acc79f16850416017839b1b2103363ce879f0f422c1c63f811f1475032630389a88187489401792d51b2a1e743cf87d5097a131c2448d971dbe2b5a041c44d19ee12542b2831909fa46dc0a3814d2582337c0d38ce28033007400c82571b4d006612b824d005e071c041879d0f0a1f443cd86dd097a030c43c80cd1b22357c6c281051cca00641668dad1026206c36f82f123ce22343a994a301920bfc0748846819b00bc1268083038e030c43c8d5f1b220a8c6c240c380f61e743cd80c30db902263ce879b0f420222061c79b198e357c0178d91047208f425e879d0f4203340ac80c305fa02260448be682b300bc3e89036818700bc6c887571b5a1e6c66384bd1abe399440d888d102a208440988b5232e01043ce879f02b20bfc0c28a9701862a0c0ad8d071d1237a2061c7eb018636ac2b3822882b700bc6c887850f161f441c28d9f05721fc420281c902b506166af8041005e36443c287d10faa0b241618e031b4a158c11481a30186367c15c840502b71bbc6a640c381861fac69981b51b5505660178d910eae36b43c2878b0f361e7c3d0878905a20b3417d8d9f1b0a002456080c307ee1fac7018d3303ee2dac6d586331b4a1b7c656911d280645f4a2040cd9cca207446580410f3a1e6c3cf87a1160e322c66a820b1cd203347448596822b1e6c3ce8cd50f3e1f543d094311d9e36842af89068107071c00e86ab01050416020879b0f421d5c58382d30f3a1e7c734820b0316335206ed16f041d020e3648257010502eea818d668107089410e4081a7ea51fc67a40719ada35843f58d6a80d733940178ceb19b60aa43ea82c90f3e1e6c3d083bb07de337200ec06b09ea1e143e8801d0afa15ec3f6401d810201ac25e801d022a01c46b484eb09be36f404181e11afd020e020802f1b3a01cc40988a91b8210bc8ed805f059e028c8d9821306ba374408287eb1b9e15c4ac781ed20aa04ac69e4071810201ac00e811500e2020c27581c502b212f403988131152462c06e84bd005e02ec6cb8d711b2a10bc0db40bb897a53ac05d8d77085e44ec2548d810ae61fac6c14159822a01ac00e808100e2020c27581c5097a095c03988131152368c6d08fa9227615cc6d587eb1b59043607f87c281bb12f46b28d63085e44ec2548d6b0ae61fac6b6408389be01aa038c06b09be1a34040806b097a007408a802f0f3a1e1c3cd879f0faa1e8427581c50106256408484a700e6204c45480dd04de0e6c5128af7152a0b2416180f522d20bac5b886ff030a01c206ec2ef04ae03740ac80ff037a03b206ec0c306fa00cc13d40838e3e16343cd879f0eb24342040c06b003a1e6c3cf8cf909be33cc04087eb031633ec2f68c98810301ac26f8081038e0952040c06b0f361e7c364818b198d01ae08a879d0f36087428586dd0d1a01ac67c8ce5010233c42608cf30af21aac041408199ca33e4017879d0f3e1f54244855105920202035c79d0f36045428586dd0d1a08740ad8579021a1e743cd81150a161b74346815b0af24b1410e801d0a161e743cd81150dba1a340ad86a50d5601ac26780dd1aee02d617494ea80d715e402f802f1b3a37446bf82d3016a2e4c43791df1a1e22dc07a94f11dbe16ac6e48dbd0a6601ac2b78d8b03da068c3ad415b843a00bc3ce879f02b606340e141c784ae33b200ec01d09ea142c00e40bb805e365ca758d78803b007436480ba836f07a4a0040bb817600743468115005e1e743cf821d02b606dc67c81c39b3a37042618dbd091215446878da91726095c6bf41b7843a00bc3ce879f031a33ac6778cf305a201942608cf1091215142a8853319ea336c2b58047055246fc0d481b719c641b467d418d843a00bc3ce879f099e13246dd8d9709121544299946f1a19056e6728d65099235a2086cd69099e4b146b140dd805e33ac2678d94817700743c287d10d4a1fba041c02f0b5e169c61180f5010236746bf8b931a1d) (q (ReplayFast.packedGroup 6 0x15ec3c2878b0fa21e6c3cf818b055e01143f787391c421b0c6bf8693198d005600887850fa2126c00a4043a9ae1d4201ec8490021007636c8010802b0054008802f0fa21f543ba86d9043a1ae400e850b29c9007600886d9002a00663cd879f0c3633e200ad4d30023007400c80c3016a011c02f803d009a4894409919711ae00540e6814d027e014c17d801100e201ac69d80431a7d01ae035940300e63492035c06b1b0101ce0da85ef1dfd01c66e68d3d1b9e159c0da81f08023013400a80c3007a014c17e839b02b206fc00882bf0ca20734017879b152a2d749be8b9f12b605848bb8875181d004600e8019008e00f4026839b002a04fc03880c3029a05643cf879d0f361e8403987571afa373469d89a9021200442538b5d0bd60d9c2494073816a0874364879b003a00640618047007a01341cd83ad005e00540a6813f00a6056417e8071039a1e143c587d10faa02e413180730b121d4c1c582ed058601d420440738f3e1e743cd87a11ba235044d481090022129c5ae85eb092501c60178d17026e34443f582bc80d70dac2044053809a00540a683ad003a1e6c3cf800900a634946e680c917c1014e05a804d07360eb43cf8015027e053402392251036223440c889f007a030c00c875700d601c40ef939b00a60bfc16582cf1216360c6bf8d310b0e2d0c0898dc30c1d01c63cd879f0f420a645609519273a2c9a035c79d0f361e8414c8be720c22b0200ac04d073600543cd879f0f422d0c09a40538f3e062c0444015809a098c05a821d008e489440988b5009a0eb41cd803d018600643ce879b0d92014c0ac8cc7002a35246a380a300d63b5c00e80b5043a00f406187ad003235241678757008e489440988a9009a017c32a93cb0d2e113424a856522f213f40f88147025634b2035c7571ab2351c01787d505420b0c34782711c0619543738d5322fa19ea00ac1590f36331c3ab802f244a204c45a879f0faa1e8400a806b2a32061417e840507de01c416140158f3e2d0c3ab9225102a2034409805f0f361e7c3d08cc700d654640c2801505fa0bec1f7823f005e1f5416182eb261609c43d686550f361e7c3c486e700760a3420081cb1ad6360431a8ef11316042a038c7850fa236e41768e03294636cc36f917d279501ae3ab92251026061c0cd8e1f00d64c2c6ba8d611b720b3c7018db30ac6075c9868d3480d71d5c0358d831aea35bc3f580f71b0101ae01787d505861d5c02f82cf047e01ac039807080d701ac6c340738f360a8c54a406b9b1e1fac6c64053816a0064023801d244a2054406881323164a348f3804d075a0e6c01e80c31afa35546b3829900a6061c0cd8e1f1b6a4c2c6c494ad0eb1014e6b3802f0f361e7c3ea87a12a320bf420283ef1de236d4161930b1a8a031c067404d807a00bc00e8047016a0874061801904de1b24017805f0f3a1f443d08789244a204c40d888d009a100c212931722b210ac0ee8da700021d5c1678dad05fe1fac03582a11b5618cc5a5856703023c1c6a1404d90362234101804d0f361e8400082cf05fe014c039915d158101ce3ce879b074241ac5f340538f3a1e6c66393d117c50136409918b0406017c3cd82fb009a07340008053198e4e7c11a4053a2ba1e743c2878b0f361e8420492ff07a62c3c1c1923116c1013617d82fd103622344098da71a9a1d5c11f91a71b5a36ac3f58d9e8087050c204403d803a011c0618019016a013401e82cf244a206c446830105421e6c3d0879d00a500f66be8d4900e6010c01e8d771a0a4fd49128d7b103a158c229407380e6206c40e888d119646648d88d751b021fac94a8d82809b073402380b5043a030c00c804d0d92020c05d80731cd2206c168888d08120c1205dc03f00823452041c79d0f361e84150808300a70a6466a89b900a5020e3cd87a1160e1e746ad820b19aa4574667404d84c60132029c79b0f422c1c3ce8cd500a6020c5c78138810700fca3940538f3a1e6c97f8cd4809b1e6c3d08b07005e007402380b5018600643ce879f04de000416792251036223418082a10316335408a81e7171e5592023ccdd008e014c0a68cec808f01340238cf10f361e7c67c85d50103062c6454053808e33c400e8cf7016a0874029853519ea1b2463d8047016a013400e8cf70032339c03180c3059e338c11b8cfb00a633c429a8cf50f361e84583821d0f3e138c67984b30aca33840cd81a5127e03340a481d880a702d40268ce3043a1e6c3cf805319e6138c8688cf880a702d4026801d19ee0064673806301860b3c11b8cfb008e33c42b28bc900a6231467795430fd633f2026c04719e2030c00c8ce7059e018c00e8cf7016a00bc3e8879f0faa1e843ab8cfd010233d42ab85630a6a33740268ce31dba33ec3f58cef0852546c0608009023e2af2026c04719e23374026801d19ee020467a8535086200646738063016a33b4131814d027e339467c8cdf03d217540838278810302d410e801d0d92011c63d80b5043a030c00e8cf70d921d5c67e8e0319d2532467282a3005e006413787d50586011c6788ce700c61e6c30184e319e62a548aa808280d7160c04a82ba808f532400c80b5043a00bc26c808104aa339c6798693003a33dc2b284ef04de1b2467280c3059e018c05d84ff27ea380c2c18dd719b633a4106804710ae037444388c303e6) (ReplayFast.packedGroup 6 0xef412e412981ca008c59b86d702171b3c09f81058056075c16f8eeb01160b7c105822681cb060436c821d027e1b3c36187f924360fdc02986d705a20b7c78180e481f71e4c29840eb9f9a1f347ef40e58056099c10c939704c5033e16f8223055e2e3c15340bd805604142474083819e2f62011c6d70d8600ac16880230216075c36787090e7638bc16f813f01d602f407287930f1a19d4041873509321b64327821d14ae279c41c9033179a04dc1378f03167609847b8826c81cb02f488780e522ea0a5c0b489e681cb1c2439d80bd0d9e039439a80af00ce1b6496185e481cb443c14887090e761bfc05e80e50fd24b6407d40e582b20392075c13f0216075c39d87090ff204a40a4878d221e1bfc0758163006e321ca1485290eea4a4c074933082c70a5c8698bdd252503ae4de80eb175a321a094c10b03ae38bc39d870902520c844de80eb064a167c1a883f30f5d04a608581d70e761c243fc81290eea0c3c8e88938825304fc08581d702521fe40b1410b80561b3c16f810b0d860b4436c821d1e06014c131410b835a04fc08582310d9e0b7c36182d1140e3c0c133423184621b3c16f939705f108c609f82310d9e0b7c11986d91536087443185dd04a908c609f82310d9e0b7c12b832d058632c40f842c384ae1b3c09f81d9044d095e015813f05e108c609f802b047e083c085cbc50215008e361887904a6093417982c3004501d6196832b03f5008e17d86d9043a095c36182d1005621e401182cd0506040c20840238d9e0bec0eb82f30db2087416f86c310f208b416887f900ea2a6c17f80230606033c57b865503e21eb4781869927aa099c38f844d0fda11241184303843a1b0c16886550f462bdc0f1849d0d350bfe12b824d04a6096436187f917c90bee36188790ff2443c3c6867517b101d636782df0d860b441168af703e21eb403a42f38d9e0b7c015870903ae022c5e282f285f307640fd42f38e2a08b436182d1041e07c43d68075065a0bcc1e98ab485e71b0c16881f10f5a08b41b44075841e0cb40f8807506d10bc611d823f03c251ec12142eb84c6082c133405593d60152174d2ff05bd070e1a2893a80ab1b6402a810b8d9e0b7a02ac21d00aa042c0eb903f05a2195433d845d0011042e9eb800880ab0c5c02a828d05d6024c38a87f907f63dbc03382e90386283202ac25d0db2087414686cf05be116c17881d707820bac049871505e601546f187f907f641cc2448067141a126430d80f50216068a179c71515160b22178c28d03ae1b3c16f865704e2010c9c7825c85df4f540eb42eda5fe0b42174c1d70d9e3bac16f42e7884e08720bac17500850b9635f82de85c31afc16842a5854a535216fc2a5198107d615281f483770a940dd4135854a04d2036c2a500d901d6152807485b70a944ff42d9854a0ea2168c2a5198d0b361528b1485970a9435b42bf854a26e2034c2a500d10af615287b285770a94a8c42b7854a25d2157c2a512690a9e152894485470a944a1429d854a272214cc2a5139d0a1e1528c9885070a94579427b854a2daa13cc2a517c109de1528bea84db0a946254269854a2d02133c2a514f5098e1528ade84c30a94627425f854a317a12ec2a518ad096e1528a3484ab0a944f14243854a2b0211fc2a5157108ee1528aac84730a945764237854a2c9a11ac2a5169108ce1528a8284530a9454f4227854a2a52112c2a514c5088e152892684430a94666421b854a2d7210cc2a51701083e1528a5e841b0a945d541fb854a2c6a0fbc2a5171107ce152895083e30a9452d41ef854a2d9a0f6c2a51411079e1528a0283c70a9454441e1854a29520eec2a5144d0766152832b196233020ebc2a5199507564ca804283a717040214101867a02ea059cb3d016503369ac871b0c420a240da94470202033409941b588e206d2098c71b0ab628ac2ab405182de05cc05b871b278204c402841cb8c66010a0e4c2fb26c5071e302821c838b11dc36e400f801e2b820e1c203050d06f68e191ea836f1c6c70c833d016e02e400881b5890623ca0d5ca53023e2a020d1c3e509fa08720c6c6c71445009e8f58203004d0046008823a8317004451f418580222b4a0c0c0110fb5058e0088df682b700444c84159802208620aac0111e8105360088f1c829300440b1414780222c320a1c011111104fe0088c508273004472b413780221052095c0110d8904560088f968227004485c410b8022396a084c01114290416008946481f70044a4940f780223f2206ec0111249033e00881fa819b00443b640c980224932061c0112231030600887d6817700443cc40b980220cf407180b70f72189c11040b58046009433b40a395ae15e47d640898902251c47f81e2810b086c2ff40838e76107203dc821053901ce4a4821c80e320840f9406ba4be09c49df82c280a70044875404d8b260872023c45d0439011638588f48087010c0228b53273e32b2022c07b195a010e0d586d1194d00f600890da803b019c53840199e0606b2008c011010a534400e8018805f03ec24f401d80221e6c3cf84fb0c350066008826d1b51005607d857d2755004600e94d10032005401e8011005e1f443ea86b90ee900f601e8015802a08743ce879f0912107c0214015802a142c6e040158f3e1e743ea8609043a131c20f8dcd00221d946e885a5002a)))) (q (q (ReplayFast.packedGroup 6 0x4ec403e82fd246207ba03ecb8f046d01ae0088226804b0044113813d156e006401282df044209e417e86d30112010e15e875e80534e6c0a481d303a20704572817711e5005e0088019167e506470c801701c60a545a381730f720cf40c5814912660fdc0148ab1054e12cc50d86ff014a2da41ba40298e960c24053891c802f00440718017156200a43dc83f7067a03745a38173029208cc06483b7049a4982014c01107ee005c01580e3163a022c11382df004b2bdc1684017968e05240ae863d26920022008c161002e1ee419e8b4702ba052459f8271002200a438f8ab10c7a03541448e190086009406486e88087005c70c83f7167e0a2449b8017168e004459f827100521c7c558814900d600640b0815d0c7a03541fb80e100fa1b72008c017167e0a241428271168e05cc19e89330f7238641fb81610dbe01ac38d80b7017206dc2ce8011021202040874017802e010c1fd83f900d60584015808b015605240b180cd033a0a6448540cd811e2e32021c1610056022c03580ab0292010c17d81d5012202544ab812e81570b7c32b828700a316e483f821a802f2f0400b8271050a014415982b50102033406980aa81ab4d24559826c81a70584015808b00d60b7c06a814902c604b2066c01704e20a1402882b3056a020403581610056022c3c883cb01ca0522055c0ab0fe902065e0806b05be0584066806701022aa43fa4081834203f43414051802e02049ac80d3050a2f040b086df0266014434181bf01b21aca028c051134904ce9ac80b70e360a245e08adb178e0f1c49b888b0022019c0da85e480a31c6c14482851782006407f814f02de01444c081330fea06d4033414f87961e443fa81db12ed034e38d8289050a2f040a483cb15b623ac1a280d30d0605a2040c01704e20584015808b00d60b7c072814907961e5c04040e585be09c406ac657200a1424134903904c102ae03582df02c2195c57f8016805301ac16f8e9902c1005e5e0806b05be05840e183cd079205740b781490f2200a49e080db0fa6512c00b82c5040602ac2fe80d50fea2d1417640d5803218f43ef80e505ea03b406a819e81cb0924125905281b71fc4062c2b90d6500a61e48791079a05bc5e080290fa6036a014c3c90f220f340b7802903862f04062824f05c6091c1288b29048a1884163874f016217f482987f4818b00641e487950f220f340a4816f178201ac16f8161060e2ca418a80e50fea2d142c180c505a2053c181846304bd03960ae80190c7a03942c08b65029e067e1688303228e09820b0c16103ad05a60ea8043012204ba092c6c90595020663581d080d724c40b4806b0102087c092833d15fa2cfc558893304e2067c1688c3b1689067e38f925f03ad04963678169126200ac0eb808b022e1afc168865b060609a4655826082470bac84f40818e320492035d39b033e048c17086cf0c7a24c40eb806b0a124f148a8808080d724c40eb86cf022e097c390806a82471c644989073090e11d43f1812311e5067e49881d7060a142408b86cf033e025c10b82bd0a7d085e35e830305a1067e1828931022e08c43678217033d0c1608b893103ae1b3c12f806b0e420b8210bc719043e261a0cfcacf0da6169a0b4c1491ef2085c0b181690fc62f041e6828501da02ac0cf421782920bec0ea8043012a1e4c22382168607245417fc721044101ae08b86cf0e32097c35f821f00d60b4210bc719025e085c59e868a85f7052410c42f99dd6075a179c5b321ae074a178c0e901b2037c4cb42ef9c92424c12b909c84c737b412b8f16809b2c1c02682628463160411842eba146187c7ce42cd8a7a0baa161c1d30bc50abe2bb936e854f15ec359429183060862140c74b0302058c8bd42678d920b4210ec5910439095e261821c84ab131c10e423988a2087211ac49d043908ce30e85ca8463187429642238c3a457a021c6350085086631b804283a318e402141ad8c76010a0c1c52100850606292804282e305c4021417d8c56010a0bbc527008505a6327804282c7193402141598c5e010a0abc62d008505360be8042829305dc02140918b8e010a028c09100a1033623b80cc808b543c022413f8ce6147a09bc019166104a600c8aae811b0064046412780320ce2085c70d024d005627c801481e311d414040e58122060a067c01921dd02be0e88968814b1e4c05740038e8e1edc001409984821b240784055826a0a940454053a8920b42011c20b16061c7c05294c680331b5c006c053001a1b3c16f802b0d860b4400c826315ee099a00cc6cf05be1b0c00c82d0801b1b0c16887f90d9e00f44f582df001a0064136400d80561fe401e800d0d9e0b7c36182d11d12098c10c8655051e0982006c00d0ff20efc03380230e2a1b3c02a815705be1fbc0eb871f0ece4c12011c00d0ff20efc02986c305a200ac01186cf05be02647448239046a2e3c11940998216098a011d335001b00ac04586cf027e03940118099001a1b5c16f80cf0032042e1338b8f04d1033e36186d705a1026636b86cf0d861b6410e82d105be033c09480990fd6039401183f907f604fc3fc8f0304ba1c4c5d8877514ae0c8c5d940cf81ca04fc01580ce81331b3c04c844d05be053417740998ff202643f68067112e042a04cc02b01ca008c39d80990e3e1cec3b2876103ae010c367855705be) (q (ReplayFast.packedGroup 6 0x4324138802900162b6c9e081cd1e3d00a6121823b00322c1c1ea934303c100862a683b680230a94077400b8032088412e800b03ae006400893d523ca099c388401185be1afc16887210da601aa005c049008609e400780290e1e002c16f80110e8e531c13890c90a82086a008c2d100424f2c0e989ee8017012414c80290cce002c00880af0109004602180190cce003c015808b223a012413c829904ba0a9403e803703a6517c9be80108093003c015808b065a010c014804905a2014c14387ab0b724c047bc82de80a700a4021800f04f200ac04591eb04060124168870f003227e4063821b07a61ee402987f50e3e01ac36982df0caa00849e5844d050e34dc543406b857a1d62029c02900860124168870f0fbe03ec0298eb105be2b1401040538c7a13fc2c086230712234c69b80088093003c13c870f0e8e498ca6389d504e24d4486482410435010e0aa8029801e04f4113806b02f604f400783b5044e09e401482df04162bdc91882d10de2086a014c22705fa00643698042802300a410d400f8032003c03b80170092027412e8221044e096c13c809b236a09c459f825d002200ac0078077002e00641108227026a014c05840498056003c03b8011002e0064024839b075a09741108227026a014e13c807d11f501360b181ca80930e6c03b801701610046008825b002e01da008c019044201dc02983f7002200ac007801904ba09e4113808b053a0a1c04d82fd0b720ab42038ecd04e207ac16b820906620f44026815d039e0122029c13d04360044015800f0032088412e8279044e0a74143813526860bf491883db0b72047408d83d9081e08140c480498a0a18a2008c06f00ed003e0248077001e00ac04581d7003200440298b3f04e225bca2482ff05a1014e015813480a34e7411b40118166075c02982870022097400c805100fa16e486b818904b501f60e982c30bca185422682bd0a86063c12d4051802200ac045825d00320a7413c825b043648c4204840f023a0cc410183d907b60bdc02881d30586179430a844d057a150c29e80970a06141c164822f0e32081c16f405180a249d433086630c7e08ba029c1d700322cfc138807d00a6097a03ec01103ae2cfc1388b4702ba023419e87b901660bcc5598101029a194c2f28b11019201f42439449016902ce008802b03ae00640598b3f04e202dc16c80539ec6014a05bcb3f04e22d1c0ae80110056022c12e834f00121dfc48886eb0a72064c12d40b3802202c60158054809302c40248076816301dc387801300562a6404582df20c2080c18d82a5273a086a005c181001502be0ef81db12160d5c76a408583363b8c0d0817502e20d5c0588eb1232205dc01c403783a6517c01b817701e2302c0424017802e004407140a39f42028c2ab40ad82461b3412a909b1f32187c84a40ab8d120d8402c802b0fa61c6c1ce89648147028c2d340a784c63c52046c0a70d8e0232053c20328920b4410f82e881131c6c2ad40818416022a03ecddf030a00e2035d39705bd01a61aa8380802f005c385801280531ee43ee80ba804301a49e54017802600ac00880e3002e007c01081490052066c044806700d6058c485406b8fa6471c17d4021802202ac0718709002e01ac03e80210102073402640818fa6007c0cd81a102ba05bc02b80a7228e1794184863d2509008603582df002202ac071870900fa1f4c02681cd033605748a3863d0116002457e8020809b09e447d8220802f005c7f7801101c6004c38480810cda00940dc87b7052a02ec2c78124802f02ac015801101c6004c38487d30102009403582df0f2e1e44a0a87470c7a386c3f7864907820f0c36494a9002e13fc311804d056d020601582d105be020403540ab804a01ba054c233017501364fb8b0704860134865407d80fa2f3a049cfa705a10246008870d01c50086010802582261f4c0094021841648c40bc8268802700440718013029203040128181011202540104089a8323f0a012c14905f607443f189c0802f02440bb81d08027004400c80e3002e13fc0098795018602ac37f401381860044071801709fe004c01283cb01260b4401580a8804b022400880e3004a019c14a9309056e00640ae86250c7a1fd4055c71f0442089c58182788113005c27f801100260b4401580e31d4e022200bc0170022009415b80e30c5205741e683cf0f2a1c04049c7e10181005e0128011056e188c31e862902ba005ca0c809301c602ac3ca86ff0e960082055c02b004a004415b86230c7a18a40ae801700260b4407183cb01821f84054ceb10113022416f40a583de2c1c15f92308113089c040caf7011501f60dd82828043242c0cd4017804a019c7e78017002621e400880e32832024c00c8e030dfa1fd41fd83c1028e01f47a288eb004101f628d80ed015a242c0ce4021a6de0abc06c82f102523d144088b3d04de293c0d14013804a019c00880e3298a498c27f807d056e188c31e8013163a0f040a340138022009403e82b70056038c00c86bf24c613fc82d94c500ce020400982950e8e19b40108649015e1cf405d873903be4352010c0210026188c314863d02ba2c740cd810d0165020616f84ff0d920af405482cd0d0101f600880e300321afc931802503060492012c0170022038c00c802b156e0094a6286bf01160b7c138806b0416) (ReplayFast.packedGroup 6 0x1cc619899f007a522201cc0030dae000c01f909f1ffe00e40f4801d0f621fdc3638b7b212e01040a2814b04d63da478d8fd120ce069c0258107059e22c2020c0030f621fdc00e86c716f61b4401f8fff007207a411686171c8609bc03980410196122400885331c86427c84b84330ad646b4409918b116a017428790a50dbe3974a5180d9007a397a01fc0031ffe00e40f4822d003a185c04a8fa10f621fdc3688f9b007e390c137807301f239547e88ec300763c6a01fc0030d8e00747d09097012a05140a5807f04d63da478d8fd120ce041c0d382cf04fa4294701904b1b8e422433e90a30ae217e41004039800209640018fff003a185c721805f0f921f1c12986c70da2419c9118813102a22d4410803f212e01cc1d58489133e14cc6f48ec3011e015c72a8039017e03dc84f842d087e15ac28780830dbe08f40808377053e528c5e9403fa6a63e840818143214a427c11e81f906ee0b4c7f28f690366422201dc003007e1b448d6848900f62052016ca230005009e00186030f9a03ac5c882571f9500860018a23046a03aa00ed23b0005004600183af00061b44363802d027a008400e8077002243e43ff803b121a28bc5168af700924bfc1cc92fd0626009c101814b17c900ee010800912d604f2012c18305020092016c03b00061ffc97e812b005900ee0018021003a01dc008803b0da20084004813d12d628b201dc13d004200ec5e280498006008400486c70db62a4402393ca808b000c7cd85d7288216cc02640438db6000a01bc6d1000500a64c48002804b3f642d340219d0e000a00bd0f71e4601ca007c99f00e500366468b9d1991002e67f80c525661aca002c6c700070014001800f0532002c23b866b133a52d410f81fc8007000c005800d044e0884002800f0902005c1018665076e0b4459081d6802f0bf4002800f0562432c04b858d04fd001600c800f001611dc36e8287002e002c0028333020900160028003800609e2002c00b0e3600ac04580170032001436f92630e8e060c04c85b900ee088401b821a800b002c38d8019001e11dc2c582df0056075c00286570406088433d844d00b6179405186e50b1e1e4c38f8aca802f0b7c00b81d7050e2e14015808b002e075c16f8657004a41fc00c82210042086a012cd37001d005e00580190052003c23b871b0b1600f4012929f027e20141468153002e146c2f28a6b0a9a046459482c480530b7c0058025000600ac00c82790442022c113808704b5005e3cb8e9f1819000e00b86bf05be00ac0018081001604ac113400385be0be4005812b002e000c199402786260a2c108924e802f006400b83ad001e002c3fd8a7108ee2e0c0674017875a005c007800b071a057c00581c5001d005e0138017001d009e014870b004d00a600790210016003c02286dc804f1c2436e401788ee002a007c13d002e003c1d6801c802f01dc196834f054a003c008c7fb0525003e00c82210022009c112813d001e07b400480171e6a3dec7a8844d16b60b7a013c13d0692003c00882bb002e447413d8a9900a10046008800f04b5004600b813d0012003c1a4811f1e6a11341a98203076e0b7c043822702d6004200bc02b0116075c00b865705be196c17040178012005c3c085b5069e003c08f81dc8047011c3be4017801e005c08f81dd20fe0b6c01081e7051e0b4436486bf038e0b7c02385d680430fdc19e81d7289202841684017801e176447e802b001e176c008800f03ae09e40158055053a0cf41fb8f51066252bc02794090792057413881910dce1bac0e787230e4a0852007c00b004a005c007835d030e00ac0338021047e09ec0118b9507a6009c63e879706520d3437882030271009e08b82df05a2115497f4023805607dc10782fd03e608fc299934311f606a401181f50d7e1b4c16890bb21960874139402383520d4c15582b102420b5c04f83e71122207a010c13d23d6009c00b8279044e080c10588fb05be07340cd81a102ba47e48a4827103ae0084753401780320882009c1830ab5003e00b8013001e0064005802304ee07bc01482df08e60d24052402983de09dc0058117037a08a2011c009001e002c00980230052009c1124029801e008c11b81d90046004c007802903ae1b4c0218203076e11347be912b179d010e00791eb002500a6029822511360b445e282e48047003c0098075004616dc0218029009251ec9d782d10d7e0b7c32b907f03c501260f88275217e0a8444d82e100d9010e2db800f001614cc0c381d7006e0a8c021827123f23bdc0ae81af07ae012402981f105fa082415690cb1606027c2b4807080a7009c0054049a17e2ef40f84043801647ac101862103e205b403640378016075c38683d5246243249ce81c92686012c138905d298a024a011c00f0026008c10d83d5246e48c4864939d080e102488f92052621008e009800f00460b44172800f0026195c0148aa103e241d40f14029801611cc10d40238016226c32d828f03c61c6c08b846305bd004e007801904f608340fd80130692061c014820f0046075c91881f50d7e2c841684023841e002c386803700460b9201bc20f03f607cc168840716060f641ed872704e6103a014c4610015004e00582f705fa083c4af9358801f00a4007802b047d003e01480130122003a014c02b048608ec1ea923702ba))) (q (ReplayFast.packedGroup 6 0x3cc0cc8e95011628b4a1f89da8007002c0048e2700260ffc006800514b20004010801b0912005c00c801f001e074435980ad00060042007c0170002007c004800b001a006c1d5899f00b6014c508826f01f20542004c00b00260ff41fb83ff000a0004010800d0036267c244844d0032014c00e8603005609641298377049a03dc0648057001e01ac359891b02a241b400a85b302fa156c044870d052e065c0128009149a24ac4ee40158016014c05d81d1030619da007c0130fd60084006801b0912002c002801900020ff43a9829100a60ddc064825914b20eac119815101760ee400740138016000402d801900a6017c1c082591ca640340a8800d0036122438680670002016c00c800b00a6020483686ef018a004a007c0010042006400e814b162600ba000c01b001e15ec2c4800d001601bc1fb806d09120004085896702610006005800500360074007857b0b1200344c9806f07ee158407480d900420eac4cf848900b600640298395005a0ddc4f980010052009c0a5804f007a0054020826e805b003c0b1800d00360eac005805301ee032405a80a88053018c005835d005a00a40d281a71e7500b6005835d1eb63e4482782dd10d1003e005806f07ee01b4010800d0036267c035808d29420864035857d00de03a406c8a1f00da1584005835d003a02b40a28259001e28a400080292092024c30f8f9080530b548f0402780160d747a18fbf25523dfa010c00d0036113400e860300420114004402580562a3a010c091001a006c1d5805b001600840128afd02fd0096010800d003612241d58025133e016c089803d004e072c3c9800517be020a013c00d0036122401083ab004a060c00280828043003400d8489075600940ab8020804b0244111808529150086006801d1326056401080050016006c006843f13a22df4029879501ee015c0ad8091091214cc1d5899f002e00641ae86770e1a156c2c68029162600440a8837d00be1c7c37c82c1032e2dcc003818702fe0ed40128f171e263c64784856b03fd009600c802b0eb206aa003c00d000e009471d803b1d7500960138e1f004a3872013c00d1c6200ec75a40259c3e46ac6ee40079e263bcc0038ee923563c22010c01b02b2003424483ab133e005c02d800b00a600ac0809471007a50c45ef8005003e283c4858137022a054200fc00b003a051412c807f00d1006e024801c802f003400e801f006200dc024848e801b0064006808f012a034406f8c1f0b5e2b3c4c7400d8132002c0068019004201cc00b80d901fe006c008837d02a1006e005800d07fa0934000802100e6005c07a801b0fd60bbc1fb80d907fe1acc01291870066014c1a080ff004e0684a384027803a009c01680a680670b74005835d1c7900b6437918b2312204c88f944f1c0d006e0108073002e001406c80190b4e020c386809c802f0014005802100e6003400c8355002e006a010c00d003a0514005805300f201fc12c83551396389c1c3806d089601d2006c01d0016017c35c8005004201cc0a2800c8043019c02d80190016014c06b8c8d054e009409b401b8afa01aa00ac02b00e630cc3448059133e311c115400f80c201947b2400d84b21802005c019003a013402a801500ba0014016804902824c3401b800f00364c0c0108c8d001a4f8408883ab017644e495f800b0049008600a801d006e01740028021005a012403983ab1e1a563c033401b802a007402e8005004201240168164801f00dc0198037002a007402e80050042003c024802d005600d4137813b003632340ca80728067007400a805d000a0084016804900fa010409d92b9075601ca007c005002a007402e8103009200b401b80330276039c646800f048900ce01b801d00ba040c024802d00660eac12280d700e500d60158037169609ba017c0ad035900b600a8023828a0072010c4b7097200d4074813a802b00dc00e80490086005400e86030012008c6484015803a01440108151003200bc00a806a8043010c0238235000a00b47b2801d0c06014401081a70092018400c802b0072054403c825904d6099400090631ff63c5c0f482cf0096041c038908d00ee08e40044077859e07a4109822f110a08740458cbf20d60c02038c99f07562744472842d164a4252028c01d0092010c002802d0032052c02885a705cd014600e8049029601c40218005005a011c11a8e3f0102016c0288019005614cc042808700ee01ec04d80730dde267c75f8bd9074e09bc150943080e302040218005005a016c028801900e2002c836816300e6267c05e8bd9003e016407c826e808f010c0028c93003a012465d809f008e002204fc01d0c0644ac00440258032169c02d870d0049027602d80c0802316bc95c8f10801b0044006400b8022002a001c0ab0005026e008829a8133063400140978196000a049c167000502460d88002811b260c001408780222e72042c9710005020e093800281032e9c001407d80220e8a03dc011175d01de0088b1e80eb00445344071802233fa037caf9000501b67cd800280d72784001406793d2000a02fc9230005017630c800280b71fdc00140558f8e000a029c7b5000501463d88002809f00440f2404d8f92000a024c617000501060088516807f0ecc001403980061b6c0018039003a185c01587b10fee1b44363826516f6) (q (ReplayFast.packedGroup 2 0x10c01b8009000a003400e80030042006c24485330016014c000826f06f60df407b805702823a540038faf1d3a2dcc1548fc48013016c005805300062d7c010800d00360eac4cf8017021228443cb837901b60742002c0230005000602d800b00a6000c5af800d005600040108017089a03e404b8b2901da) (ReplayFast.packedGroup 0 0x7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42178 : (runProg 6 (evenMask 217) (s42178,get4 s42178 0) p42178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s42178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3305 126),(R Z7530 u28 28),(R u1 Z3 1)⟩,⟨Z859,(R (R Z4972 u48 48) u112 112),Z859,Z859⟩,⟨Z1600,Z5664,Z1600,Z1600⟩,⟨(R Z2212 u171 171),Z6758,(R Z2212 u171 171),(R Z2212 u171 171)⟩⟩,⟨⟨(R u76 Z185 76),Z3524,Z7723,(R u76 Z185 76)⟩,⟨Z1049,Z5274,Z1049,Z1049⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6895 u74 74),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3947 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5397 u48 48) u112 112),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨(R Z2767 u125 125),(R Z7101 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z647,Z4490,Z647,Z647⟩,⟨Z1388,Z5540,Z1388,Z1388⟩,⟨(R u71 Z2018 71),Z6438,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3373,Z7582,(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z5017,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1652,Z5683,Z1652,Z1652⟩,⟨Z2313,Z6800,Z2313,Z2313⟩⟩,⟨⟨(R Z270 u8 8),Z3635,(R Z7759 u28 28),(R Z270 u8 8)⟩,⟨Z1076,Z5315,Z1076,Z1076⟩,⟨Z1777,(R Z5809 u107 107),Z1777,Z1777⟩,⟨(R u116 Z2643 116),Z6939,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z460,Z4236,Z460,Z460⟩,⟨(R u84 Z1226 84),Z5433,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1905,(R Z6142 u74 74),Z1905,Z1905⟩,⟨Z2826,(R Z7145 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4578,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u84 Z1431 84),Z5572,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2068,(R Z6538 u28 28),Z2068,Z2068⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7364,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,Z7636,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5048,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2414,(R Z6842 u28 28),Z2414,Z2414⟩⟩,⟨⟨Z298,Z3689,Z298,Z298⟩,⟨(R Z1123 u94 94),Z5350,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1820,(R (R Z5841 u48 48) u112 112),Z1820,Z1820⟩,⟨(R u116 Z2697 116),(R Z6995 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4344 u48 48) u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6230,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2856 127),Z7189,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4658 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,(R (R Z5601 u48 48) u112 112),Z1484,Z1484⟩,⟨(R u121 Z2115 121),Z6638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7427,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R Z7689 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z5235,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1731,(R Z5753 u107 107),Z1731,Z1731⟩,⟨(R u57 Z2524 57),Z6870,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3757,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5374,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1851,Z5966,Z1851,Z1851⟩,⟨Z2731,(R Z7048 u74 74),Z2731,Z2731⟩⟩,⟨⟨Z611,(R (R Z4443 u48 48) u112 112),Z611,Z611⟩,⟨Z1355,Z5497,Z1355,Z1355⟩,⟨Z1977,Z6366,Z1977,Z1977⟩,⟨(R u116 Z2905 116),Z7242,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u76 Z796 76),Z4933,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1574,(R (R Z5636 u48 48) u112 112),Z1574,Z1574⟩,⟨(R Z2183 u110 110),Z6725,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3246 127),Z7474,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3321,Z7540,(R u1 Z7 1)⟩,⟨Z881,Z4989,Z881,Z881⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5668,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2250,Z6772,Z2250,Z2250⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3547,(R Z7736 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z5283 u107 107),Z1054,Z1054⟩,⟨Z1759,Z5784,Z1759,Z1759⟩,⟨(R u116 Z2602 116),(R Z6900 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4086 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5401 u48 48) u112 112),Z1210,Z1210⟩,⟨Z1879,Z6066,Z1879,Z1879⟩,⟨(R u126 Z2800 126),(R (R Z7118 u28 28) u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z653,Z4504,Z653,Z653⟩,⟨Z1392,Z5549,Z1392,Z1392⟩,⟨(R u71 Z2023 71),Z6474,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z7314,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨Z910,Z5032,Z910,Z910⟩,⟨(R Z1656 u94 94),(R (R Z5688 u48 48) u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6814,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z286,Z3642,Z7770,Z286⟩,⟨Z1088,(R (R Z5320 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1788,(R (R Z5819 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R Z6961 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z493,Z4274,Z493,Z493⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨Z1919,(R Z6158 u74 74),Z1919,Z1919⟩,⟨Z2832,(R Z7154 u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z5582,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2078 u112 112),(R Z6554 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3022 57),Z7383,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R Z7646 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z5196,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1704 65),Z5714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6847 u28 28),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3694,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),(R (R Z5356 u48 48) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1827,(R (R Z5847 u48 48) u112 112),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7002,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u76 Z589 76),Z4379,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1288,Z5471,Z1288,Z1288⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨Z2863,Z7197,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4665 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5612,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2128 121),Z6658,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3114 116),Z7438,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R Z7696 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5249 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1737,(R Z5759 u107 107),Z1737,Z1737⟩,⟨(R u121 Z2541 121),Z6878,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1855,Z5982,Z1855,Z1855⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7072 u28 28) u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨(R (R Z1363 u28 28) u155 155),Z5509,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u7 Z1987 7),Z6386,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R Z7252 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z814 1),Z4942,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1580,Z5648,Z1580,Z1580⟩,⟨Z2191,(R Z6735 u74 74),Z2191,Z2191⟩,⟨(R u127 Z3256 127),(R Z7491 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3328,Z7552,(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z4996,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1637,Z1637⟩,⟨(R (R Z2268 u12 12) u48 48),Z6786,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3606,(R Z7743 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R (R Z5293 u48 48) u112 112),Z1062,Z1062⟩,⟨Z1763,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1763,Z1763⟩,⟨Z2630,Z6913,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z427 65),Z4114,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,Z5408,Z1217,Z1217⟩,⟨Z1895,(R Z6102 u74 74),Z1895,Z1895⟩,⟨(R u126 Z2809 126),(R Z7123 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4530,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1423 76),(R Z5556 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2036,(R Z6494 u28 28),Z2036,Z2036⟩,⟨(R u121 Z2957 121),(R Z7333 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,(R Z7596 u28 28),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5038 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1666 1),Z5693,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,(R Z6829 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z290,Z3649,Z7798,Z290⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5330,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1792,Z5825,Z1792,Z1792⟩,⟨Z2655,Z6975,Z2655,Z2655⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4287 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1245 57),(R (R Z5447 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1923,Z6182,Z1923,Z1923⟩,⟨Z2848,(R Z7160 u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z720 7),(R Z4613 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u76 Z1439 76),(R Z5589 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2082 u112 112),Z6574,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7404,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3443,Z7654,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z5204,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1714,Z5730,Z1714,Z1714⟩,⟨(R (R Z2449 u107 107) u112 112),Z6856,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u71 Z318 71),Z3727,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5361,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1836,Z5855,Z1836,Z1836⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7017,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4413,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5479 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,⟨(R u127 Z2869 127),Z7211,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4679,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1499 u125 125),(R Z5619 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2140,Z6698,Z2140,Z2140⟩,⟨(R u126 Z3200 126),(R Z7448 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3501,Z7706,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1743,(R (R Z5768 u48 48) u112 112),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z6887 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3898,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5385 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1859,Z5998,Z1859,Z1859⟩,⟨Z2749,(R Z7077 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z629,Z4475,Z629,Z629⟩,⟨Z1373,(R Z5523 u107 107),Z1373,Z1373⟩,⟨(R u7 Z1995 7),Z6406,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2923 116),Z7265,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z843 65),Z4949,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1588 127),Z5655,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2197,(R Z6741 u74 74),Z2197,Z2197⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7505,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z899,Z5002,Z899,Z899⟩,⟨Z1641,(R Z5678 u107 107),Z1641,Z1641⟩,⟨(R u76 Z2288 76),Z6794,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨Z265,Z3611,(R Z7750 u28 28),Z265⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨Z1768,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1768,Z1768⟩,⟨(R (R Z2635 u52 52) u179 179),Z6925,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4219 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1222,(R (R Z5424 u48 48) u112 112),Z1222,Z1222⟩,⟨Z1899,(R Z6126 u74 74),Z1899,Z1899⟩,⟨(R u126 Z2816 126),(R (R Z7131 u28 28) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4548,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1427,(R (R Z5566 u48 48) u112 112),Z1427,Z1427⟩,⟨(R (R Z2054 u8 8) u48 48),Z6510,(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7355 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z7612,(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5043,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1689 65),Z5698,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6836,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z294,Z3665,Z7822,Z294⟩,⟨Z1112,Z5338,Z1112,Z1112⟩,⟨(R Z1816 u107 107),Z5835,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,Z6986,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z525 76),Z4330,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1270 121),Z5451,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1931,Z6210,Z1931,Z1931⟩,⟨Z2852,(R Z7166 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4651 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1464,Z5593,Z1464,Z1464⟩,⟨(R u57 Z2095 57),Z6598,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7417,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,Z7668,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5215 u48 48) u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u57 Z2515 57),Z6864,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3752,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5367,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 Z1847 116),Z5869,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7043 u28 28) u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u76 Z597 76),Z4428,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5490 u48 48) u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z1972 u110 110),Z6346,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7223,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),Z4722,(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨Z1558,Z5630,Z1558,Z1558⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6719,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u127 Z3242 127),Z7463,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3517,Z7718,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1041,(R (R Z5261 u48 48) u112 112),Z1041,Z1041⟩,⟨Z1750,(R (R Z5772 u48 48) u112 112),Z1750,Z1750⟩,⟨Z2560,(R (R Z6891 u28 28) u74 74),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z366 71),Z3927,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,Z5392,Z1184,Z1184⟩,⟨(R u116 Z1863 116),Z6014,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2758,(R Z7090 u74 74),Z2758,Z2758⟩⟩,⟨⟨Z637,(R (R Z4486 u48 48) u112 112),Z637,Z637⟩,⟨Z1379,Z5527,Z1379,Z1379⟩,⟨(R u71 Z2010 71),Z6422,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7274,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4959 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1594 127),Z5659,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2207,(R Z6747 u74 74),Z2207,Z2207⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7519,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7532,(R u1 Z4 1)⟩,⟨Z864,Z4977,Z864,Z864⟩,⟨Z1606,(R (R Z5665 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2242,Z6760,Z2242,Z2242⟩⟩,⟨⟨(R u84 Z186 84),Z3525,Z7729,(R u84 Z186 84)⟩,⟨Z1050,Z5275,Z1050,Z1050⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u116 Z2589 116),(R Z6896 u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R Z5398 u48 48) u112 112),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z1874,Z6046,Z1874,Z1874⟩,⟨(R Z2769 u125 125),(R Z7102 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z649,Z4491,Z649,Z649⟩,⟨Z1389,(R (R Z5544 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u71 Z2019 71),Z6446,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7300,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3375,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1653 u94 94),Z5684,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6808 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R Z271 u8 8),Z3637,(R Z7760 u28 28),(R Z271 u8 8)⟩,⟨Z1077,Z5316,Z1077,Z1077⟩,⟨Z1779,(R Z5812 u107 107),Z1779,Z1779⟩,⟨(R u116 Z2644 116),Z6940,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z461 u12 12),Z4239,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5434 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1909,(R Z6146 u74 74),Z1909,Z1909⟩,⟨Z2828,(R Z7146 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z705,Z4581,Z705,Z705⟩,⟨(R u76 Z1432 76),Z5574,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2069,(R Z6542 u28 28),Z2069,Z2069⟩,⟨Z3018,Z7370,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,Z7637,(R u1 Z39 1)⟩,⟨Z958,Z5049,Z958,Z958⟩,⟨(R u65 Z1700 65),(R Z5708 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2422 u48 48) u63 63),(R Z6843 u28 28),(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3690,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),Z5352,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1822,(R (R Z5843 u48 48) u112 112),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u76 Z580 76),Z4361,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1279 121),(R (R Z5466 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6254 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2859 127),(R Z7192 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4659 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,Z5606,Z1485,Z1485⟩,⟨(R u121 Z2117 121),Z6642,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7428,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3473,(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5245,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1732,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1732,Z1732⟩,⟨(R u57 Z2525 57),Z6871,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3818,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5375 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u116 Z1852 116),Z5970,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2735,(R (R Z7058 u28 28) u74 74),Z2735,Z2735⟩⟩,⟨⟨Z615,Z4447,Z615,Z615⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u7 Z1981 7),Z6370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2909 116),Z7244,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u76 Z801 76),Z4935,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1577 u63 63),Z5638,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6727,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u127 Z3247 127),Z7476,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z7546,(R u1 Z9 1)⟩,⟨Z882,Z4992,Z882,Z882⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5669,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2256,Z6773,Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3548,(R Z7740 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z5285 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1760,Z5786,Z1760,Z1760⟩,⟨Z2611,(R Z6907 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4094 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨Z1883,Z6070,Z1883,Z1883⟩,⟨(R u126 Z2803 126),(R Z7120 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z654,Z4506,Z654,Z654⟩,⟨Z1393,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1393,Z1393⟩,⟨Z2024,Z6478,Z2024,Z2024⟩,⟨(R u121 Z2953 121),(R Z7322 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,(R Z7592 u28 28),(R u65 Z27 65)⟩,⟨Z915,Z5034,Z915,Z915⟩,⟨(R Z1658 u94 94),(R (R Z5689 u48 48) u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2332,Z6818,Z2332,Z2332⟩⟩,⟨⟨Z287,Z3644,Z7776,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5323,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1789,(R (R Z5820 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u116 Z2649 116),Z6964,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z512,(R Z4278 u107 107),Z512,Z512⟩,⟨(R u57 Z1239 57),Z5444,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1920,(R Z6166 u74 74),Z1920,Z1920⟩,⟨Z2838,(R Z7157 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z1436 76),Z5584,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2079,(R Z6558 u28 28),Z2079,Z2079⟩,⟨(R u57 Z3032 57),Z7385,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R Z7647 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R (R Z5201 u48 48) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1706,Z5715,Z1706,Z1706⟩,⟨(R Z2427 u63 63),Z6849,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3696,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5357,Z1129,Z1129⟩,⟨Z1829,(R (R Z5848 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u116 Z2703 116),Z7003,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u76 Z590 76),Z4383,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1296,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1296,Z1296⟩,⟨Z1956,Z6306,Z1956,Z1956⟩,⟨(R u127 Z2865 127),Z7201,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4666 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5613,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2131 u107 107),Z6662,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u116 Z3115 116),(R Z7445 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,Z7698,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5250,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1738,Z5762,Z1738,Z1738⟩,⟨(R u121 Z2542 121),(R Z6884 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5379,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u116 Z1856 116),Z5986,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7073 u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z623,Z4470,Z623,Z623⟩,⟨(R (R Z1364 u28 28) u155 155),Z5519,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u7 Z1990 7),Z6390,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2916 116),(R Z7253 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z817 1),Z4946,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1583 127),Z5650,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2193,(R Z6737 u74 74),Z2193,Z2193⟩,⟨(R u127 Z3257 127),Z7494,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,Z7553,(R u1 Z14 1)⟩,⟨(R u84 Z892 84),Z4997,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,(R Z5674 u107 107),Z1638,Z1638⟩,⟨Z2282,Z6787,Z2282,Z2282⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3608,(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R (R Z5294 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1764,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1764,Z1764⟩,⟨Z2632,Z6920,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z428 65),Z4116,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z5410,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1896,(R Z6110 u74 74),Z1896,Z1896⟩,⟨(R u126 Z2812 126),(R (R Z7128 u28 28) u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4531,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1424,(R (R Z5559 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2042,Z6498,Z2042,Z2042⟩,⟨(R u121 Z2961 121),Z7337,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z7598,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R (R Z5039 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1672 1),Z5694,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6832,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z291,Z3651,Z7799,Z291⟩,⟨Z1103,(R (R Z5333 u48 48) u112 112),Z1103,Z1103⟩,⟨(R Z1813 u107 107),Z5826,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,Z6976,Z2656,Z2656⟩⟩,⟨⟨Z519,Z4306,Z519,Z519⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1924,(R Z6194 u28 28),Z1924,Z1924⟩,⟨(R Z2849 u63 63),(R Z7162 u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5590,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7405,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,Z7656,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5205,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1717,(R (R Z5732 u48 48) u112 112),Z1717,Z1717⟩,⟨Z2507,Z6858,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3729,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5363,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1839 u52 52) u164 164),Z5858,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7018,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z4416,(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5481 u48 48) u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1966,Z6326,Z1966,Z1966⟩,⟨Z2874,(R Z7217 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),Z4683,(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨Z1553,(R Z5621 u107 107),Z1553,Z1553⟩,⟨Z2145,Z6706,Z2145,Z2145⟩,⟨(R u126 Z3201 126),Z7454,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3503,Z7712,(R (R Z163 u8 8) u12 12)⟩,⟨Z1024,Z5254,Z1024,Z1024⟩,⟨Z1744,(R (R Z5769 u48 48) u112 112),Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R Z6888 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3899,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5388 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u116 Z1860 116),Z6002,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2751,(R (R Z7085 u28 28) u74 74),Z2751,Z2751⟩⟩,⟨⟨Z631,Z4476,Z631,Z631⟩,⟨Z1375,Z5524,Z1375,Z1375⟩,⟨(R u7 Z1996 7),(R Z6410 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2924,Z7268,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z845 65),Z4950,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1589 127),(R (R Z5656 u48 48) u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2198,(R Z6742 u74 74),Z2198,Z2198⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7512 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7572,(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5007,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1642,(R (R Z5680 u48 48) u112 112),Z1642,Z1642⟩,⟨(R (R Z2289 u107 107) u112 112),Z6795,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩⟩,⟨⟨Z267,Z3613,(R Z7751 u28 28),Z267⟩,⟨Z1073,Z5305,Z1073,Z1073⟩,⟨Z1771,(R Z5802 u107 107),Z1771,Z1771⟩,⟨(R (R Z2637 u52 52) u179 179),Z6926,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨Z446,(R (R Z4225 u48 48) u112 112),Z446,Z446⟩,⟨Z1223,Z5429,Z1223,Z1223⟩,⟨Z1900,(R (R Z6130 u28 28) u74 74),Z1900,Z1900⟩,⟨(R u126 Z2818 126),(R (R Z7132 u28 28) u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4554 u107 107),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5567 u48 48) u112 112),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2055 u8 8) u48 48),Z6514,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z7613,Z35⟩,⟨(R u84 Z947 84),Z5044,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),(R Z6839 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z295,Z3666,Z7823,Z295⟩,⟨Z1114,Z5340,Z1114,Z1114⟩,⟨(R Z1817 u107 107),(R (R Z5838 u48 48) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2665,(R Z6992 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z545 u107 107),(R Z4334 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1271 121),Z5452,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1937,Z6214,Z1937,Z1937⟩,⟨(R u127 Z2853 127),(R Z7178 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4652 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5594,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2097 57),Z6602,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z7418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3469,Z7673,(R Z87 u74 74)⟩,⟨(R u84 Z1007 84),Z5220,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6865,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3753,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5368,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7045 u74 74),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4430,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5491 u48 48) u112 112),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R Z1974 u110 110),Z6350,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7228 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4930 u48 48) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1559,(R (R Z5632 u48 48) u112 112),Z1559,Z1559⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6720,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u127 Z3243 127),Z7468,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3519,Z7719,(R u76 Z182 76)⟩,⟨Z1044,Z5266,Z1044,Z1044⟩,⟨Z1751,Z5774,Z1751,Z1751⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6892 u74 74),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z367 71),Z3931,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,Z5393,Z1191,Z1191⟩,⟨(R u116 Z1864 116),Z6018,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2761,(R (R Z7097 u28 28) u74 74),Z2761,Z2761⟩⟩,⟨⟨Z641,(R (R Z4487 u48 48) u112 112),Z641,Z641⟩,⟨Z1381,Z5528,Z1381,Z1381⟩,⟨(R u71 Z2012 71),Z6426,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z7283,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1595 127),Z5660,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2208,Z6749,Z2208,Z2208⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7524 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,Z7533,(R u1 Z5 1)⟩,⟨Z869,Z4979,Z869,Z869⟩,⟨Z1614,Z5666,Z1614,Z1614⟩,⟨Z2244,Z6761,Z2244,Z2244⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3545,(R Z7734 u28 28),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1051,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1051,Z1051⟩,⟨Z1757,Z5780,Z1757,Z1757⟩,⟨Z2596,(R Z6897 u74 74),Z2596,Z2596⟩⟩,⟨⟨Z387,Z4067,Z387,Z387⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R Z5399 u48 48) u112 112),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z1876,Z6050,Z1876,Z1876⟩,⟨(R Z2770 u125 125),(R Z7106 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z651,Z4492,Z651,Z651⟩,⟨Z1390,Z5547,Z1390,Z1390⟩,⟨(R u71 Z2021 71),(R Z6454 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z7301,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3376,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z5024 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1654 u94 94),Z5685,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6811,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z272,Z3639,(R Z7762 u28 28),Z272⟩,⟨Z1079,Z5317,Z1079,Z1079⟩,⟨Z1782,(R Z5814 u107 107),Z1782,Z1782⟩,⟨(R u116 Z2645 116),(R Z6949 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4243,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1228,(R (R Z5436 u48 48) u112 112),Z1228,Z1228⟩,⟨Z1911,(R Z6150 u74 74),Z1911,Z1911⟩,⟨Z2829,(R Z7152 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z5575,Z1433,Z1433⟩,⟨Z2072,(R Z6546 u28 28),Z2072,Z2072⟩,⟨(R u57 Z3020 57),Z7377,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R Z7644 u28 28),(R u1 Z40 1)⟩,⟨Z969,Z5052,Z969,Z969⟩,⟨(R u65 Z1701 65),(R (R Z5710 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u48 48),(R Z6844 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 Z309 7),Z3691,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),Z5353,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1823,(R (R Z5844 u48 48) u112 112),Z1823,Z1823⟩,⟨(R u116 Z2700 116),(R Z6997 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u76 Z581 76),Z4364,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),Z5467,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1951,Z6274,Z1951,Z1951⟩,⟨(R u127 Z2860 127),Z7195,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4661 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,(R Z5608 u107 107),Z1487,Z1487⟩,⟨(R u121 Z2119 121),Z6650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7434 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3475,(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5247,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1734,(R Z5756 u107 107),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6873,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3823,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5376,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1853,Z5974,Z1853,Z1853⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7059 u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨Z1359,Z5504,Z1359,Z1359⟩,⟨(R u7 Z1984 7),Z6374,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2910 116),(R Z7250 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z808 u112 112),Z4940,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1578 u63 63),Z5639,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6731 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u127 Z3254 127),Z7478,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,Z7547,(R u1 Z11 1)⟩,⟨(R Z885 u20 20),(R Z4993 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5670,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6775,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3550,(R Z7741 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z5290,Z1058,Z1058⟩,⟨Z1761,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1761,Z1761⟩,⟨Z2613,Z6910,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4096 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5404,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1893,Z6074,Z1893,Z1893⟩,⟨(R u126 Z2806 126),(R Z7121 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z657,Z4508,Z657,Z657⟩,⟨Z1421,(R Z5553 u107 107),Z1421,Z1421⟩,⟨Z2030,Z6482,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7325,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5036 u48 48) u112 112),Z917,Z917⟩,⟨Z1659,(R (R Z5690 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2334,Z6822,Z2334,Z2334⟩⟩,⟨⟨Z288,Z3645,Z7777,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5325,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1790,(R (R Z5821 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2651,Z6965,Z2651,Z2651⟩⟩,⟨⟨(R Z514 u12 12),(R Z4279 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5445 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1921,Z6174,Z1921,Z1921⟩,⟨(R Z2846 u63 63),(R Z7158 u74 74),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4599 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5587,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2080 u112 112),(R Z6566 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3033 57),Z7387,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R Z7649 u28 28),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5202,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1712,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1712,Z1712⟩,⟨(R u127 Z2441 127),Z6850,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3725,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5358,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1831,(R (R Z5850 u48 48) u112 112),Z1831,Z1831⟩,⟨(R u116 Z2704 116),Z7010,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u76 Z591 76),Z4399,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5475 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1957,(R Z6310 u28 28),Z1957,Z1957⟩,⟨(R u127 Z2866 127),Z7208,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z758,(R (R Z4667 u48 48) u112 112),Z758,Z758⟩,⟨(R (R Z1497 u94 94) u125 125),Z5615,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2136,Z6674,Z2136,Z2136⟩,⟨(R u116 Z3117 116),(R Z7446 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,Z7699,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5251 u48 48) u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1739,Z5764,Z1739,Z1739⟩,⟨(R u121 Z2544 121),(R Z6885 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5380,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1857,(R Z5990 u28 28),Z1857,Z1857⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7075 u74 74),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z625,Z4473,Z625,Z625⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨(R u7 Z1992 7),Z6398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,(R Z7254 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z819 1),Z4947,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1585,Z5653,Z1585,Z1585⟩,⟨Z2194,(R (R Z6738 u28 28) u74 74),Z2194,Z2194⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7495,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,Z7554,(R u1 Z15 1)⟩,⟨(R u84 Z894 84),Z4999,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1639,(R Z5675 u107 107),Z1639,Z1639⟩,⟨(R u76 Z2283 76),Z6788,(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3609,(R Z7748 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R (R Z5296 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1765,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1765,Z1765⟩,⟨Z2633,(R Z6922 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z430 65),Z4204,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5413,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1897,(R Z6114 u74 74),Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R (R Z7129 u28 28) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4539,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5562,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2052 u8 8) u48 48),Z6502,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u121 Z2962 121),Z7346,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,Z7599,(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R (R Z5040 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1675 1),Z5695,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6833,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z292,Z3661,Z7800,Z292⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨Z1814,Z5830,Z1814,Z1814⟩,⟨Z2657,(R Z6982 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u76 Z520 76),Z4308,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1265 121),Z5449,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1925,Z6198,Z1925,Z1925⟩,⟨(R Z2850 u63 63),(R Z7163 u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4649 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1447,(R (R Z5591 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u57 Z2086 57),Z6582,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z7413 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,Z7661,(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),Z5206,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1718,(R (R Z5734 u48 48) u112 112),Z1718,Z1718⟩,⟨(R u57 Z2509 57),Z6859,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3732,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5364 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1845,Z5860,Z1845,Z1845⟩,⟨(R u116 Z2709 116),Z7019,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z4423,(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨(R Z1336 u94 94),Z5486,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z1969,Z6330,Z1969,Z1969⟩,⟨Z2878,Z7220,Z2878,Z2878⟩⟩,⟨⟨(R (R Z782 u8 8) u48 48),Z4711,(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨Z1554,(R Z5623 u107 107),Z1554,Z1554⟩,⟨Z2151,(R Z6713 u74 74),Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z7455,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3505,Z7713,(R (R Z164 u8 8) u20 20)⟩,⟨Z1032,Z5255,Z1032,Z1032⟩,⟨Z1746,(R (R Z5770 u48 48) u112 112),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z6889 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3911,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R (R Z5390 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u116 Z1861 116),Z6006,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2755,(R Z7088 u74 74),Z2755,Z2755⟩⟩,⟨⟨Z632,(R Z4478 u107 107),Z632,Z632⟩,⟨Z1377,(R (R Z5525 u48 48) u112 112),Z1377,Z1377⟩,⟨(R u7 Z1997 7),Z6414,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2928,Z7272,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z847 65),Z4954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1590,Z5657,Z1590,Z1590⟩,⟨Z2200,(R Z6743 u74 74),Z2200,Z2200⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7515,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7578 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5010,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1649,Z5681,Z1649,Z1649⟩,⟨Z2295,(R Z6796 u28 28),Z2295,Z2295⟩⟩,⟨⟨(R Z268 u8 8),Z3632,(R Z7753 u28 28),(R Z268 u8 8)⟩,⟨Z1074,Z5308,Z1074,Z1074⟩,⟨Z1773,(R Z5803 u107 107),Z1773,Z1773⟩,⟨(R u116 Z2640 116),(R Z6936 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z457,(R (R Z4227 u48 48) u112 112),Z457,Z457⟩,⟨Z1224,Z5431,Z1224,Z1224⟩,⟨Z1902,(R Z6134 u74 74),Z1902,Z1902⟩,⟨Z2821,(R Z7139 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4562 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1429 84),(R (R Z5568 u48 48) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2057,Z6518,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,Z7614,(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z5045,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1694 65),Z5702,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,(R Z6840 u28 28),Z2401,Z2401⟩⟩,⟨⟨Z296,Z3668,Z296,Z296⟩,⟨Z1118,Z5341,Z1118,Z1118⟩,⟨Z1818,(R (R Z5839 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u116 Z2695 116),(R Z6993 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4335 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1274 121),(R (R Z5457 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6218,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2854,Z7181,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4654 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5595,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2099 57),Z6614,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z7420,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7675,Z88⟩,⟨(R u84 Z1008 84),Z5223,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1726,Z5748,Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z6866,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3754,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5369,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1849,(R Z5958 u74 74),Z1849,Z1849⟩,⟨(R u116 Z2713 116),(R Z7046 u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z599,Z4440,Z599,Z599⟩,⟨Z1341,(R (R Z5492 u48 48) u112 112),Z1341,Z1341⟩,⟨(R Z1975 u110 110),Z6358,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7232,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z790 76),Z4931,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1564,(R (R Z5634 u48 48) u112 112),Z1564,Z1564⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6721 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u127 Z3244 127),Z7469,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3521,Z7720,(R u84 Z183 84)⟩,⟨Z1046,(R (R Z5270 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1752,Z5775,Z1752,Z1752⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6893 u74 74),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z368 71),Z3935,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,Z5394,Z1197,Z1197⟩,⟨Z1866,Z6026,Z1866,Z1866⟩,⟨Z2764,(R Z7099 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z644,(R (R Z4488 u48 48) u112 112),Z644,Z644⟩,⟨Z1384,Z5529,Z1384,Z1384⟩,⟨(R u71 Z2013 71),Z6430,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4962,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1597 127),Z5661,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2209,(R Z6754 u28 28),Z2209,Z2209⟩,⟨(R u126 Z3301 126),(R Z7525 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7535,(R u1 Z6 1)⟩,⟨Z873,(R (R Z4984 u48 48) u112 112),Z873,Z873⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5667,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2245,(R Z6769 u28 28),Z2245,Z2245⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3546,(R Z7735 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z5279 u107 107),Z1053,Z1053⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨(R u116 Z2598 116),(R Z6898 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4072,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R (R Z5400 u48 48) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1877,(R Z6062 u28 28),Z1877,Z1877⟩,⟨(R Z2771 u125 125),(R Z7112 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z652,Z4494,Z652,Z652⟩,⟨Z1391,Z5548,Z1391,Z1391⟩,⟨(R u71 Z2022 71),Z6458,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z7313,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3378,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨Z909,(R Z5027 u107 107),Z909,Z909⟩,⟨(R Z1655 u94 94),(R (R Z5687 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6812,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z284,Z3641,(R Z7765 u28 28),Z284⟩,⟨Z1082,Z5319,Z1082,Z1082⟩,⟨Z1787,(R (R Z5817 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u116 Z2646 116),Z6953,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z464 u12 12),Z4248,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1232,Z5441,Z1232,Z1232⟩,⟨Z1914,(R Z6154 u74 74),Z1914,Z1914⟩,⟨Z2831,(R Z7153 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z710 7),(R Z4590 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5579,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2077 u112 112),(R Z6550 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3021 57),Z7378,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3425,(R Z7645 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5054,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1703 65),Z5713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6845 u28 28),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z312 7),Z3692,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1127 u94 94),Z5355,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1825,(R (R Z5845 u48 48) u112 112),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7000 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u76 Z582 76),Z4372,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1282,Z5469,Z1282,Z1282⟩,⟨Z1953,Z6294,Z1953,Z1953⟩,⟨(R u127 Z2862 127),Z7196,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4662 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1490,(R (R Z5610 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u121 Z2126 121),Z6654,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),Z7437,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R Z7692 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z5248,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1735,(R Z5757 u107 107),Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z6874,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u116 Z1854 116),Z5978,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7062 u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z620,Z4462,Z620,Z620⟩,⟨Z1361,Z5506,Z1361,Z1361⟩,⟨(R u7 Z1986 7),Z6382,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2911 116),(R Z7251 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z811,Z4941,Z811,Z811⟩,⟨(R Z1579 u63 63),Z5641,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6733 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u127 Z3255 127),Z7479,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z7548,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z4995 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5672 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6783 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3551,(R Z7742 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z5292 u48 48) u112 112),Z1060,Z1060⟩,⟨Z1762,(R Z5794 u107 107),Z1762,Z1762⟩,⟨Z2629,Z6911,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z424 65),Z4098,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5406,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1894,Z6086,Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z7122 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z663,(R (R Z4528 u48 48) u112 112),Z663,Z663⟩,⟨(R u84 Z1422 84),(R Z5555 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2033,Z6490,Z2033,Z2033⟩,⟨(R u121 Z2956 121),Z7326,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5037 u48 48) u112 112),Z935,Z935⟩,⟨(R u1 Z1663 1),(R (R Z5691 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6823,Z2336,Z2336⟩⟩,⟨⟨Z289,Z3647,Z7782,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5328,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1791,Z5823,Z1791,Z1791⟩,⟨Z2652,(R Z6972 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4286 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1244 57),Z5446,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1922,Z6178,Z1922,Z1922⟩,⟨(R Z2847 u63 63),(R Z7159 u74 74),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1438 84),Z5588,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2081 u112 112),Z6570,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3034 57),(R Z7401 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,(R Z7651 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z5203,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1713,(R Z5723 u107 107),Z1713,Z1713⟩,⟨(R u127 Z2443 127),Z6852,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3726,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1135 7),Z5360,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7016,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u76 Z592 76),Z4408,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5476 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1960,Z6318,Z1960,Z1960⟩,⟨(R u127 Z2868 127),Z7209,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z761,(R (R Z4668 u48 48) u112 112),Z761,Z761⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5618 u48 48) u107 107) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2138,Z6690,Z2138,Z2138⟩,⟨Z3120,(R Z7447 u28 28),Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z7701,Z141⟩,⟨(R u84 Z1017 84),Z5252,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1740,Z5766,Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z6886 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3868,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u116 Z1858 116),Z5994,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2748,(R Z7076 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z628,Z4474,Z628,Z628⟩,⟨Z1372,Z5522,Z1372,Z1372⟩,⟨(R u7 Z1993 7),Z6402,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2921 116),Z7259,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z823 1),Z4948,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1586 127),(R Z5654 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2196,(R Z6740 u74 74),Z2196,Z2196⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7502 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,Z7556,(R u1 Z16 1)⟩,⟨Z897,Z5000,Z897,Z897⟩,⟨Z1640,(R Z5677 u107 107),Z1640,Z1640⟩,⟨(R u76 Z2284 76),Z6789,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z247,Z3610,(R Z7749 u28 28),Z247⟩,⟨Z1070,Z5301,Z1070,Z1070⟩,⟨Z1766,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1766,Z1766⟩,⟨(R (R Z2634 u52 52) u179 179),Z6923,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5415,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1898,(R Z6118 u74 74),Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R (R Z7130 u28 28) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z680,Z4543,Z680,Z680⟩,⟨(R u76 Z1426 76),Z5564,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2053 u8 8),Z6506,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2963 121),Z7347,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z7605,(R u65 Z33 65)⟩,⟨Z943,Z5042,Z943,Z943⟩,⟨(R Z1680 u161 161),Z5696,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6835,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z293,Z3663,Z7808,Z293⟩,⟨Z1108,Z5336,Z1108,Z1108⟩,⟨(R Z1815 u107 107),Z5833,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z6985,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z522 76),Z4321,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1268 121),Z5450,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1928,Z6206,Z1928,Z1928⟩,⟨(R Z2851 u63 63),(R Z7164 u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4650 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,Z5592,Z1461,Z1461⟩,⟨(R u57 Z2089 57),Z6586,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7416,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3447,Z7667,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5210,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1720,(R (R Z5736 u48 48) u112 112),Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z6863,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3750,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5366 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1846,Z5864,Z1846,Z1846⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7023,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4427,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5488 u48 48) u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z1971 u110 110),Z6334,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2888,Z7221,Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),Z4716,(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨Z1555,(R (R Z5625 u48 48) u112 112),Z1555,Z1555⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6717,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7461,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3506,Z7714,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1038,Z5256,Z1038,Z1038⟩,⟨Z1749,(R (R Z5771 u48 48) u112 112),Z1749,Z1749⟩,⟨Z2556,(R Z6890 u74 74),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z365 71),Z3915,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨Z1862,Z6010,Z1862,Z1862⟩,⟨Z2757,(R Z7089 u74 74),Z2757,Z2757⟩⟩,⟨⟨Z635,(R (R Z4485 u48 48) u112 112),Z635,Z635⟩,⟨Z1378,Z5526,Z1378,Z1378⟩,⟨(R u71 Z2007 71),Z6418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7273,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1592 127),Z5658,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2204,(R Z6744 u74 74),Z2204,Z2204⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7516,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7581,(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R Z5014 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1651,Z5682,Z1651,Z1651⟩,⟨Z2310,Z6799,Z2310,Z2310⟩⟩,⟨⟨(R Z269 u8 8),Z3633,(R Z7754 u28 28),(R Z269 u8 8)⟩,⟨Z1075,Z5310,Z1075,Z1075⟩,⟨Z1776,(R Z5805 u107 107),Z1776,Z1776⟩,⟨(R u116 Z2642 116),Z6937,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨(R u84 Z1225 84),Z5432,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1903,(R Z6138 u74 74),Z1903,Z1903⟩,⟨Z2825,(R Z7140 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z4564 u48 48) u112 112),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u76 Z1430 76),(R (R Z5570 u48 48) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2059,(R Z6534 u28 28),Z2059,Z2059⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7359 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,(R Z7633 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z5047,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1695 65),Z5703,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2412,(R Z6841 u28 28),Z2412,Z2412⟩⟩,⟨⟨Z297,Z3670,Z297,Z297⟩,⟨Z1121,(R (R Z5345 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1819,(R (R Z5840 u48 48) u112 112),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6994 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4342 u48 48) u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6222,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2855,Z7182,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4655 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5596,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2100 57),Z6626,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7424 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,Z7677,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5233,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1729,Z5750,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6869,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3756,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5371,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u116 Z1850 116),Z5962,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2719,(R Z7047 u74 74),Z2719,Z2719⟩⟩,⟨⟨Z609,(R (R Z4442 u48 48) u112 112),Z609,Z609⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨(R Z1976 u110 110),(R Z6362 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7241,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z795 76),Z4932,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1565,(R (R Z5635 u48 48) u112 112),Z1565,Z1565⟩,⟨Z2164,Z6724,Z2164,Z2164⟩,⟨(R u127 Z3245 127),Z7470,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3522,Z7722,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1047,Z5273,Z1047,Z1047⟩,⟨Z1753,Z5776,Z1753,Z1753⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6894 u74 74),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3939 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5395,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z1871,(R Z6030 u74 74),Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R Z7100 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z646,Z4489,Z646,Z646⟩,⟨Z1386,Z5530,Z1386,Z1386⟩,⟨(R u71 Z2016 71),Z6434,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z7297 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z856 65),Z4964,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1598 127),(R Z5663 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2210 u171 171),Z6757,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R u126 Z3303 126),(R Z7526 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42178 ok42178)
