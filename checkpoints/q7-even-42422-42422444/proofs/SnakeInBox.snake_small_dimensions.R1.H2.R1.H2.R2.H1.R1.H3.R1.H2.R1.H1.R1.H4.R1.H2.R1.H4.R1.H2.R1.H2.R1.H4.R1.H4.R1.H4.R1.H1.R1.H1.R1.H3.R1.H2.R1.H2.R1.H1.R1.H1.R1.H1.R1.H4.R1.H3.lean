import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s20418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116992774689718326) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 6493920521460625080328) (lf 12282355879) (lf 12282355879)) (node (lf 114912791199888) (lf 1071957878195994672) (lf 114912791199888) (lf 114912791199888)) (lf 3195205)) (node (node (lf 221195) (lf 9150539922645040398388) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 101164197330952) (lf 1450033) (lf 1450033)) (lf 1843297) (lf 117656804573195)) (node (node (lf 84672462880915) (lf 12885426234) (lf 84672462880915) (lf 84672462880915)) (node (lf 69823350956063) (lf 7010456383720266088468) (lf 69823350956063) (lf 69823350956063)) (lf 2089209) (lf 1116998268757737479)) (node (node (lf 103914386186381) (lf 1144050653250650184) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 7674728322658879438870) (lf 963883583311200390) (lf 963883583311200390)) (lf 3326223) (lf 819740897981153308))) (node (node (node (lf 1597573) (lf 14362706006) (lf 1597573) (lf 1597573)) (node (lf 15637880997) (lf 828744803935240200) (lf 15637880997) (lf 15637880997)) (node (lf 1761367) (lf 1044943977549987910) (lf 1761367) (lf 1761367)) (lf 3342673)) (node (node (lf 7526974222789667537028) (lf 136351522422836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 8560226073697495678984) (lf 1482805) (lf 1482805)) (lf 61029942616103) (lf 1035913685262712860)) (node (node (lf 954862087049461892) (lf 1117015860944044090) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028256) (lf 828753600833699860) (lf 175926223028256) (lf 175926223028256)) (lf 2039993) (lf 1117009264881107028)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (node (lf 12101532526851584983048) (lf 101166881308704) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3391773) (lf 8043645193033766928412))) (node (node (node (lf 2483134469) (lf 7084369478396991160372) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 792708304429383688) (lf 94569476931722) (lf 94569476931722)) (node (lf 16644833492) (lf 936857580453101638) (lf 16644833492) (lf 16644833492)) (lf 3318163)) (node (node (lf 1302663) (lf 9150449851752004452406) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 7674512144379207122956) (lf 105015777091735) (lf 105015777091735)) (lf 8121032777) (lf 1409163)) (node (node (lf 1543675913) (lf 9371900858127027437632) (lf 1543675913) (lf 1543675913)) (node (lf 5033746499) (lf 936830092662407188) (lf 5033746499) (lf 5033746499)) (lf 17249067233) (lf 15033491552)) (node (node (lf 87046201075363972919820304) (lf 1117018066544164954) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912724033677) (lf 1044943972181000224) (lf 114912724033677) (lf 114912724033677)) (lf 3260711) (lf 1026937273742688284))) (node (node (node (lf 73735) (lf 7822284277342989189172) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 7305658325498614562824) (lf 7449485359) (lf 7449485359)) (lf 15101304989) (lf 3408249)) (node (node (lf 5436088337) (lf 9150566945342316298294) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 891813890684928012) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1144045712428351662) (lf 954863182198259723)) (node (node (lf 711654513434574986) (lf 136352327729216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 828752501456273430) (lf 125908377182341) (lf 125908377182341)) (lf 3383707) (lf 112161730035740)) (node (node (lf 15369281699) (lf 139654620758136) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 891813892429758502) (lf 7449862223) (lf 7449862223)) (lf 3522871) (lf 123155772080156)))) (node (node (node (node (lf 548869) (lf 1409082) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 7305577260705321746440) (lf 12416508069) (lf 12416508069)) (node (lf 5839167571) (lf 7674737344151785357360) (lf 5839167571) (lf 5839167571)) (lf 3227975)) (node (node (lf 1269899) (lf 117659824472116) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 855758702299824136) (lf 106114751783085) (lf 106114751783085)) (lf 193520556703776) (lf 139647037456395)) (node (node (lf 5704491029) (lf 136347495497786) (lf 5704491029) (lf 5704491029)) (node (lf 96114251522628260181950494) (lf 738671705165398036) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2089191) (lf 123154362794056)) (node (node (lf 990895282651873428) (lf 14631403610) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486466157489704943750) (lf 891795195900248086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3277079) (lf 8264961085922410414108))) (node (node (node (lf 1204363) (lf 125359359361120) (lf 1204363) (lf 1204363)) (node (lf 15637815433) (lf 7674521149379438624776) (lf 15637815433) (lf 15637815433)) (node (lf 1540278906820018198) (lf 1044949475108126800) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3473749)) (node (node (lf 647185) (lf 100060390441014) (lf 647185) (lf 647185)) (node (lf 169328347742228) (lf 5534689831825006821388) (lf 169328347742228) (lf 169328347742228)) (lf 16040927463) (lf 98967589650443)) (node (node (lf 5838659603) (lf 15435874362) (lf 5838659603) (lf 5838659603)) (node (lf 106115691421873) (lf 855785094202769428) (lf 106115691421873) (lf 106115691421873)) (lf 2105565) (lf 125358688002134)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (node (lf 12175256455500754599946) (lf 107764488110112) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3178785) (lf 9150449837458353291292))) (node (node (node (lf 4630814725) (lf 8264961099116549947444) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 891787497707929608) (lf 103915460059277) (lf 103915460059277)) (node (lf 1558297154224275482) (lf 8560226109981379395658) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440993)) (node (node (lf 1695903) (lf 13691699254) (lf 1695903) (lf 1695903)) (node (lf 12416639127) (lf 675616912067182604) (lf 12416639127) (lf 12416639127)) (lf 16712016103) (lf 112162266054667)) (node (node (lf 153933775552520) (lf 8265123235300205346880) (lf 153933775552520) (lf 153933775552520)) (node (lf 13356277955) (lf 693636808134836246) (lf 13356277955) (lf 13356277955)) (lf 17248821441) (lf 126459139121254)) (node (node (lf 2886000675) (lf 1035953273654001760) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 1071984262045827104) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195179) (lf 9371900838335818137628))) (node (node (node (lf 1122439) (lf 9150449850652492824628) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 7231889363602151653384) (lf 7449468967) (lf 7449468967)) (lf 53332690034775) (lf 3506553)) (node (node (lf 14026940557) (lf 15302311990) (lf 14026940557) (lf 14026940557)) (node (lf 12953559221) (lf 6051207677487115059220) (lf 12953559221) (lf 12953559221)) (lf 7449944145) (lf 1116992772206690358)) (node (node (lf 1286173) (lf 1671240) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 7305676347593705472022) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3326217) (lf 1116987276057837596)) (node (node (lf 15369347237) (lf 630578716770140168) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 1044936279760633894) (lf 13893198023) (lf 13893198023)) (lf 3506491) (lf 1144039660147687452)))) (node (node (node (node (lf 286739) (lf 15302230088) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 8559955857719852957704) (lf 11879637129) (lf 11879637129)) (node (lf 186922681647124) (lf 1044939579503476798) (lf 186922681647124) (lf 186922681647124)) (lf 3457353)) (node (node (lf 9887580933094851559428) (lf 9371927873127721943092) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 882780300064096264) (lf 12953460881) (lf 12953460881)) (lf 128108474179749) (lf 819740903148535836)) (node (node (lf 117108525670547) (lf 14227767354) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287656622) (lf 855765297221861396) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1892535) (lf 117661435486294)) (node (node (lf 1302559) (lf 1867980) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 101165404782618) (lf 57729796874311) (lf 57729796874311)) (lf 3522841) (lf 85766739279900))) (node (node (node (lf 1597603) (lf 139653278957694) (lf 1597603) (lf 1597603)) (node (lf 1044931881714614408) (lf 693629111553441800) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1761431) (lf 8781695118660283990078) (lf 1761431) (lf 1761431)) (lf 3408215)) (node (node (lf 81605370723245044590002182) (lf 125356539854902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103366442524836) (lf 6124985642184786214924) (lf 103366442524836) (lf 103366442524836)) (lf 16040911047) (lf 13691617415)) (node (node (lf 84023517546408279781031942) (lf 12885491776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197695665) (lf 101165002637332) (lf 141300197695665) (lf 141300197695665)) (lf 2089087) (lf 1144031961552699403)) (node (node (lf 2214830097) (lf 9371954913417183887446) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 127555697704992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178789) (lf 981870486714122268))) (node (node (node (lf 13221568645) (lf 98960878813236) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 1044909887320227848) (lf 792728653582860428) (lf 792728653582860428)) (lf 14765744282) (lf 3309929)) (node (node (lf 1140957193) (lf 9371900852629469298742) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 7010456379322219577356) (lf 12416639157) (lf 12416639157)) (lf 8523735143) (lf 981883680853491723)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734143692867) (lf 792716001010778134) (lf 46734143692867) (lf 46734143692867)) (lf 3227907) (lf 15435874315)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 8781505953182282924068) (lf 5436465223) (lf 5436465223)) (lf 3244337) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 1116991671688036404) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 7305703361494888349704) (lf 12819243183) (lf 12819243183)) (lf 52232909938767) (lf 3416479)) (node (node (lf 936845489248239752) (lf 136351656640566) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685058205) (lf 7010438369321756573716) (lf 12685058205) (lf 12685058205)) (lf 860209) (lf 117653516009483)) (node (node (lf 18143888187405) (lf 14630469704) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 855785094336987158) (lf 56630151028807) (lf 56630151028807)) (lf 3260685) (lf 810733699665920028)) (node (node (lf 125905692565637) (lf 7305541231908302716936) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465225) (lf 7674728331454972461094) (lf 5436465225) (lf 5436465225)) (lf 3309887) (lf 954862088592457780)))) (node (node (node (node (lf 1106053) (lf 123158993928288) (lf 1106053) (lf 1106053)) (node (lf 15637733513) (lf 6051207670890045292552) (lf 15637733513) (lf 15637733513)) (node (lf 14832804037) (lf 1044942878038360132) (lf 14832804037) (lf 14832804037)) (lf 3342667)) (node (node (lf 112711552868493) (lf 1035953270701211700) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187619) (lf 891787499318853640) (lf 3557187619) (lf 3557187619)) (lf 15369535652) (lf 954848888546885643)) (node (node (lf 117110136283269) (lf 125358687567930) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019320927797406) (lf 81370168950804) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 25233924200) (lf 981901276059746388)) (node (node (lf 6375612447) (lf 8043744303011894837332) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 101166075904032) (lf 44535120437257) (lf 44535120437257)) (lf 3277083) (lf 10469457948))) (node (node (node (lf 1409359877) (lf 16644407416) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 693629115714191368) (lf 1400875) (lf 1400875)) (node (lf 16711950549) (lf 936856480941473860) (lf 16711950549) (lf 16711950549)) (lf 3440987)) (node (node (lf 1433745) (lf 7822284278442500816950) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 7010429357724455305228) (lf 30239992635415) (lf 30239992635415)) (lf 1908841) (lf 123156845821963)) (node (node (lf 963870385950048390) (lf 8043735284817523802176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620096901296) (lf 7305793440084505690132) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 210015244501054) (lf 1117012563415990362)) (node (node (lf 53330676293661) (lf 1026943874973302874) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082885) (lf 936856480001851424) (lf 114912724082885) (lf 114912724082885)) (lf 3309861) (lf 1035940074951065628))) (node (node (node (lf 13221666949) (lf 12080070708) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 738665111987978248) (lf 1433647) (lf 1433647)) (lf 14832853197) (lf 3359091)) (node (node (lf 2214731785) (lf 9371909859828724056118) (lf 2214731785) (lf 2214731785)) (node (lf 16711622837) (lf 828753600296828940) (lf 16711622837) (lf 16711622837)) (lf 139654017630382) (lf 1116991671687872523)) (node (node (lf 85232590957989897410068490) (lf 15302393920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 891795194289324054) (lf 117111747289283) (lf 117111747289283)) (lf 3350935) (lf 17046757502)) (node (node (lf 160532187619362) (lf 16644866168) (lf 160532187619362) (lf 160532187619362)) (node (lf 6375989323) (lf 828755801064947750) (lf 6375989323) (lf 6375989323)) (lf 3506485) (lf 8486484144393913319452))) (node (node (node (lf 9731907717) (lf 8265096207105371308084) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 882806691161735176) (lf 16040452267) (lf 16040452267)) (lf 105784551419033653416149022) (lf 3441023)) (node (node (lf 1812127763) (lf 954868679756480570) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 675621314274443284) (lf 35738356244535) (lf 35738356244535)) (lf 811091) (lf 105562176553024)) (node (node (lf 1279038238836817932) (lf 136354743648328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 101165136855062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3211535) (lf 8486313007608072929308)) (node (node (lf 10847144907794593103878) (lf 666607513789169672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573325) (lf 882806693846089776) (lf 123709085573325) (lf 123709085573325)) (lf 3506497) (lf 112162401255478))))) (node (node (node (node (node (lf 90117) (lf 11543314490) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 828743704423596040) (lf 15503646887) (lf 15503646887)) (node (lf 1008921229322190992) (lf 8781505959779352690736) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227973)) (node (node (lf 352267) (lf 9371900851529957670964) (lf 352267) (lf 352267)) (node (lf 4362477615) (lf 1044936277747367944) (lf 4362477615) (lf 4362477615)) (lf 53332689952801) (lf 126452897726475)) (node (node (lf 1220629) (lf 1116998268757737530) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 7305604288900155785236) (lf 69823216705591) (lf 69823216705591)) (lf 2040039) (lf 1116998269764829248)) (node (node (lf 103914386137229) (lf 14228750420) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 882787996645490710) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3277077) (lf 7084369465202851627036))) (node (node (node (lf 1204359) (lf 1008926174841929818) (lf 1204359) (lf 1204359)) (node (lf 15637717129) (lf 7231799291609604079624) (lf 15637717129) (lf 15637717129)) (node (lf 52232641470535) (lf 1071965575314260038) (lf 52232641470535) (lf 52232641470535)) (lf 3375445)) (node (node (lf 7527046280383705464964) (lf 139650057355316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347856932) (lf 8781587002582412951560) (lf 169328347856932) (lf 169328347856932)) (lf 57731273252903) (lf 10469212171)) (node (node (lf 7822230220957683957892) (lf 1144037459110920250) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1441187619047604256) (lf 7674593213570546450452) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17249018089) (lf 1117009263874179083)) (node (node (lf 6375596055) (lf 15302557780) (lf 6375596055) (lf 6375596055)) (node (lf 12101532530700077006856) (lf 855780690384781344) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3440925) (lf 8265006121918684200988))) (node (node (node (lf 4630618117) (lf 918834391621746740) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 101164196823048) (lf 95668988559498) (lf 95668988559498)) (node (lf 1794139) (lf 8560226107782356140102) (lf 1794139) (lf 1794139)) (lf 3342687)) (node (node (lf 1433735) (lf 12214403126) (lf 1433735) (lf 1433735)) (node (lf 12819308727) (lf 666609716973174796) (lf 12819308727) (lf 12819308727)) (lf 1621361843598311496) (lf 136350985551883)) (node (node (lf 2214780937) (lf 8043744292016778559552) (lf 2214780937) (lf 2214780937)) (node (lf 5570617411) (lf 8560226080294565445652) (lf 5570617411) (lf 5570617411)) (lf 17249067201) (lf 15033171979)) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 114355518177312) (lf 121509793800333) (lf 121509793800333)) (lf 3309863) (lf 8486457122796149047324))) (node (node (node (lf 188423) (lf 8043645206227906461748) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 7674593206973476683784) (lf 3154468903) (lf 3154468903)) (lf 14832804045) (lf 3424633)) (node (node (lf 5436219409) (lf 1026943872557383734) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 936849886958714892) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 909417) (lf 963870381587218443)) (node (node (lf 8043492070650799079562) (lf 139650862661696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276964839618) (lf 828753600967917590) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 3178761) (lf 954857689472204828)) (node (node (lf 125905692565667) (lf 5460866824533992112136) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 909828290939273254) (lf 14027448523) (lf 14027448523)) (lf 3359035) (lf 9371954881531346681884)))) (node (node (node (node (lf 155659) (lf 125357211877440) (lf 155659) (lf 155659)) (node (lf 11208532105) (lf 7453151213295266594824) (lf 11208532105) (lf 11208532105)) (node (lf 6107603027) (lf 882809992917844030) (lf 6107603027) (lf 6107603027)) (lf 3260743)) (node (node (lf 1400971) (lf 1026940573888233524) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 8560145008904202862600) (lf 12953460911) (lf 12953460911)) (lf 15101305041) (lf 94568469200907)) (node (node (lf 5704687637) (lf 139646433034298) (lf 5704687637) (lf 5704687637)) (node (lf 106115691372703) (lf 747678904554356756) (lf 106115691372703) (lf 106115691372703)) (lf 2089175) (lf 15301926984)) (node (node (lf 990895282651873420) (lf 1117012568046501978) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453701) (lf 8560181045397803286550) (lf 44535120453701) (lf 44535120453701)) (lf 3293463) (lf 100066027552796))) (node (node (node (lf 1597579) (lf 15033794656) (lf 1597579) (lf 1597579)) (node (lf 15637880969) (lf 675614717204676616) (lf 15637880969) (lf 15637880969)) (node (lf 1540282755446259734) (lf 1071971072872398928) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3490133)) (node (node (lf 385035) (lf 954863182198292534) (lf 385035) (lf 385035)) (node (lf 103916265447589) (lf 5682263784414951669772) (lf 103916265447589) (lf 103916265447589)) (lf 131407277777095) (lf 100067101294603)) (node (node (lf 3691241495) (lf 16643981370) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389105) (lf 882806691967041556) (lf 106115691389105) (lf 106115691389105)) (lf 2105533) (lf 1035945571099918422)) (node (node (lf 12819095703) (lf 8265123247394833252438) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 108863999754272) (lf 120410416455883) (lf 120410416455883)) (lf 3211553) (lf 9371810766343270563868))) (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 909801896485847048) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558297154224209946) (lf 1044949469739335760) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490145)) (node (node (lf 1695919) (lf 8043735279319965663286) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 828744804203675660) (lf 105015642742935) (lf 105015642742935)) (lf 16712016101) (lf 954862086109429812)) (node (node (lf 153933775536136) (lf 1026940574693539904) (lf 153933775536136) (lf 153933775536136)) (node (lf 13624713411) (lf 7231817313704694988822) (lf 13624713411) (lf 13624713411)) (lf 1157564758855778496) (lf 126459139154022)) (node (node (lf 6644097059) (lf 15302656096) (lf 6644097059) (lf 6644097059)) (node (lf 990906280989720716) (lf 828753601907441700) (lf 990906280989720716) (lf 990906280989720716)) (lf 3309867) (lf 8043744272225569259548))) (node (node (node (lf 1237127) (lf 9371810779537410097204) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 7305676339897124077576) (lf 7449600047) (lf 7449600047)) (lf 53332690034767) (lf 3539321)) (node (node (lf 11879456905) (lf 1144039661892517942) (lf 11879456905) (lf 11879456905)) (node (lf 12953559213) (lf 6124994653782087483412) (lf 12953559213) (lf 12953559213)) (lf 7449944113) (lf 4832313355)) (node (node (lf 18143888236565) (lf 136353133035592) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839556) (lf 828759098526138390) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3178765) (lf 6715425576528734748700)) (node (node (lf 12148056197) (lf 6272523563778688778248) (lf 12148056197) (lf 12148056197)) (node (lf 16040714443) (lf 1071957877524906022) (lf 16040714443) (lf 16040714443)) (lf 3522875) (lf 9150620974244193681436)))) (node (node (node (node (lf 548883) (lf 1409096) (lf 548883) (lf 548883)) (node (lf 15637815463) (lf 8781316786604770230280) (lf 15637815463) (lf 15637815463)) (node (lf 1531270608053633044) (lf 1071961177267748926) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162443)) (node (node (lf 9887580933094851559428) (lf 1026943872423166004) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 864788446912544912) (lf 8560172030501967134728) (lf 864788446912544912) (lf 864788446912544912)) (lf 15571132612) (lf 112160655245323)) (node (node (lf 117110136283283) (lf 1117009263874179130) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287656606) (lf 882786895388737556) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1761463) (lf 117661435084811)) (node (node (lf 2214846491) (lf 15436709990) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 855768595756744730) (lf 44535120453641) (lf 44535120453641)) (lf 3162395) (lf 954848888547131420))) (node (node (node (lf 7158066364012550996100) (lf 15436447846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279761125512) (lf 828747002958528520) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15101255893) (lf 7674737355146901635140) (lf 15101255893) (lf 15101255893)) (lf 3424599)) (node (node (lf 1187979) (lf 12214288438) (lf 1187979) (lf 1187979)) (node (lf 101167217803412) (lf 6272559594774731063308) (lf 101167217803412) (lf 101167217803412)) (lf 131407143297191) (lf 116559775957003)) (node (node (lf 118209782145171) (lf 1116998268757803072) (lf 118209782145171) (lf 118209782145171)) (node (lf 869299194305118384) (lf 1044936278552674324) (lf 869299194305118384) (lf 869299194305118384)) (lf 69826438225983) (lf 1008926169741606923)) (node (node (lf 4362346525) (lf 1144039664040001622) (lf 4362346525) (lf 4362346525)) (node (lf 927853687049044106) (lf 130854232637472) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195173) (lf 10469572636))) (node (node (node (lf 10000375941) (lf 954862082686664756) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123788) (lf 7231862342004387381256) (lf 846773498580123788) (lf 846773498580123788)) (lf 14698496154) (lf 3285391)) (node (node (lf 2214731789) (lf 8043744286519220420662) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 101164465258508) (lf 12953526455) (lf 12953526455)) (lf 7449927727) (lf 1035926879402246196)) (node (node (lf 50031738740763) (lf 9150593972437638709312) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868501719538221060) (lf 101165136347158) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 3252619) (lf 1117019160485757030)) (node (node (lf 93469629776035) (lf 15436906598) (lf 93469629776035) (lf 93469629776035)) (node (lf 6376005711) (lf 7305793448880598712356) (lf 6376005711) (lf 6376005711)) (lf 3375413) (lf 9150548916650155622428))) (node (node (node (lf 4899020805) (lf 981896881033134132) (lf 4899020805) (lf 4899020805)) (node (lf 16040468655) (lf 7674638242969750470664) (lf 16040468655) (lf 16040468655)) (lf 69825364451415) (lf 3359103)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 7231799298206673846292) (lf 12684992669) (lf 12684992669)) (lf 663601) (lf 475147)) (node (node (lf 10477894764999764770828) (lf 1117015860944044104) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687899719) (lf 882806692101259286) (lf 56630687899719) (lf 56630687899719)) (lf 3293453) (lf 8043591149838238384156)) (node (node (lf 8412526040113556504708) (lf 630578720930889736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6510223433) (lf 7674737338654227218470) (lf 6510223433) (lf 6510223433)) (lf 3350935) (lf 981883686356729908)))) (node (node (node (node (lf 1138821) (lf 1671340) (lf 1138821) (lf 1138821)) (node (lf 12416589989) (lf 6124994647185017716744) (lf 12416589989) (lf 12416589989)) (node (lf 14832803989) (lf 1071964475802632260) (lf 14832803989) (lf 14832803989)) (lf 3178833)) (node (node (lf 112711552835717) (lf 15302295604) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 8560181037701221892104) (lf 3557187603) (lf 3557187603)) (lf 127558718357668) (lf 963856091224653852)) (node (node (lf 810733704834072708) (lf 14630469690) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 1044916484389994516) (lf 1581121) (lf 1581121)) (lf 3080313) (lf 1035944471588290644)) (node (node (lf 2080595991) (lf 119860995244116) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 101166210138144) (lf 57729259970569) (lf 57729259970569)) (lf 3293467) (lf 1116978477548388380))) (node (node (node (lf 2483101701) (lf 17047060606) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 8559982879317617229832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15034138836) (lf 8560226106682844512324) (lf 15034138836) (lf 15034138836)) (lf 3539291)) (node (node (lf 1695889) (lf 8043645207327418089526) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 7231790286609372577804) (lf 34638307581975) (lf 34638307581975)) (lf 8121032807) (lf 15302230151)) (node (node (lf 963870386419851398) (lf 8265096213702441074752) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 7674737328758622568468) (lf 1597507) (lf 1597507)) (lf 17114718399) (lf 1144034161180262490)) (node (node (lf 4362346513) (lf 123159932829786) (lf 4362346513) (lf 4362346513)) (node (lf 114912724082829) (lf 107758448312352) (lf 114912724082829) (lf 114912724082829)) (lf 3162407) (lf 13691486236))) (node (node (node (lf 13221798021) (lf 1116991671687921716) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8560027915313891016712) (lf 3288719403) (lf 3288719403)) (lf 14832853149) (lf 3539315)) (node (node (lf 3288473609) (lf 8265123229802647207990) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 7453232280287582666764) (lf 16711688377) (lf 16711688377)) (lf 131407076245678) (lf 1144013269854748683)) (node (node (lf 87421711769747) (lf 1144039662563606592) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 936831191234117654) (lf 125908377182403) (lf 125908377182403)) (lf 3449251) (lf 17046683659)) (node (node (lf 160531180961796) (lf 17047519358) (lf 160531180961796) (lf 160531180961796)) (node (lf 7449731147) (lf 828759099599880230) (lf 7449731147) (lf 7449731147)) (lf 3522869) (lf 119857237147676))) (node (node (node (lf 79174032212100) (lf 1026937275353301044) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 891813890416492552) (lf 12819226791) (lf 12819226791)) (lf 105785658228184424664121374) (lf 3506559)) (node (node (lf 10134659219) (lf 981890277923356730) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 8559964871516177481748) (lf 69823350956091) (lf 69823350956091)) (lf 811059) (lf 954868683179196480)) (node (node (lf 1279039888305586188) (lf 15435874376) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217821732469624815622) (lf 1044936278686892054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3244303) (lf 98966515908636)) (node (node (lf 10847144912193109417990) (lf 6051198663690790535176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123709085556881) (lf 891813893100847152) (lf 123709085556881) (lf 123709085556881)) (lf 3522881) (lf 125356540788790))))) (node (node (node (node (node (lf 155653) (lf 13691617338) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 7010429355525432049672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329751184) (lf 7305793455477668479024) (lf 123159329751184) (lf 123159329751184)) (lf 3162439)) (node (node (lf 614411) (lf 8043744285419708792884) (lf 614411) (lf 614411)) (node (lf 1369129474381430800) (lf 1071957875511640072) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 193520556818512) (lf 1105931)) (node (node (lf 29139004465171) (lf 13690798138) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823216705583) (lf 693635712783958036) (lf 69823216705583) (lf 69823216705583)) (lf 2040023) (lf 117653516124167)) (node (node (lf 846763051944411276) (lf 14362968150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 8560172038198548529174) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3162391) (lf 7822239228152575868956))) (node (node (node (lf 1335431) (lf 14631141466) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 7305586267904576503816) (lf 12416589961) (lf 12416589961)) (node (lf 52232641372183) (lf 936859785516154954) (lf 52232641372183) (lf 52232641372183)) (lf 3391829)) (node (node (lf 7527046286980976582794) (lf 9372062981116543303732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 169328347856916) (lf 1044909887320735752) (lf 169328347856916) (lf 169328347856916)) (lf 61029808136231) (lf 1116978478555529244)) (node (node (lf 954862087519248516) (lf 1867834) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 175926222913568) (lf 828759098391920660) (lf 175926222913568) (lf 175926222913568)) (lf 17249018041) (lf 1144030862645379156)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 891809487940616224) (lf 1663051) (lf 1663051)) (lf 3490077) (lf 1026926278626246684))) (node (node (node (lf 2483200005) (lf 7822239241346715402292) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 855758700152094728) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 1044943972181196870) (lf 52232909840411) (lf 52232909840411)) (lf 3375457)) (node (node (lf 1695879) (lf 1116992771199664182) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8559955859918876213260) (lf 101717107859607) (lf 101717107859607)) (lf 136904835916005) (lf 139649520484363)) (node (node (lf 2214764553) (lf 1026938375670251584) (lf 2214764553) (lf 2214764553)) (node (lf 6644359235) (lf 8781587009179482718228) (lf 6644359235) (lf 6644359235)) (lf 17249018081) (lf 1117015860944044043)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 990906280989769924) (lf 1044949469739221024) (lf 990906280989769924) (lf 990906280989769924)) (lf 3326247) (lf 116558702215196))) (node (node (node (lf 319495) (lf 8265006135112823734324) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 747672311242735624) (lf 4228243499) (lf 4228243499)) (lf 14832803997) (lf 3449251)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814563866) (lf 1044936278015803404) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 909393) (lf 1008906378532012043)) (node (node (lf 981871590655615114) (lf 9372062987713613070400) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 954875284410613892) (lf 7231871356900223533078) (lf 954875284410613892) (lf 954875284410613892)) (lf 3211529) (lf 125355869569052)) (node (node (lf 12148121765) (lf 5534653800828964536328) (lf 12148121765) (lf 12148121765)) (node (lf 14027448519) (lf 936849888703545382) (lf 14027448519) (lf 14027448519)) (lf 3391803) (lf 1035953269090598940)))) (node (node (node (node (lf 286731) (lf 12886310976) (lf 286731) (lf 286731)) (node (lf 15637733541) (lf 7674512142180183867400) (lf 15637733541) (lf 15637733541)) (node (lf 6107619411) (lf 891817192172601406) (lf 6107619411) (lf 6107619411)) (lf 3293511)) (node (node (lf 1663115) (lf 119858847760436) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 7305793433487435923464) (lf 12953460909) (lf 12953460909)) (lf 17248821457) (lf 810733703893778460)) (node (node (lf 46732801187861) (lf 1671226) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117039) (lf 792714901499150356) (lf 140200686117039) (lf 140200686117039)) (lf 2089143) (lf 1105992)) (node (node (lf 8117414155484147122316) (lf 15034056800) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 936831192174034966) (lf 57729259987013) (lf 57729259987013)) (lf 3408153) (lf 9371765730346996776988))) (node (node (node (lf 1335443) (lf 1867948) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 8559964864919107715080) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1761479) (lf 127555697705054) (lf 1761479) (lf 1761479)) (lf 3539285)) (node (node (lf 647199) (lf 981884780365168694) (lf 647199) (lf 647199)) (node (lf 103916265447573) (lf 666609712812425228) (lf 103916265447573) (lf 103916265447573)) (lf 131407277777063) (lf 11543199755)) (node (node (lf 5838725143) (lf 17046683706) (lf 5838725143) (lf 5838725143)) (node (lf 141300197744817) (lf 891813891221798932) (lf 141300197744817) (lf 141300197744817)) (lf 1810621) (lf 14362001419)) (node (node (lf 104464276209814) (lf 1026940576169934934) (lf 104464276209814) (lf 104464276209814)) (node (lf 120410282221763) (lf 114361557975072) (lf 120410282221763) (lf 120410282221763)) (lf 3244321) (lf 112160655605788))) (node (node (node (lf 10000343173) (lf 9371765743541136310324) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 936823494652723208) (lf 103915728511117) (lf 103915728511117)) (node (lf 1558295504352788506) (lf 8781695128555888640080) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3514795)) (node (node (lf 7600842271574581133446) (lf 1026937275487518774) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819292311) (lf 7231799293808627335180) (lf 12819292311) (lf 12819292311)) (lf 136355080093924) (lf 954862082686615563)) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 738672804677025814) (lf 13624729795) (lf 13624729795)) (lf 3187075) (lf 1867787)) (node (node (lf 11208532131) (lf 9371981940512506298464) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 882806693040783396) (lf 1695823) (lf 1695823)) (lf 3178801) (lf 8265105201110486532124))) (node (node (node (lf 1368199) (lf 112162266218548) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 765686709752250376) (lf 11879702699) (lf 11879702699)) (lf 69825498701915) (lf 3187075)) (node (node (lf 14026940553) (lf 126456051843126) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 6493929535256949604372) (lf 12953559197) (lf 12953559197)) (lf 7449747505) (lf 13690683403)) (node (node (lf 18143888236557) (lf 14227767368) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 7231916392896497319958) (lf 1630279) (lf 1630279)) (lf 3195149) (lf 810733698726395932)) (node (node (lf 15369412773) (lf 828739306377019400) (lf 15369412773) (lf 15369412773)) (node (lf 16040714439) (lf 8781505954281794551846) (lf 16040714439) (lf 16040714439)) (lf 3244351) (lf 136349911810076)))) (node (node (node (node (lf 548899) (lf 136350985551944) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 5682272789415183171592) (lf 12416508041) (lf 12416508041)) (node (lf 1531270608053633044) (lf 891820490707484740) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195211)) (node (node (lf 1206973497100812292) (lf 123157382692916) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691421747) (lf 8781532959386884407304) (lf 3691421747) (lf 3691421747)) (lf 15571132580) (lf 954848888546885639)) (node (node (lf 117108525670533) (lf 1144030862041055290) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287591070) (lf 891794094777696276) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 2039929) (lf 15302492295)) (node (node (lf 2214846487) (lf 16644669560) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 828753601236353050) (lf 57729259986953) (lf 57729259986953)) (lf 3195163) (lf 981870486714007580))) (node (node (node (lf 1089541) (lf 1117019162968784998) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230536) (lf 7231817306008113594376) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16711868629) (lf 891820484667686980) (lf 16711868629) (lf 16711868629)) (lf 3359067)) (node (node (lf 1187975) (lf 1116992771199549494) (lf 1187975) (lf 1187975)) (node (lf 103366241058964) (lf 6493920523659648335884) (lf 103366241058964) (lf 103366241058964)) (lf 15503777959) (lf 117659288002646)) (node (node (lf 819742003734659206) (lf 1008918479602712640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151800) (lf 1071957876316946452) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 210015244632158) (lf 1035947770123173978)) (node (node (lf 6509830173) (lf 126458199326806) (lf 6509830173) (lf 6509830173)) (node (lf 981897982156300426) (lf 1044939574134423584) (lf 981897982156300426) (lf 981897982156300426)) (lf 3227941) (lf 1116978477548503068))) (node (node (node (lf 13221601413) (lf 981883680853540916) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 7305649318299359805448) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101305051) (lf 3482023)) (node (node (lf 3288473613) (lf 8265105215404137693238) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 855760899175350284) (lf 16711622839) (lf 16711622839)) (lf 140203773452495) (lf 12080701492)) (node (node (lf 85231410240267290920763402) (lf 9371954901322555981888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1459205866317692932) (lf 855766396733489174) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3293443) (lf 16644104312)) (node (node (lf 1351717) (lf 1117019166726881382) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 7674728330355460833316) (lf 7449747535) (lf 7449747535)) (lf 3391797) (lf 8265123215508996046876))) (node (node (node (lf 4899086345) (lf 13691682868) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 792708307516522504) (lf 11745452199) (lf 11745452199)) (lf 69825364451407) (lf 3383707)) (node (node (lf 1543675923) (lf 9372062982216054931510) (lf 1543675923) (lf 1543675923)) (node (lf 864795044384964764) (lf 7305586274501646270484) (lf 864795044384964764) (lf 864795044384964764)) (lf 7047094321) (lf 136347495383047)) (node (node (lf 1279039888305635348) (lf 126459138850888) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687883331) (lf 891813891356016662) (lf 56630687883331) (lf 56630687883331)) (lf 3326221) (lf 8264952078723155656732)) (node (node (lf 56628540137507) (lf 5534689829625983565832) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416017) (lf 936849888971980842) (lf 5436416017) (lf 5436416017)) (lf 3408193) (lf 125356406571060)))) (node (node (node (node (lf 1204357) (lf 14228488276) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 6272568599774962565128) (lf 11879620745) (lf 11879620745)) (node (lf 14295802005) (lf 936857586492899398) (lf 14295802005) (lf 14295802005)) (lf 3211601)) (node (node (lf 112711552966797) (lf 1144039661758300212) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 8781541966586139164680) (lf 3959873587) (lf 3959873587)) (lf 1892455) (lf 963856087935844363)) (node (node (lf 954848892909928580) (lf 1117012562409111610) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356162593) (lf 828752501322055700) (lf 35738356162593) (lf 35738356162593)) (lf 25233924200) (lf 14228185172)) (node (node (lf 4228112411) (lf 9150566961834990714964) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 891803990382395424) (lf 57729796874249) (lf 57729796874249)) (lf 3326235) (lf 1144000075715264540))) (node (node (node (lf 4630585349) (lf 1144050656337707128) (lf 4630585349) (lf 4630585349)) (node (lf 1342097980609806346) (lf 738665108095631368) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16644751572) (lf 1044942872669569092) (lf 16644751572) (lf 16644751572)) (lf 3162463)) (node (node (lf 1433739) (lf 1026926280371077174) (lf 1433739) (lf 1433739)) (node (lf 1396149973036711958) (lf 7305577262904345001996) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 7047274569) (lf 126455381024870)) (node (node (lf 7896026205551422750854) (lf 116561118134336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 8560181044298291658772) (lf 4765294659) (lf 4765294659)) (lf 140754603065534) (lf 125359359058016)) (node (node (lf 6509830161) (lf 9150593986731289870426) (lf 6509830161) (lf 6509830161)) (node (lf 112713566560397) (lf 936857579513495584) (lf 112713566560397) (lf 112713566560397)) (lf 3211559) (lf 8043735265026314502172))) (node (node (node (lf 7231862348606289805445) (lf 1144013269854797876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 828753600028393480) (lf 3288719399) (lf 3288719399)) (lf 15101305045) (lf 3252619)) (node (node (lf 5435957257) (lf 1026940574022451254) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120780468) (lf 828759097855049740) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 139654017433774) (lf 100064618414134)) (node (node (lf 120407194837147) (lf 126456722931776) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377247941) (lf 82469680578582) (lf 125908377247941) (lf 125908377247941)) (lf 3514795) (lf 1144050653854679160)) (node (node (lf 160532187619332) (lf 136354877866086) (lf 160532187619332) (lf 160532187619332)) (node (lf 6375989319) (lf 855785095410728998) (lf 6375989319) (lf 6375989319)) (lf 3359031) (lf 9150566931048665137180))) (node (node (node (lf 1138699) (lf 8486457135990288580660) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 909828288926007304) (lf 16040452263) (lf 16040452263)) (lf 105785658228184424395685918) (lf 3539327)) (node (node (lf 10403094675) (lf 1008911876090232890) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 6493947549655459119124) (lf 69823350956087) (lf 69823350956087)) (lf 679987) (lf 963875882433953856)) (node (node (lf 86322065875085) (lf 16643981384) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 1071957876451164182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3260687) (lf 9150395794262824747036)) (node (node (lf 88859811120685952352403462) (lf 6124985639985762959368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329751244) (lf 936849889374634032) (lf 123159329751244) (lf 123159329751244)) (lf 3547567) (lf 1035927981396901942))))) (node (node (node (node (node (lf 286725) (lf 15302230074) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 7231790284410349322248) (lf 11879637157) (lf 11879637157)) (node (lf 123159329734800) (lf 7674728336952530599984) (lf 123159329734800) (lf 123159329734800)) (lf 3211591)) (node (node (lf 1155211) (lf 1026938374864945204) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 7305766411889671651336) (lf 11879702701) (lf 11879702701)) (lf 193520556818464) (lf 136348502523915)) (node (node (lf 3557007381) (lf 589882) (lf 3557007381) (lf 3557007381)) (node (lf 96111964126363120197550110) (lf 8559982885914686996500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2039991) (lf 117656804573256)) (node (node (lf 990878240020267148) (lf 1008926176989413466) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575865442438) (lf 7674737329858134196246) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 3227927) (lf 8043600157037493141532))) (node (node (node (lf 1597575) (lf 1117012565899018330) (lf 1597575) (lf 1597575)) (node (lf 15637881009) (lf 7453160220494521352200) (lf 15637881009) (lf 15637881009)) (node (lf 1540282755446358086) (lf 114361558089808) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3424597)) (node (node (lf 253969) (lf 864791188308705334) (lf 253969) (lf 253969)) (node (lf 1387137825643986964) (lf 8781695088973470040072) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 13208364209916567371846) (lf 1116978477548142603)) (node (node (lf 3691175955) (lf 139653278580794) (lf 3691175955) (lf 3691175955)) (node (lf 106115691421881) (lf 7674638249566820237332) (lf 106115691421881) (lf 106115691421881)) (lf 16712016057) (lf 1008923970718318603)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (node (lf 1486237360290619402) (lf 104465953177632) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3522845) (lf 105563585773596))) (node (node (node (lf 4630683653) (lf 8043600170231632674868) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 882780298318970888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275530) (lf 8781695123058330501190) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408225)) (node (node (lf 1433759) (lf 981896881167351862) (lf 1433759) (lf 1433759)) (node (lf 12416639143) (lf 8781316788803793485836) (lf 12416639143) (lf 12416639143)) (lf 15638257893) (lf 98960878764043)) (node (node (lf 153933775552532) (lf 117660629778496) (lf 153933775552532) (lf 153933775552532)) (node (lf 97322144410151951708749891) (lf 8781695095570539806740) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 17249018049) (lf 1144037459715145824)) (node (node (lf 2885984291) (lf 9372063002007264231514) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989769868) (lf 127550328913952) (lf 990906280989769868) (lf 990906280989769868)) (lf 3162411) (lf 9150539909450900865052))) (node (node (node (lf 581639) (lf 105565196386356) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 8560036922513145774088) (lf 4228243495) (lf 4228243495)) (lf 14832738461) (lf 3473785)) (node (node (lf 11879456909) (lf 1035953270835429430) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 675621310113693716) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 909361) (lf 12214255627)) (node (node (lf 981871590588432522) (lf 126457528238152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 7305658333195195957270) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3227913) (lf 11544002588)) (node (node (lf 11611185285) (lf 5682227753418909384712) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 101166210596902) (lf 16040730831) (lf 16040730831)) (lf 3440955) (lf 15302098972)))) (node (node (node (node (lf 548875) (lf 117659287601224) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 666607517949919240) (lf 12416589991) (lf 12416589991)) (node (lf 1744981) (lf 936853188446388286) (lf 1744981) (lf 1744981)) (lf 3342663)) (node (node (lf 1155085) (lf 9150566944242804670516) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 7674728314962298044424) (lf 11879686289) (lf 11879686289)) (lf 140752589652176) (lf 810733698323546123)) (node (node (lf 83418980840616371454885892) (lf 981901273039798330) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864796144030826654) (lf 101165002129428) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892567) (lf 116561923440651)) (node (node (lf 990895282651824268) (lf 1117015866581385312) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 40136939708425) (lf 1044917583902130198) (lf 40136939708425) (lf 40136939708425)) (lf 3490073) (lf 864776894657544220))) (node (node (node (lf 1597587) (lf 136354744074360) (lf 1597587) (lf 1597587)) (node (lf 1044936280432230564) (lf 8781325793804024987656) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430036119) (lf 1071984267011932264) (lf 14430036119) (lf 14430036119)) (lf 3359063)) (node (node (lf 647215) (lf 1008906378532044854) (lf 647215) (lf 647215)) (node (lf 101716973625493) (lf 6051198665889813790732) (lf 101716973625493) (lf 101716973625493)) (lf 128108608413863) (lf 105564659515403)) (node (node (lf 5838921751) (lf 1144050653250650170) (lf 5838921751) (lf 5838921751)) (node (lf 106115557171377) (lf 936849887495585812) (lf 106115557171377) (lf 106115557171377)) (lf 17181671612) (lf 1117010364392734806)) (node (node (lf 2214846493) (lf 119861129461846) (lf 2214846493) (lf 2214846493)) (node (lf 120410416439491) (lf 12348801056) (lf 120410416439491) (lf 120410416439491)) (lf 3277089) (lf 963856087936204828))) (node (node (node (lf 11074084997) (lf 864790088797077556) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 74773099184136) (lf 846773498580123812) (lf 846773498580123812)) (lf 14765744330) (lf 3457383)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 7305586270103599759372) (lf 12282290327) (lf 12282290327)) (lf 1957999) (lf 963869282075574283)) (node (node (lf 50029859676187) (lf 9150566950839874437184) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 747680004065984534) (lf 1613893) (lf 1613893)) (lf 3195139) (lf 1867915)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 936849888569327652) (lf 5436465227) (lf 5436465227)) (lf 3211569) (lf 1026938373254332444))) (node (node (node (lf 1630343) (lf 12080185396) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 7231916385199915925512) (lf 11879702695) (lf 11879702695)) (lf 69825498701911) (lf 3219847)) (node (node (lf 14027202705) (lf 9150620988537844842550) (lf 14027202705) (lf 14027202705)) (node (lf 12685058221) (lf 828744804740546580) (lf 12685058221) (lf 12685058221)) (lf 860241) (lf 116553870163979)) (node (node (lf 15944730714125) (lf 14362001480) (lf 15944730714125) (lf 15944730714125)) (node (lf 47833655337027) (lf 7305703369191469744150) (lf 47833655337027) (lf 47833655337027)) (lf 3244301) (lf 7084360458003596869660)) (node (node (lf 125906229502117) (lf 7231754255613330292744) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 7305793449980110340134) (lf 1712209) (lf 1712209)) (lf 3277119) (lf 112162267037748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117661435789398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 675614713043927048) (lf 15637880999) (lf 15637880999)) (node (lf 186922681532436) (lf 936856486981271620) (lf 186922681532436) (lf 186922681532436)) (lf 3260747)) (node (node (lf 95118293082253) (lf 9371954894725486215220) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 7674737322161552801800) (lf 3959857203) (lf 3959857203)) (lf 127558718357668) (lf 954848891969896476)) (node (node (lf 117110136348821) (lf 981902372551442490) (lf 117110136348821) (lf 117110136348821)) (node (lf 9371810785588483047582) (lf 936830091722489876) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 25233924200) (lf 1671179)) (node (node (lf 4228128799) (lf 17047322750) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874309) (lf 936849887898239002) (lf 57729796874309) (lf 57729796874309)) (lf 3244315) (lf 1008892084880883740))) (node (node (node (lf 872488965) (lf 1144040760733057126) (lf 872488965) (lf 872488965)) (node (lf 1044936280432214152) (lf 7453178234893030866952) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16711950551) (lf 8560181070686570725444) (lf 16711950551) (lf 16711950551)) (lf 3391835)) (node (node (lf 1302673) (lf 1144014369366425654) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 828743704692031500) (lf 1499191) (lf 1499191)) (lf 1071984270166769830) (lf 117659287601163)) (node (node (lf 963857191810515078) (lf 13691781184) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1153027620231119024) (lf 8560145015501272629268) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 210015244632126) (lf 14630469643)) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (node (lf 981897982089117834) (lf 891820483057057824) (lf 981897982089117834) (lf 981897982089117834)) (lf 3260709) (lf 1008918477186793500))) (node (node (node (lf 11074183301) (lf 1008905279020417076) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 7674584199774221926408) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853205) (lf 3506545)) (node (node (lf 5435957261) (lf 117659958689846) (lf 5435957261) (lf 5435957261)) (node (lf 12953526453) (lf 891789696731185164) (lf 12953526453) (lf 12953526453)) (lf 139654017630414) (lf 12080734260)) (node (node (lf 85232590831888008332066826) (lf 1035953271506518080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953868501719538221060) (lf 882787994900365334) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 3318163) (lf 16643981323)) (node (node (lf 1315079680977813508) (lf 1144040764491153510) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5302214727) (lf 7674737337554715590692) (lf 5302214727) (lf 5302214727)) (lf 3424565) (lf 1026940572277620764))) (node (node (node (lf 9740205138888510980100) (lf 8043735278220454035508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 855785093397463048) (lf 12819226795) (lf 12819226795)) (lf 69825364418639) (lf 3408255)) (node (node (lf 1812111379) (lf 105557948629050) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 7674521155976508391444) (lf 1564735) (lf 1564735)) (lf 1657385142991847472) (lf 136347495383051)) (node (node (lf 1279039888305635340) (lf 1867848) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98530627489893313900199942) (lf 936849887629803542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3162383) (lf 1026919681556381724)) (node (node (lf 10846928735012479320070) (lf 5682263782215928414216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396644407632502259728) (lf 1044936280029069354) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3440961) (lf 12081004596)))) (node (node (node (node (lf 1335429) (lf 125358688272470) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 6493929528659879837704) (lf 12416491657) (lf 12416491657)) (node (lf 120960574849172) (lf 108863999950918) (lf 120960574849172) (lf 120960574849172)) (lf 3244369)) (node (node (lf 6346382602072256233604) (lf 126455917625396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 936823495592640520) (lf 3691405347) (lf 3691405347)) (lf 61029942616135) (lf 1008892084880637963)) (node (node (lf 954862087519248530) (lf 15033172026) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 175926223028272) (lf 7674584206371291693076) (lf 175926223028272) (lf 175926223028272)) (lf 2040041) (lf 14227767307)) (node (node (lf 6375596059) (lf 9371927890719907987540) (lf 6375596059) (lf 6375596059)) (node (lf 12101532530700077023300) (lf 891806189405683744) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3375389) (lf 7822284264148849655836))) (node (node (node (lf 1409392645) (lf 819754092120686644) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 747672307484590088) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16644833494) (lf 8781695121958818873412) (lf 16644833494) (lf 16644833494)) (lf 3277151)) (node (node (lf 1695883) (lf 105565330604086) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 7453151215494289850380) (lf 105015777091751) (lf 105015777091751)) (lf 66527500755017) (lf 1409159)) (node (node (lf 2214780949) (lf 9150539929242110165056) (lf 2214780949) (lf 2214780949)) (node (lf 5033730115) (lf 7674755343157132083220) (lf 5033730115) (lf 5033730115)) (lf 17249067257) (lf 1035951068658057312)) (node (node (lf 6510092321) (lf 15302606938) (lf 6510092321) (lf 6510092321)) (node (lf 121510062301381) (lf 108857959956512) (lf 121510062301381) (lf 121510062301381)) (lf 3227943) (lf 8265096193911231774748))) (node (node (node (lf 1105927) (lf 864790089333997620) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 7231871349203642138632) (lf 4228259887) (lf 4228259887)) (lf 15101305037) (lf 3375481)) (node (node (lf 3288604689) (lf 119858981978166) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 882806691430170636) (lf 34638576050203) (lf 34638576050203)) (lf 1144045712428351662) (lf 954863185621057590)) (node (node (lf 120407060603027) (lf 9150620994035402981440) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 1044917583901622294) (lf 117111747289221) (lf 117111747289221)) (lf 3547567) (lf 810742501396086812)) (node (node (lf 12148056227) (lf 9372063008604333998182) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 882806693175001126) (lf 7449731143) (lf 7449731143)) (lf 3424567) (lf 1026943870812553244))) (node (node (node (lf 106507) (lf 116560312827956) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 936849886690279432) (lf 16040583343) (lf 16040583343)) (lf 105785658223678075989245982) (lf 105562176487435)) (node (node (lf 10403111059) (lf 125357210992698) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956079) (lf 828747003763834900) (lf 69823350956079) (lf 69823350956079)) (lf 203416228479026) (lf 12885426187)) (node (node (lf 103914386186389) (lf 17046683720) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 7305793441184017317910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3293455) (lf 9371756723147742019612)) (node (node (lf 12282290339) (lf 6272559592575707807752) (lf 12282290339) (lf 12282290339)) (node (lf 1008921229322190992) (lf 1044936280431722544) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3359043) (lf 12215222326))))))
set_option maxRecDepth 524288 in
private def p20418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfe033837e86fb019c1be41fd80ca07f20fdc06503f504c60318130874f02141d3409380fe024a1d4c085075118ce33286328bbf19942ef45a18ce2168200bc65d002d16d632e85b48c2719b468f45fd8cda184a2fdc5fd0bf517ae2fe85ea8bb717f42ed45a78bfa169a2c8c5fd0b21190e326864a8c57193431545a58c9a1692320c6550c9d184632a86108aa319d42a843478cea0d1a2f9c5f30c8518862f986208c7f190432845b98c8216e2300c6530c7d16be32985ae8a9f19bc2a745ff8cde18022d9c66f0b6513fe32d84fe8aa3196427f43478bfe0d1a00bc551002d153e2a780168c33019469845f180de319a1d8c08d0761028e04380a2876702341d9420580da0812121c08b048508fe045823e870701bc1c1413580d604d209dc06b027504f6035813c8143021c050409f810e027a052c087014904e60358138826f01ac09b41638112058a0b0c08902c10e160378384870f01bc1c3438180de0e022f7c34d18f117b60368c528b9f09fc67845c980d633220c3c3c1080106160c3852d030916fe12f80df063a0a122c5c5cf0b9111c62388cd5026211d42c58337061111c623984710bde0c221c4c06f07110cde32085f0860f099c032819d060e32fc2df865d0bd90cce19b852b0665170e2f986188b2719b42c9457384ba03542b98cbe812301fc06a80410121155600b85550b8534f60288c6a9a7709e42704cbd81aa32f22bec04b01ca01ea0fcc06503f102c62be80b09a7303bc1f280cc9a6f16ec04a45838ca6160a304c06f0c1134d630285628aaf018404285571a4d15e60588d330c2a15e2699c3410751334e66980b09a63098c65f46158cde1852696c08b04da03321dac08d0769182621781368aef018405885770cda158c03b80071a3515ee05885770af619b432e85630c1234b41bb42cb85960c621dbc08d076d34be036826f019934b600480769a57108466a4d29856e0c6211dc0810475349e1e7806106820e4c1bc455381b60f742518552998b33140584d2584f213722c0c5810161348e05885770cda158c03b4d21883a11022a9c39500c2154a68fc577016134761c983f69a3733040fc45ef8bde02c22b9c0910ae6170a183c2df060d334e66981fa8bdf15f432985ee999b005c0588ccd0a9d172e32085ca8483073c1204d1981961012301c65d0c05345e0e782528c1f17cc30745bb8b7602c268ac5790161074604581d09a27341c192424181160914120423b85be08ea688c40d08d21122687c0830475343617d831e8bcb19c42f24d0b8c4217cc2ba4d098b9615ce32085728bc311b42f04d078cc617da0e8c1d104ea090a682c10702161f122aac6410aa9340e205855c9a0319dc31bc6710c6d198e33286628aff15fc05846258ce2189267fc297054933f6404883b06061ffa65accb5054533ee237853899f30a5c1514cf783520c6267ac5db0bfa19ac28d4cf3853a0c0c1714cf187ce03322acc0e50ab133be03581ab058204d211ec23d016233342e44ced8162334c65f4ceb8cba16fa2b3c65d0acd335603180b119aa04c22f1c6750bc533a6064831899cf32d428c456d8cde15b2672c66f0b91334e66985be99b7019466d4ce3832605b4668c0b1012616ee2bb866d0ad51566043804b013d155e30780b10ab216022a6c5bb0b8615342ab85630c1a3342670c57b0161154e05885770af615342a985630c123346668807699bf19743044cdd8b8619043064cdb839207e266cc341084a0dfa66bc091050a15b42e7c66f0b9d161e32e858699ab161c669c65d0af5334600483788b0b19b42c245c7850a17342a685c7047916663298598998f331c2dd4ccf8cda16ea302c66d0c0916560588595199b19bc2bc4ccb8b32194c30b4cc5998a15fa0b2c08902c9332607d81348b13162432985c0998f19b42b14cc583ee330e2ab85c29983170c05885570afd32fe0e481f6997b0a1405885cd0cda15da651c0b7191302e418c4c5998b2145a189c1ed1911059e044816686230c4c06383108bc30fcc2608c8e8abf157c2f04673854a328c2f1455d882218ac28d855d0cd1158629c85610ce532ee0da8486997305440ba4cb78c560a5c2ae85d9054932d633085d58ce217522b0c5610cbe146a659c409082132c61b98426995f040c1524cad89fa0a92655c1b9090d32a63138410994f192c2ae85f9064117760df83208baf19d42ee455b8bae0c842ad85f6994b19cc651c6750ba5328614a82a4993f04bc15e4c9d8b46189e33286268b1f15742c746358cea18d264dc55b0bbe0af264cc461031518be33a862e992f168c64ac6650bad324e176852e9923118c1ae83c4991f145c24284078cc6199432443fd87fa02ec2034c8d8116073c13b823e991702341f4834d076d322616b8c8785d20ac2642c0fb0235320e2a18c8185d614ba63fc06f0706143c1c04c7d8c1631ee3298588817f02fc062803298f301bc1f4838098ef149c2204c7588be0f1a03dc06900f518f6336863c98e7117c1e54c7187ee1814336861a98d302341a58c6898df01bc1a4838298db01a41f2838298d701a4076807a98d30ee41f183b098cf0f941c04c6588ce318e179852e98c3119c2974c5f88be14ba62ec51918b714dc62cc65f18af19d43394c55853a0be41704c5383a209d41024c5188d21034223498f87e6263a627c373073d) (ReplayFast.packedGroup 6 0x379e034802700320e4c1c58de69beb37c453d470b8dba132c385473d8ab633fa36ec5050db91c1e037806914f60e4454146f980de01a4508839114111b766fa86f90e0e04bc28386dc8e0f37d438346f99bea1cf437c806b16b934d600a80071a6937d66fa8b8e9bf701bc0358069145a0e445124df980de01ac1ce83931716050c5e04df780de01a452883911491379e6ea8a78967301bc6f3839307322ce26f3c06f00d228241c58a069b1301ac0348d888e7b379c265873d171e132c1f9870a824f04ac0938ccc9be30e4c1cc8c149bcf141c6f882db1bcd37d603780691be631141ce8a989bcf2e3c0348de71be70e4c1c88aa49be31b746f8806b05b62de26f8c12f0a0a1c1a66cc29519b136263698d89140601ac0348dd3827e28826c4c06b0da62d4e0348a4293ff008c00c811d05e20482369c6d30286051457746d3961e05045a9430780d601a44fa806d13fa030c0608023004a0c6c17582ed064e08fc0b08a0513fe27dc15d83068b1307f42c481308d431b4c6ee86a0978f28a409f8a0c971f36246e98bc70a4a149c21a8b8f1bda106c2974bc78a4e10d40378069004600645c78a99154a293c6f6841d055a2a4408d838d05da1be25c7cbc705b62e3a5e3c06f02862f1c5df83950e0e04bc16a86dc9bdf050c5d74d899ba601a406280b50046006429385251b122a7c6f68de907fd362616d802300322e3c6c48b18971f01bc0358b8f17122d741ca86f8963305040a18b189bdb01ac0348a2b149e04fc5074a8980d601a451582bb151137ae5408b7902822cc26f4c11d1bba04826c4c2d9024119166c486449bcf01bc60f4de58a7219be337867a9bc717ec33e4d8b85e6362a384c40514991be638481bf0df137860a1814515ed377e64a86489bbb0bc46304ddb88b614ba6ecc06f00d601a45ba8a7b02862eaa6ebc06b00d22ddc53f81431759375626583689ba7309c6e8c0c5016a1012684c10b1965182612e86548a9b15340fc45cb834e18222b8c26903f10ec61fb8cbf0c3d0cee1f68382859709ec165423b86760cf41d883bd151d055607b816f02ad001616f823b02aa00140088d088477166c2cc85cb0ae208ec00380929b9f11140ac4d0984b634226e6c19b01f204c26b4c063034615fa3e0c4590eef0eac22746cb9ad2147234bc697020e042c3e046978eee042443d468d8d961a3408586968d97042408386ca990315246404dcb88c2123a6e4c48d18e5371e08982b49b8b0bcc04e82529b870bf41904dc194ba2f7c1c78be09b7f021c04581ef04a9331e66380769b7b04246594dbb88ce0f1a6dcc6610baa33fa6dbc10b19eb33d41524db583d209426d9c295020e0a9264cc2ed010e022464c4db199ea33fa6d7c30318b936b633085d519f136ae20584109b4f102c08584111aa70a942ed862c9937021c045825497270f5c6a94ad5851a094a568cad11b4e2c440b78ad48cf3326c33c4ad195a22e4a6d4c2bd0a36157c3354d8185d63602580c52d06712b46580817115a1369e0b5816d1571369631b8647090d35e66bc82f30141368e1ed8341094a0dfa6d0c3b3076e367e22c8450834b099c0d28ce09b3b035406f89e89b3707140eb4d99835205826cbcc6908a2106424584409abf0fb41c34245848a357a1bac0f90336018c68a8ce119aa153c675837503f9013e027807a9b2b35a428d4d019a0211226c9c4450751364602b81209a13024c6848d0e9b1f1514297458b84b60a142c58d0e9af70fa46bd4d8d88660d922fbcc950bed362e233809d031d362662b85349b0f33ec6c2c4871b07190c33d4d81851a0ce26bfc1e5056104962a3852e823f049400e811e9afb16843234d7b869a0e0a1b5c09d04ad0d8e1b1802106d535e607480a285cb0bec1724d7786ba107a6bac29505fa0af2174c2e90a5d35ce1ae84989ae3179c64a8cfe9adf191c242444b88da112a6b6c081010a356c2058ca9995218e26b5c1bf091135a668383209acf045c15a4d65821a05e26b1c5e30b3d358614b82e69abf073c11f4177810201fc0dc81769abb198c28d4d5b8816113267bc27719ed3566032860d19be330c670800d03f1355e1a483809aab15b43034d5386820e5469ac3791a6a01da6a8c063084a193463e81308b0b16142b54d4f82e2024a6a6c461031d012e02580a09a97069c07f81609a93069c09a4d4788aa113a6a2c0d7008602522aac55503f13316040806504ce06746624d43885e0b2409c4d41849a14ba69fc4650a5d34e63078376998f331c0fc4d37885e04e2699c3d30c2534c61a4842f0be10cbe03581ab01990cae197852e861f0cac1874d1f88c614ba68dc33d06ed173e0d5806b0b9d338e09b802f0701336615185d50bea0c7a66bc4250261334e13f84de999300b40f94cbf8ace01da65ec491046931e61f680cc98cf186c1fb4c5389220da22e3c083038e171a33ac5fb064119c60cf86128cdf190c242465d81aa010432e466d885e0e1a332cceb03ed11c60d284708b8f096c2e3465d80fe335a2b9c07f0ae5196e03f8cbc8cb301fc69b465580ca346a329c06519a519460698ce28aa709742a9455787ae155a2a6c0670a99193e0428d328c9b0f6466c464b80de34e203bc06100ed0556040815483ef01940fb409580fe02520abc08102ad0566040815886f7019c1bd437980ce0de21bbc06706ed)) (q (ReplayFast.packedGroup 6 0xf7406280c300da01a402f8a0d13fa1b7c50883b90782128c50589e313f21934069860b19be1804670847d04d214c426e8a1283eb0c5c1cf812307ea0cc4209842509020f741a780690972149c0fa8a0d0dbe0e8c1e0861113c627e433380d30a3a1cbc15c843318a627ea0fac123062e0e7c1fa8413084a068c1ee806d044e1ba437d83c1077a2c8c5938b3f010a0d040fa46fb82862ab2374c4130346089c11086e901a200dc0a1806d00be2c2c4f98b088dd3050c586441380d201ac4fa8af7072a0f0457d8aa915ce0664209822715d9104e035806913ea034401b839515f601b4575805f13e60884574433187ea0e7c18b806b066210946e88af686630fd418b839f07ba048c036806b08260e543748dd115ee2c8c0d1833115820ef459f8341044e2c9c04281f584ba036c02f8ce100e6337c5a0837f002207d466a43319ba21bec703432b86620caa37dc0d1006e01b4591805f13e63822374c0c5016a3832209c069018a02d470943f5862e0e7c1ee812300d601a41c9839113ea2844212841306ba0fd42408c7687eb01a436f849113f60fd415c46df80fe02144f183bd14150ae6034806d13fa071415c806b13ea068c02f85810be611f432a8531018a030c034849d09a2137c5094413873e0e4c091839100d2284415c8527062e01ac4fa8425034601b44fe83dd07ea133424e82211ab227ec1bf81c5001e19521cfc39f0e0d0efe0e281f6873f048c1a780270046006420e836506d2296409089ff077e14942a082af087a125425c8227073e351c1de82570a1e1d64209851d0ea9104e33086670c4a190435e862909f2104c38e439f8246008c20e801902420abc013836906ca2964292843d092a12e41df8541069e0e7c39c873b0e32146433086670c4a190420984f90a1e1cd4314c4d1094d0e7e0918023083a006409082af004e0da41b28a590a4a125425c83bf0a820d3c1cf87250e821d721cfc123004e006420e8365077e29642a48525004604841b4834f0dbe1c8438184170c52188c3088c5707420e7c6fc84c705a21d4c5c686e88dbf048c0138019083a0d941df8a590a92008c0908369069e146468186670cbe1bec3088c5707420e7c6fc84c705a21c6c36f8b8d89a22e2617e85368e0f01bc034806b14122bd40a18b14877f34842928a588247362409183bf1ba212345dd43bf883a2c3c0358aef00d2050c501412380de01a4091841d14062cb41c98b2e8247375c6ec8019024601a401183930e0e280c62983bf091e14ac1588120877f2eec2918440824701bc2948419077e048c5dd8b2c877f01a420c85291776280a091c027003210641b28467077e14b40118393072a2cbc614812318a60ac25c1c02300320bbc179811a9633072432a4a7584c6336a536c25d032a017c15d831d03ee19fc6604a6588be0d924f9c25d038a27ca04fc0b50032027a4f9c659012a0dc42b78ceb03f11b7602086588687339c65043178dba0d0c0378069004e00645c18317091612345408a9913e62a941c68b8d152127ce03489f3044e29d24f9c0230032383c06280b50802149c034806d14ca030c02f80230032009452c8a910a5e0ab408d82dd02d20bcc0c182b713e608fc021857314d9296620e8de8862f2e0c36e834300da01ac034805f004e00645c48bbf153e2a045528a6514560e2c1e88527152210741b28221087a37a452c84210a9215040e28317149e0654070822714ea09740fb85c119d631ec670800b026129a606180690046006401282ad13fe046c20e82f3047e29a251acb190392098c041806b00d2008c00c8121023610742978a2302fe28c451a82b706e92efe0348391153d2e265c1806f00d22a62543c315150d2e0e5c1838f00de01ac5c48143177d2e0e36e8b8306852ede5db839317712e3620e8b8c9777009c00c8b8d9bd20d925c1c06f00d6009c0118019170610741b28121023a37742468bbb02862e241c98b8c97772f0c1c98bbe970701ac5c181431775385e06f8b4096330ab429747419632147236ec6dd0e81385633085d519412c663308625082d154657b8143162d0d0e1a1806b16322be21a2c0c5016a10021a1c069141d0ae6034806d13fa09741138a00802712941348ce119be0dfc00983450686335415c85170aa2197a709c40514191b7624086dc9c1f14bc17482ed02352da61c68a8e8dbb1b7406280b5080a2da23a4c4bf0e9137a601180191bd12da603483f3153d2d0612e805f0afe330c09381f68dbb0fcc36e806b168234845b4838f1c1e38466e881431701383e36e8d2116df031405a840517712da606280b500de383c2028bbc959f01bc035805f02862b3c5b7857316d1383e06280b500de01ac2028143170d38362028b429c1717541544b4187e637445a04e0984422c7a703c227164d38165b981431751380e1c78c1698a7009c00c8c529c03003c1bf409f8306027a6ffc4fd084d37f65bf8143176d379e0a18af896b301bc0358b5902822c526a0c3c31a8135de2318d769bab02741e54db9899a089c110849d14de294c544c1c50c110c5e06180c1056e0c5c5444b8f81860304193831694630ab417682dc8e1736e428e416f8e1627a40b78a308e1705c40b589e68dbb01a45c786dd0a4e1c2c6ea8de707260e2c53c841d1b11379e2938dd89bab01bc03480270032379c53d8dd51be1) (q (ReplayFast.packedGroup 6 0x13741cc839b18851376619839d186d027e009809f09ba040c5ac44dd8026051404f41818182008c0c081608783122c26e4317827e28920fac17101a6024a0dec02700321174532409f80d201bc009806b144a04fc5244013818a02d404f8405002505fe251825d01be35641bf800f002a1822091c463083d004e0bf812300de01a40098a7b14f20e2c53f4013824605fc0fa809f062e01bc0348527087e0dd4287850b0782004c54e8a9709061cfc26887468027048c0bf81f50a4e0c5c04f843f0a1e142c1e0837508420cc425c806d00d20f741a280130716120c52f8a95094a1cfa009c06d00d2017c5318aa3094a1cfc3a98683037a004a1e0c0c50186137a1bac06f00d20ab65238a4d071629220fac06f00d2060c5468a97072e2a6a0c1c23b15260e2c550409f82fe048c18b806f00d20f040c182ad149201a45238069071a294404f82271481027e034806b0aa2285c4fc838d14a212341ee81f504ba14bc110809f1b3a0dd22a8c38b00d22932209c07f04ba03542c042ad830605fc5a94183878212040bf8123062e01bc03481990306280c53d8a7907ba0e2c19e8a7f09160ab420989ed013e1372209c57500d2017c011807f01a6010c2c0826714ee024c0b4816d1b3228ca156c06900de29ec0358a21084a0f7406280c30c1e17cc1bf847d093a129429884df1509060e1e0817f02460c5c061806f00d2017c01281f503062a3450484131536149c2a889f1008619441568b830dbe089c0b48a3114e208fc15b857314d519462a884dd04420f2c11382570d611546034806f00d6289406180c1013e13742478a970a9215041e980e10442089c52a8a71038a29b454344dd891a14ba209c06f00d20e5c54b848d082627c4297809f9706027a209c06900de0e5c54b848d0186009406980430a5e0ab44ff8b830dbe10e40b48a31047e0adc5358263039207dc2de82b98ada024a0c1c12302fe060c0fac0230032122c22e8461023a0ae20c1c317024605fc1e0818300d214bc246823b068a10940fa434580d601a451182af871628a211dc39116d107d618b81f5024605fc1e081830a5e123415c8023003210cc09082af09321c5418b812302fe0f040c1852f091a0ae40118019086604841578499023a152429283dd0332031406180b500d231cc34283c51baa05f41498451068a2a3c11d8a5714e607140248e16868b0e2c0708db9152507d6091817f062e0f040c1852f091a15240fa8710857301a459c8a0c83eb1bf40d9869b1baa1ad20c1c3dd0332030c035806900be009415c81f5144627d451682ad0dbe149c1108b8302d2060c5188a19044e08fc4f282b70092287c2b98a1c857301a4251838d140e0ab436f89ff14d2060c17684390106098c4f782dd01a60d120fac42500d20ae411081f514210ae6212852d0a56123c1ee8481016a006420984dd044e35e41dd82b9055a060c36f42b980d227ec5008a0b01be021415c441380d2104c50844dd8a4e137411380691402104e5c1841289bb14b4295806901be09741ba8a0713de294c534804114690dd6060806900be008c19e841305e60bbc36f816113f6278c4fb81c5009201fc09383748827126435d43c182fe048c18b806f00da01ac0348a61143627f452f84250716298c245848d0a5e07d620989fe82ff01bc036806b02fe07d45b38143173907d60fa803d073605fc037806b07821374245848d0aa2194435f46df8046006408d46bf82862dd2328c06f00d619440a18b8a8ca31234245806f00d6194435ec14315e9194629380c300460064012852f055a2e0c08d809f044e05a4518823f056e2b3a2a8c0c300de017c0118019004a2c545d58bc10a4e14bc1568b830236027c113816914622b5c5d2823f056e15cc5cf44dd9ba20f060fa839902fe01ac0378b8702862ef2183c4ed063a31720fac06f024605fc0358dfc82ff048c035838f1c0a0c1c1c7812300d605fc5798143162505fe1e0848d03ea117c0398395071e048c18b817f084a14bc6f48413970610cc35a417f87ba01ac5c28b5700d601b45b2805f0046006429782ad1706046c04f822702fe2b345b68b4b00fe097432843c187260e3c091806b1c222dba1a2c2b70ca507d61c9838f024601ac1a281f4873f088424c430787260e3c091806b03eb2e040a18bb882470c5c03580270032048c1cf81f506ca10741e08307072a137457d430780d2009c00c8365083a10641b380c5016a01b403589f513fa1be45088425141a128c1ff8d8d08721234395852f060e144424a81ed05b90f06013801903ea0d9420e8317073e031405a806b078215441c9840108262bda2a8c3c10032009c0fa806906ca10741cf831700d627d4209c4250e210f0600c802703ea0d9c24881230a4e01a41b2841d08320e7c18b80c5018602d421983ff0a1e144c28583c105ba0cac26f8413141a28042768a1288270f74036806b07262bdc5918b1f164e2d140d181c501b60fd612e84a50d0619521e0c06b004e00640fa83650a16143c06280b5083a10cc1ff836709220e7c06182b505de137c35e83c1072615421e0c06d00d227f42528a12866301ac03481990346285a0fac1f5083a008c00c812313fe0484157802706d2125411380c3004a090c12786be83eb0c5c1cf812307ea0cc420981f507820e5426ec14316350f0621281a30902) (ReplayFast.packedGroup 6 0x35f40ba43f5851e095a1ddccad08210ec606e83b0800b097c00243a987d636820d2c06503490e7e0d18d5086eb03742ab40f787de03da1aac041012908ee1ca823a868b067c6e7433b81ae024a198c3d70c9d0c1e033864c813f0f3c04f41f5807e07d2165c4671ba90af60d582ca855703fc2e5429f81fe3522142c2ef1b7d0926252818083af02040418d60839b325c15241cb8c26003c1bb40a581d202920dec3eb030f09e426d41819a6a15320b0c2f903722c420aac5130a220e12087c4bd0982275207bc39309b903d6268897a818b25e425d89748187071413381f68097039402540c188aa114205ac0d707aa1962053cc590a6902861a485f0813f0cfc1d4405f89560cea024c049072e0d52022c0ff19dd00e60e68204804f135c06584d8804b014403d4019894a15c2009c06b00d2009c04f80190026285c06280b5080a0e4c0358b5a8027004c0a28069004e01ac00c85731ba228a46fd822709e6287a00cc0270ae6027c009802500320e541c78039008a0514053806b018201b40118b57169e2d7c5ae81870a4e089c110819f15922d445a68b4902c205a42a84045872a0e3c01c806b00da017c0a28b57169e2d7c5ae8187044e0f745648b5100fe034412e8d150ada16cc1108b4d038a024c08381d6803300940358069004e027c0098a1714560cc41e080190d4a01144f2401987ba01ac03480b50032061c6bc818114460eec50a833d144e03dc0b584450752332c0ab404580d601a40138025013e15cc1e08a2b06620f7450b848b0902004c0608023007e034c0b88045145a0e3451180a105e60bbc6a7868d02c215ac21c8a150b26365c0aa8445144d0286034802700d601b450d809f09460f742b980c3016a028450c8a89143e0cac14940a180d2009c035806d1436027c25183dd0ae6017c10d8a1f02fe097430484230162194c14f81cb09fe16bc2af81c1063a0af2022c06900d601b450d805f044e287c12e8cd0804b01ac013806901ea28a42b9809f014206f46fd85270026089c50f80e300da286c12e839107a20304011822114320714087852f004a011464082f305de058434682dd142e285421982b702d6064c32983730d35011601380f5013e02840de806b00d228a41c885731bf6149c0098227143e01b450d822114320714087852f008a038c12e83d10492279404a824d8ade16d40ed4249804a02d4035806900be00640c080a3142a0ef407b8a27142e0d040c98ccc804b030c0358069004a020c03f8a1d04922792087c0e307a201a4035806d143615242a08a1714560cc4087849d0c121a1c33f83070d11043e034806b00da286c06280c309be0fd451740f5813e009c035801302060e4c6f08b5a814301ac1a2838f07262e02013c0130282009c00980f50ae6027c0368069027e043c050824d091a122c52386b1147e0cf4023838d1482153c12e852f0d4a0e7c2aa424d804e004c09f837483070e2c54f416f887a04ae22e841e8143043c050843e821f01a4293854f071a291a050c103018a02d40508441083e118c1ff83748143031405a80690a4e149421a818307fe143c2c14027802604fc2b98027021e027c009806d00d2017c0a08a3f149a061c11389e9148200fc6ce812a804f043c2b9809f0026040c06280b500da01a414281410a9e16e42908027147e293425187530e920d741ff84330e5610946f640278282009c06280b500d216dc3844027828216e42908419018202d40368069004e008c00c852f049a0d9c24a85090a220aac5c782dd05da28fc52280a102c20aec0b78690849b05042dc849d018a02d4034824d08661c22126c1410b721064290810300da01a402f8a3f149a061c1dc89e9149637b412683d70c9a068c520860f082516e6034802700320d942dc85830a1e148421e45b98a4a11042dbc48d1499160e03680690a9e160c2518a3e8b071c6c08581090d41153e0348a50850b04fc009410f802604fc0874249849208fa087c09f0726004c07a8573020601a4332854f1bee27a429382270882290420780e3021e0ef46bb8a4b010a0d0435a809f072601a40368a3f04ba15cc6fb8527002603d40228554821f01a40368a3f04ba02d4013801906ce02842488169147a01140e281db0b6216dc2da8ccf0b0617440fb810f050a0adc150831b05b9153e332809f0ae6004c1e8839300da01a40138019147e37dc1138a4101c609742a783671b1a124451e8045038a076c52785b9084a1a046b4454f872601a46fb854f008a1ad22a7c069072627a41de8a4b068202140368a3f1bee149c1138a4104ba038c1e880f500be1aec2488a3d038a153c09385bd03ed1aee042806900da28fc1138a4104ba1556034806d147e017c266849d0442155451e46658026027c2b9803f072601a46fb822714820e4c6fb806900da28fc06b805f02571ad40e2825d012a27cc2b7812b0cc915560e285548d6b088451e46a5810201fc04180c3018201a401180250d4a279c4f5823f05e60582352c081010a02d40348019030235e41dd8a36849b030c06080b500d2008c195852f05260bcc126816102de1a9434d842509822a92358c069148e0e341138a508d0b01fc0428ada8d07098430946518c8612222b9c013020636220c3c0c5016a061a2a8c1c504ba1974049831b0ade16d46758d9b03ee0a8415b82dc89bb)))) (q (q (ReplayFast.packedGroup 6 0x12042d58a4b08721af419381c1102216b42d489f5141e337c31e83dd084a1f4c23c84430a3631a43338a0b0c220c1c25f83a2902300dc069831b05711af652580a10d7916ae21980a101a62e74174831b090220440c981c10b5615b448288151411241618d80d305d212045ce8811032607042d58615120a03045078c6907ba282c1a08d92920b0c6c06982e909022e744828810940311145054905832607042d5856d102b00dc049481181a60c6c24089f7006e2c14195c1990573070415c85aa864f06640ca8af885d32bb420e8433173a0ba40b68171143e0c9c1e042e9883a0ba40b8816d173a10cc50f42e988ba0cac2198b9d15da0ba420e80a1102205c418d881490db050c57d48158866292c050841d102a28140a18af0902b1af4500881507ba379c507481584be019c0cb865a8d7b1af4504481182da05c4047831b160a27dc5688b0303320f740308395160e2044113865b15f9204612f822715f90ba62a4845d08723204174881506ba204240ac171102a24146d8886c95ff02dc064840095db152458442e3853a0b8a50fc6d314962bfa500caed143e28025cec54908ba0094076848e8b17071c2c545c7956a2abc2e38ab2971f04fc55b4b8b87721002262c4c50929292e07f8a4a824301340904b85827604e405b8b83803a01ea1bccd5906f22e060078955802a19523f1c7e312aa06d43d547e3837e06cc3f14b7f8afa08b25b7c0fb02712db60d5813a96d3325c65c4b6783da12525b2c4d1097636ba5aec30b06652d6628182db0996141c2f6822e96af01846914b5387ae0d041bb4b518346335a576c14502862bb259fcb3f0be92d3e22b8450969b150c5a5c2ed1a7d036e06d80768cf319e467d4b4985f22c8a5a2cc13094a30325a0c515087d2cfe2f28b22967305446884b27852a2a72591c29705c5109e2048426963f116c0924b15871e30ea589c141027e2942209c2eb08252c362a48dca86ab03541aa415f88b6057a093c063024d11c60318470961712946d18cdd03f52c2622e848e93cf342414b89e695ef06cc54a4af585e62872579c50111e2232446184c10a2e19842ea845f0a8214bc3ff82ef05e6212c3c588b3020e33fa575c04d00f52ba61778d7e95cf043467f4adb85de14ba1b2c05906c92b5e2788324959f32e4566cc9719fd2b262a0852e95470a5c54ec10719e92a5620581090822327465c45f78bee28fa144c25704aa0a241214a8f810e02341e44a8786ba124a539c5970b0e3732536c35b0925001606a8004943f051409f8a1e94d70bb46a641e383c61252521c059024129065208964816b010c05a46d38da6290c6e98a0294d30d741e54a6587de313a52cc35b083d291e0468a46949f0be4426415f82be1142201c0b70805292e0d381368677010c19d4a47869600ca0adc15b0311290649782f911e928fe17d8320943729cc603838f181102fe22d8a1b08a20ecc0af80be945f05742284a21944228ba454c2fb115128f66228df3189528de1c8839d14f528d61788d6689c302e405d84e094632a046f78b78945f240c18188c0945310342398cb0944f02746dd4a23838a3312510c2fd05f622d250ec4611b1d286e22d844e943336b428c4a1781fa062a50ac2fb0915025e04b818a94270bcc04e81e904a9281e5c08a2307262dfa4ffc349070927f611a804f045d077e0ef82b093f70bf418f49f99bc614da4f9c675171127c6239840d1a0214d21fcc3fb07f203321acc291019907ae1ac841e83bf077c0f580328bfb17f42b54645852a042c15245399b0a14e2243c645090d27be2ee85f78bee0a924f6c5d50b1927ae00f802d024127a60378c7893cf042c6a949e58312062c029812093ab0a546d3497998b6146a4bac2790a8614f2201c0c908051d76282843a8eb311bc2ab418d80aa063237ec10b0df91d560858daa8ea7007c01883648e93078424c4747898221ba346c68d07911d061ae834b076516e623485b918a119be237866f0a691ce627e87388e7f0fb41c0473b88de029a39cccaf083d1cd62378cba8e5f11b42ab472b898225da392cc3918820e3c54f47219b661ffa38ec1b502e9156e08381b30ab5073614a8107039a05e238dc1e109291c6606f8a8880b7115c02d8057083d1c5617e8cd88e23042c2b74709884a2b0a383cd53082d129e1b9851b0cce190425346b18d62146a381c08f02f51bf66a98d088df318b42c8814685470a5415146e9821a15ba36fc281049d156e17e855a8d770f8c1d946758cea19f235ac1e9049d1ac614a8cb48d4b358c0eb46a187c6101234dc07b046113fe17584fe8d23147433085d519fe0a9414a88b28aab155428d468d876e0f8c1e54689836a1e92343c1b30b951a066ae85e68cff0bac092466581fa046a327c1b90c9b0be46ca45cb85fa36522c9c0c70192164a2dcc6371add16de0178021024116d6689851a8b5f042c6814593848600c41db45838976145a2b9c4c10a2d15c626884bb18b9058e0d380ff02c515be28d855f8cc20eee2ea86250775156e2ad8ca08847132c211455d8a4e290a209c28d0825155e26885348aab382c33045518212340a2a7c4090ab9101e24484070a39153623782fb0372361a27fc28d04ad1366263849489af385428d41f183e21262245c4d10a6d108e0f4849a883307a424a441383d2095a1ffc1b90912) (ReplayFast.packedGroup 6 0x2b042598ab100ca06440638abf067e0fdc30f861b0c06184c024826304ba2abc559824515692bee01a8abd019202dc1c1873f804201ea061c49d006a2af40c880c90e7e0e0c6bd8349157e2aec04280c28e7f12cc2018ab0818700f45ab403580222b0401a8aa9155a03841e881a7155602040c884b3156201940d58ab904ce184c30d8ac30906030c68e89e2818712cc558806500222b0401a8aa9155a03841e881a7155602040c881ab1572099c6708ceb19be02dc061807b056e01445c28abb084217361c58d1a806b1c2401a40c389662ac405b804f018500d60088ac1155a03841e884b3156201940c8814313c6173455c81a91556020401a873f19c2337c1be83910df71bec562473f89662ac412e8ab5155a076e0a181da806b2ab40a189e3096600d455846fb84562e3a2e6c01115822ab41e880e10286278c2598ab104ce003401ac4a31685004601a8ab50022076e57d89e2806b02dc2598ab104ba1734562801113c601ec0278021006a2abc0e286fb03f2076c2de46fb893a128c6368abc82df0f740b78abc8187030c55745cd802228ac4f140118022313a0b7c3e107b22b1c55f834d00bd004637d8aa9155a03640d38aab01022b0c2598ab104ce004456280650322032455b852702de2af41ee86130b9a089c2df8ab4802300440e1c0d9155900460e184b3156206440088abd09460e541bc840384ce313a008c4b315622b0c0e1819108062afc04280c1158e312c55c81a519d60044554842f0e7e00bc3e1cd43156d004613382bb0ca607dc24e80111a56357a35ec2411565100e1a680c918fd070e06480b715860f6455f81c307362e2c55d41c381522b0c1ee8abd0386158c1ec8abf069a01dc01a803d157617bc1dc8d8d0805070e66780af09662ac435e849d14ea07e455981c3018e090a35ecac307b235ec55f44b3955a31cc0c88143018203645548ac7156e06ac0d382170412083c55c8aab15862b145578ab504be020401d84f5158212cc55e839507ba2d5a259c4b3085e0ba2336c0df15590ed65828ac481832ab42d987c3158a2adc060826b842e2ac2060c0c90b661f0c562814315522adc293816f157a03640c8806103562ae413581a715560204058860119c233ac66f8ac30a6619b41da842101810ed635e837e81832b0c5558191019210fc21e8481018211ec2228abf076e0ed41a5812282df10bc6ab816f087d19b624e84a50cda2af23e1cc53156230ec1348191155a036463c87c298a7314c55b4c79872a0e6c1ce8abd157634c45604c77884a0df2639c58913c531a637d89e298b72ad462cc20f156d314e10784eb1569313e55c8c4b835630ee5568c3782862aa22c4c215156d07f61138ab6801b068403182bb0016338466a8ceb002207f2005c00b001a16225dfcac70b670f8456144ad895a2b1405d80b7017202cc2d989e301da2efc56084f5156916ce0e384b3157a12b456280cf00760e5403b856503b716cc0ed4c3381de304e5d28ac09823050c604c135155104f621084250279301e0cc8aac97872adc1048aae977f01a407580cc9777065c12f86129773020c1328ce0974b0f4c5614b9f956e0b145544b9d87222d0e5158ac4967f09741e8806701c602ec1f58ac3157e021455681990906184c30d8b3f0716009455d4b3f87a20fda58cc03b160504f609e8aa8960f0f745614b0584522ad2581c0dd00ed2bf655a8afb844a2ada57cc2c5156d2bc60418b1895a32bc4124c0e304d20e4c12447c389422b443e14af193c62b5610f8ab695a3000c0068cc6947328e45564a9381fe2906555819f158528e60c9829f155528be00c8abc945708ac55b48ff9ae22c8a45ec8eb12b60be449348b1916222f418188fe91630bf417d88b0807300e411b47f1944229023b1c93f0f520434434475f8fe21d8c085875e8fe3041c08487f0943f116c5174a0f9c0a29e23e1c2690aed1de63e1810b0ef1282e08581090efd28162058ca9088d22be17d82fd115d28060768aea91530bf445448d191a2245417c894093f30e4c1c58a9293ef2a7c1ca8c4093eb06e465c4815840608d23a7c1ed09b10f1e2058109082102362308ac8810f023404383c68d832e9c0a18b708bef0a5c2fb44dd89720e5426e40bd816602f43a786c1102a0a4a3a7c74f09721062360c74f0d82021c0458db4920b10741b44815810e022c36082eb15a907c61b081f090230bbc0f2824e8fa70bec4fc8a3e820b0a6c08282a48f630bec59f8a3e8f5f339c15146df84ba07e235ec01503f119763e3810b0ef916b65f48b7b0576304218fc2f918aa0c7c11c86de8b570bcc69f45a98a4e348225fc31d04be197223cc46d0a69117607e84508657119420f432785a20ac2124c3df049103460688076860f09e412142e987ca0e1a126c041049a0d5201fc41d007d0ae6016811a81430bb40c5403f8142034c5ce82e9007e120418d813f060e0ae41958a2a8573028406982e9007e120418d832703260ae2193c0d3173a10cc52580a1060e00fc174831b09020cac51c4307828a02862a4845d0142123a0e0cb4307262cf2050c4330142064c0cc832714962c12050c0d3173a0ba40478a6b060e028401b831b0902070465f85ac814310cc507843901421ebc504842513ea292c4fb80c11b2e28043d8430787de034c5ce808f14d610cc174831b069e)) (q (ReplayFast.packedGroup 6 0x2d5c307849d1c01076e10b8215158a0e544f1417f82fe2ab20c9c02d010609120bfc17f156a02a40ed8aa882ff02a455481a300162af4212819313c62ab40bf86fa83f712940cfcd5917020dfa099c00b157a02a455480f3004600a400680cf0c06033456083e315860e7c55f410198ee2b0a024c0a9029a0402005c19f026602a4554803501522aa400582bb157202ac0cf849d03f6099415b800d156e01241878ab4809302ac33681fb033e12745788ab301522aa400582bb15720124132c27104ee2ad4559866d15e107ee0c989e3001602a455481fb15720aec2c48ab083f7064c4f183cd004600a400681fb019a09fc5df41fb81da304a0cfc02f033e0e0a0dbc0ab0bda2acc0418b56833f02a4554801d017601ec634400b81522aa405580f3005e002c1e683e907ca2b0c55f8ac1034602143018cd508420e140058ac301522aa41e681a307ca2b0430180ab07d22afc04280630afe330c1f68ac7093a13a456284af03f62ac2005c01d00162b040c98c6b13c5064e0548c3a80172b0c301802f070612741c0842101522aa405580f303460f4c66a800b026712d455840ff80ee001c0fb40c398b22ac2060c2bb03ed02a605580f3005e03fc555808101522a4c0608ac704e609fc13c827d156a2ae45598ab10cda0b7c0328ac307522afc1a283d90b29030605480c1156a09b41378ab31562030c2de8133093a29d2099c0c30b7a02a40608ab504de2ac41368ab3039228bc05480cb005e0e0a061c0ff155602a40608ab504e22ae41368ab305be09bc55881c90156339468740c181822ac407f8aab015209ec55c827515660b7c061831d1559030e336858b09d6030a060c66d15860f84549806501fe2aac04080ab19c2337c2bf8cc3001a030455e84a50032194c00a82b706fe108409d40c18152032c006842f19c502a60548abf036e03fc0178da0815309945638029004600340db80cd019e030455880ff155602ac01683db01522af42528aad03262bc412240a9836e00bc1c080a90a62099456383db0052008c00681b7019a033c0608ab100ca03fc555808101561084561819f088a02c4300847e815300340548ab9057a04cc18c42bd86622af41328ac707b600a4011800d036e033406780a91572030455880ff155602ac0178389093a0af2198c265158e030455884a50052008c00681b7019a033c0548ab901822ac407f8aab01560f5c15ecac30102067c694865284cb00a4011800d036e033406780c1156203fc55580ab005e00b4561819f1b422afc1ec824315662bc412cc49d09b506de0608ab104b20f3403280ff155602040558265157a0fa45618abf033e11142c085c3036d09960608ab104b2012455983cd00ca03fc55580810156099456383eb15862afc0cf84450af109961e680ff155602ac56184a5033e2bc212cc0c101fe180c0ab8ac107c6114c12c82638386278a12ccaab0c062b041f18abf158611141f28ac7155a061406f8ab504b208a425b4259955a2ac43018ac107ca2af425281b10fb106de1e683a6815303fc55580f3005a02a40db859904c60fac12c8ac284c706dc2cc80a902ae03fc55580c1156200b4131849d09622af4122819d015603cc01782df15e205641eb8443076e2afa131c4db0151096655f834505be09120dbc0a901fe2aac0ce808101560304558806502ae02c41e685c1005a136c24e8a750489055e0118029001a033c30180cd07ce2b02054c0ff155606740798023005200345638259019e180c0668ac107ca0f8c55e8ac3157e14cc22280a90c2e0cc2054c60315822b0c1f18abf088a02a42cc860102ae11ec0db8aac84b32b1c07f8aab033a03045588065010202ac13185b319c2337c12c8421085e2af4252895506fd09660608ab1005e096425283851579098e24e8ac704b303fc555819d01822ac4055802d04862acc2d98af081832be4060424584862aca060c02d01820812061cac5041a2aba060c00d0a1e04ea055c0ab01822b1c1308c5a818302ac12c80f3005a03041f383ed07d62b0455e8ac3157e030c10282b703220914554842516a231f45a94245805a02ac12c80c3059e08120c8c393173a278a061c0c109aa12741f58abf15860fb455e80ab04b203cc016800d04862acc1328ab906320af415b839f155103060558259004600a4016800d019a090c55984db095a2f0a055cab104c62acc12c8049805a090a022c25907a6003402282c1155604ec210842f157a0e4c0248abf088a2d4c305860108fe14c418c404999de00bc0228049156a0ea45638269041e2ac2024c26107522b1a01ac1a3158500461398cf0801b2b0c05589e3009200445608603006a2af42598ab10322032405b83d3009e01ec557802100a20e0c55d849d072e003454483b4815701240088ac1006a2af40648399073a2aec5628c6f09560304563404980222b045d2840313c600445608aad1586120c30180c3001a12cc5588191016e013c03d8aaf00a207145448abb0caa2ad41348229158e2b141228048801b00445608603006a2af42598ab10192021404080ab157e2aac1a681a703522aa455c800d08420e02201caad0806020455581a7186d100e2598ab1080600445608603018612cc55881910aed180e0708aac818712740618afb13c5091601a8abd069a12cc5588267157206a41d440498022) (q (ReplayFast.packedGroup 6 0xa4419c41c3820e042c3cf41bd99f20aa40dbc10702161e4a0d2c0590b6e0da20cfc031092a0da20cbc7790212041c43e419387b2364a0c3c18b00a606220c0c1ef093105fe17781ef056905be083814713da32820abca2111e904f62368486821f11b46d28448818b043c062410185f2036a07fc2a3194a2e22079c2ef056903c61af812281b706cc36540c385e6062205ec2ef03ca0c9a057c45f131102b60178021023502ae084810b0ee902a604587bd020e21da045c10902161dca036c52d066901ae2a482ed066901a6289843e808b141c21f4023821a32dc20b401583d21362006c11f0da5002e0708d3280130154523400380460024067806913c60184005800d00da108400a80ef15822ab40018605008a30440ab8ab715620b042178ab9157a065c1338393039501160048c33002900d6241847c8007005406185630012005455680ef158201b4210806913c610bc55e8ac307a206640018267156e011455c401580da00d455a80a91562097403684210156158c3028ccf011602b403581f9002a0dea056c06901e20022045c0ab0ac62ad40548ab104ba01b4210806913c60e4c560806b01162b0a055cab501522ac40368421158609741ee8c0700070024067806913c601840cf806b15820e4c00140a98016003457c8134800715ec001806e81170f743028009019e01a44f1806106fe003c603861280db002c0068136806b10bc55e4029807a0e6458140098012008e554806918d100260048abd00161f0a004c00b001a002405680228013002c0068009056e302401a8028801300a40048ac100d2278c036866d01522ac412e806b02fe02ac5638181071e2aec0458b0b157e0f8c5c5408b80160034210812d015d00a6005800d004700a4011808a80d71294035408b960e0024560806d01522ac412e866d033e07ec035c4a301562b1a014c009158201b40548ab104ba01a44f1866d005212740358ac701562c1c0bf406b80da02a45588aa904ba19b41ef870903f500a6554806d01522ac412e866d00522b1c25283df03f61d44097865280530024560806d01522ac403489e30156128c3a88553158500261b6806d01522ac412e806913c619b4006824900520e4c1e88ac7030212740048ab3011609e4066806b155200d4079806119c22d5c2bd8ceb000e04bc0fb400981522ac403489e300da0924563836d0052002455c827f017a00d4554832f0112290205ec0a91562072404183d100d2278c1c9806d04ba19b4030800b001a33842bd8ceb084207dc09780ae801302a455881c901060f4403489e3072601b412e866d00c2002c006800919c215ec675842103ee0aec057c137155100261e8806913c60e4c03680a915620974005800d03422aa405781f70b8a333c2b180db001204dc2108d38815f068455482b7147102a603489e3001600345568157182101b60368ab480930124640840480df0e4c581406d8152030c03680bd001a12842518ac7157a09cc4f4406d80d2278c07f806b00da01bc55481c315622af41ca8ab704362abc0e2803b00ee158c3028ccf03f202bc08040ff81fe2b1c05e8069001a04f4558816f1a5a0334559826304e2020c53a8ab919d616cc0d28ac2827b03fc56380bd00d2278c0068d2f030e2af41038aaf038604f20c3c26f017a00340c34191890210fa09ec06913c60e5401d83cd0016003403b85630c0a2b0c1be8c77173e04f20b7c269017a01a44f1800d01960f340b7817f157a061e32584e9158105fe1ca818082df01a413140ff817a01a44f1800d002209cc56080cd0c060fb41f58abd157e349c3068cc3172600ec5578207156229d435e406995fa01a40bf8ac680d328ac56280bd00d203fc56080ed001a05bc1f280cd0cda0a04556827904fe2ae418e8ad50b8d05be07f8ac101da28ac56280bd155a01a40068abd02de05fc56383e7019a09f413c827f15622acc55c8a7519d617442df417f945613ac562416f81da28ac56280bd00d20034251849f15622b1c13e8cf081ff28ac27a8ac480532af45588029155e05bc2768ac6805309740338603079a002c0068ad1158e0fac55f8ac3010a0d040c88c0706f215fc3098ce10946330c2b18cdf158a0ddc09e82b701fe00a20b7c25d07d62afc5618191010a180c1e68b3f13c600ec6038b5682af050c5cf4133819e01da079c1bd010a2afa055cab7158a09ac56280a9156a2adc11589e304ba2ab43368c3707ce01940558ab30952061a055c0830016003409a8ac3056e05bc0cc8cec80bf0d2402f40a983fa2b12024c40108be1012011c421026d004607780108017002c55e8b0700462b0a014c22313c5008e0bf8ab1004619b462d402380922aac0118029056e00b40bf8ab104f608140798ab3010612740548aa90346002c55e8063015616043078c7703b62e3c55640f38a1233da014c17f1562008c13d80a91552068c0058abd084a02ac079802919aa020c0e88ab28053002c55e866d02ae04cc55a8209158d008e0bf8ab100162af40118029001a06dc0c980cf0c0619b45608ab5002209bc56381330413127c1098ac483272ae40058abd01e602a455481b716a2161c0bf8ab10346109403180ab19aa2ee45598275032506de0bf8ab101522aa40d1800b157a109405582b718b22ad455b866d042a08240ed89e3155e00ec03b8569036e) (ReplayFast.packedGroup 6 0xbbc179819d036e14b40df8297035211440a68b490bce32542ef82a5027e35d20d4c1b30f11058617582ef05e606740db80ab03f614b419085f50bca0db459140ab83f60bac17782f3033a06dc18880ab109a1dac17d8161109206e43b583ad108905863b58845086e047c12440ab83f60bac17782f3033a06dc17c80ab1b2a0d140d9877e815707ec17582ef05e606740db83110156220c3bf88a5086e047c5058161112d02ae0fd82eb05de0bcc0ce81b705f20c4408f80ab086e1df4124888081570bbc179819d023e07ec17581b705f20c440d488790eea06cc0558b1083530bbc179819d023e07ec17581b7062214b41bd83b505f206fc51f87d316aa06a42fc8ba30c8613b424443b585f206fc58841fb85d60bbc179819d036e0c440fd886b10821dbc4308303076a21a421b811f10ca04240da8b10876b0bbc17581fb108221ac179819d036e0d16296851b068a1982124c2dd02122ca20fdc2eb05de0bcc0ce81b70a5a07ec17582490a0a2302124c2eb05de0bcc0ce81b7049210dc4b28a21076909262968451029a0bbc179819d05d606dc1f089410f56042c3f18acd04910f8617982eb19e6179c64a81c319fd0f5e2658418876b0bac0ce82f305de1d8c46082970a5a11440a6867305c507ee0fd87830dd222e20fdc51b1b6219840fd83458bca0db467941b7836e229c47c884f0f1e043414a811f153a328448185d9086e23dc47e81b507ae2c3c2938b1a836f0c441a281b710ba1db442b8853107e0bf40dc83ad823e042458841b78622047c0db83ad05ba149c1da88b71246242c3f18ca116360f5c2ec43b5836e0ed45888b1b115222bc1eb85f915ad0f5e2c7864302960e7424443b5837e06cc3cb43ad86222c3c59487e3037e22ba1a2c311086e0b741a2883f115622d41d4c1b70add0d161a2885d0eda1a1c42d4345823e0a540db8b2905fa0d14497419d886a06720f8c92512b234344ed419d8a260bbc17582dd0a160bac179852d06f607c4188819d06f20e7e5948ba7027e2dc20cec2eb07520bcc296837b03e206740f7839f06220de411e43a9932207c6296831d05d60bcc0f8841d06f60d8417784350a260b743a080bb074f01ec36940c1838a07f406041f185e60bbc29681f1083d0e7e2968389940215f41e5413d827a25440d987e083e307c422e811a87070d3c011437f85f615821bdcd4b08a10de645888bc86db0534228435985f62c8a1a2ccf510b90d061818cfa84cf0d844c840c184ce030219ac3dd18ed0cc61c889f8833b0eb422740bf805a02fa002c19d00090cbe1ce8b18865b0f442e641eb88c607aa193c4550eed034601b80d086470fac692431d88ae113a18cc4cb16cd0a261758288817f007405f430d861a25d2187c349083d00e601c823485ef01541a583bd06cd0b7e194832d0a5d08966fa8c1c835305045d38225148904f60da81bf0f4d029e09e88a10e8e04f445081a9112a029c43381bf0a3a19a432182de827b04f444d87f710de14fc0d4889507e6005444f8027097a149429f88a309a20bdc27b8281099607a42118c4d1a7a08da17bc1a9112a029c43386570c8635aa13fc46f1bc904f609e887484ef0be413f413d827a31943fb413d91361fdc3bd81a9112a029c43381b910de0fcc24486470c4a04f4444843510fe04241e383ff111a05346cf413d8352108421d835d0845029e0d48895027a222413b88a308de0c3c4508747014e09e62728c8e84ef21d413b846708b2118c3bd888d10fe216409e88890352225459c86390c4e0f1a09ec30f11421d1c287830f1142227c28b865f18ae216409e884b16ca142c45141c985da072209ec89f061e228409e877b10ea06a444a86d50dae0b4c18c8543114613442b8847905ee22343e08a1f04f20cca18cc2d3113e0c3c450813d0ef60bb428688a30ae20bdc19a430f827a1dec43a82b588ce0bb4092413d90ea06a444a813d0c8e0c3a09ec2b510fe04f445186250fee320c22c83c711190ad609e88a310ea118c13bcc830fed04f609e88a1056a0c6209ec2770632191c43a85a1035222540da813d111a1164228814d113605d408181091aee21fa15ac6490cc60ad218cc1a9112a0c3e0da82df89120fcc43742bd825e0a9a15dc1cf060d0ad62b9886e854f0c0c14e867884ff0a7464f427b88be2b2213cc28b06b109d62f783c4835306a444d87f7002a227c2a088a30a8a22842a488670ae20bec42c4271836628fa134c1031b1506a60d488a104ea228c3fb887510b209c4632886704d21dea0d4c27110ce09d44518437111210e443f87f710ea216417d8c650ef606cc0848cb30c4618b462b85fb035109de2688503113d09c63fb8271190106a629b84e7064505960d4816484eb09d428088a084eb09d4286884a84eb09d4285888884eb09d4267851b0cbe18bc0978277085213e44378747094e142444f427790de0dcc44f889b002a1fda13ac53d0a16142444f85830cbe175c44482f7193e0a7442c427188be21d2136c1090a9d09ae0f0849684d306cc132c51b1a0e28fa131c2eb051a1ad2124c10d02e9091626889dc847b1b0453b422b97662df40a18a8484130f9c20241fd8b7a15b41aa41fb928204343d541a5883a06920fcc083047907be02c890482df06d4097816e83b70a5c15341cb97362d8c0a18a5c8293018c03081488393))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac00a84478982204a212c2951b6d108e28a843c882b02ec149440b8a2212ec260897a880f11842a48c9288071c4440e44019b22290c24b4113822605fa1ffc395072228321fcc46913990fb622a852e814700740514187830e028c0504119809a107a089c11902250fae5bb814314fd044e089803287d322745518926875f1a5c2b74327889e0c9c58683af0d750f8e27784e30cdd0f8617983db813a119c0c543cf825e19e21e3c28d16fe13fa1dac45f15b50eb61b4834b18e90ea613b880e874b0be41ac4383850e0a3c066427d817209f434d437f82ce02821bec269194108be119837b045d0146119822f00a20dee075807a80270a7c0c4400980260022008c01300210dae00983f8819b004c0664033802600ca1acc1b3020e1cf21abc2ed163d0d4e57f8dca868b143c21f41df8026077a19ccca709110cc607d81368027004c3864305871e2fc2180c33d06a50b8e2a482ed06710b861c78bbc852f115c20f4249811a1102122c1e5146907e614a86fc831b0bcc1b5416d80b2063207bc0f715422c5462140f781ee0cc454d400582da0012071c1f915c6038c56e41f981aa035c5fe41db95ca05c45d841c787be0df204ac3cf07ee342c04a41bb8c0e17fc1ab41af88c2030a0d4c3eb0765053e1968d551a89043e040867081bb02dc0648404811f09144f0408b8cea122a011c10f0a0a0bcc3f6808b021e008c282808f035e0374490810705c626f206ec08f021e008c28281af029e144c14b810701ba27bc17c88e0829f008c282810f123a023c0d7814f052a144c45a414f820e1bd40dc82a513de17642ea858f0b4a190c2fa817502f60c940a780d504be2424655814b08d601cc32c40dd820e071a047c1af021e022c01182f305d614b406e88fd12921e8c4a98151086a24ec573810d0816174c2ec86350b4a18ac6ad8d65082a0e94047834f079224d206ec02305d603744a580dd00460bac179810f129e10d449c88fb0f4206bc1c1842281bb0bac087896101ba0bac21a893c81bb0bac17782f3035e06a421081bb1b5618b431285910c8e27543aa862d0b4e176c0858cff055203743c741c7959a27d20deccff0bb216940da8cb883630be42ee41a9821606c2087c1af03520a5c0878cf48353022c48f81af021e0bac0de81a909ae229a0d4c2f3021e06bc17581bd0f1e108415b85550a36198433485a10b1e190c06ec1b50296051c0ba817b0912037401d81a91b9906f617981af021e06f467a82950a261e020dec1b90b6a13c40dc81db0a3906be17780a6821f144c0e381af05de0bcc3b581f9108a008c42382eb0116210442481b9037a0544205810f0a1621320fcc2ef038e040c0d7889b1aee144c42141c7835e0bcc17581c70a26041c3c141c7838e06fc2da81bf0a36076e334864309e612220e3c08b05e6042c081852d020e1efc20f87df06ba1eda0dec08b05e60bbc17581bb037a071c0838796838f0bcc17582ef037606f40ed84c1038d076e0838790838f14743348643037e041c24483f30f2106f617782f30116215c3b68851037206de1f984c1080d06be17582ef05e606bc0dd808b036e1e5c0df85cb0a161e720dbc2eb05de0bcc0d781bb056e022c0838857037236542e5850b036d06ee3c78107109d06be17582f3035e0a7417780a7153a1e9a0d7c2f9053a365409f8da882a7282c3e48107110504160ea8494815707a44c8408b80460bcc1778437086606bc045810503b602ac3ee81fb0f8e06c43cd40ab8a3619842ea81bd01560ea43c940ab8a3619ac2fd86610bca175414b82fb19fe02ac132837f1a1a0b844bc810b0152054c0dd847504c2071c34a81f883b71df43b6851b05f619ac4bc85fb09ce3432082c08b035e10dc17784330046108408281b303b6092442d855110a909260d98a9504ca223a0edc88104ca214a082c1b3020e17dc0ed855b05fe0c0408289130dde243c28d8cf50b6a198432f866909fa0a6c2d0863718ae163c0bd814701aa11c466a853507b6111a082c30105fe156c08381b30bee15bc37b8909123a36ac311862d18ae16442ed814b028e041403a847119aa14d41ed8a0483b7041c0d982491b2a0c8448e85f50c4a36aa045c1af086610dc01182ef0116076c182810d0ade142c4978af7138d0c162858107122a267c171ccff03662da2124c1b3020e36544898acf1339076e0ed850b1105076e0ed850b10b9076e2858af71121022e17982ef0116142c3bf408b85de10dc179843300461f140ed87dd0f2a022c6d841db83b60ea43cd41db83621c440fd41b1996e36aa0d7c433086e008c17982ef05d606bc0d8879f0f521c443b741b18866029c0d886e90a1625020d8c4370a1625920d7c2eb05de0bcc12481af10c621842a88868835f0924171894f127e07ec481870102a2102c1e38a950c4618b40d781b10c6a178c2d385db089a11245918d6503b60f6418286dc85c709240838db10ade23e2124c7a10f3e1ea42d7876e83f719740848107110106de527885c82af041c0ab41a98b0a02520cec2f905c5058658d8b1316bd055e0d985f68047144c01140ab8d020d62011c50b033a0bcc17782eb036e07ec055816105f20bec3c688d1021a15bc0ab8023069e108c1bc416185d60bbc179819d062214b41bd8161086e0b7408f839e82c3058417582f30fc6058405581fb05d6) (ReplayFast.packedGroup 6 0x77635083c883b30c64574882c800f076400381dc84df27dc1ce8df3153108ce11b826f04650fd6009808f13be257c5c488ee874f263c4b54345802620e2140cae905010ac6281834485030a04158437d819610521bcc0eb04ad0c4e06380b70525050e5418bb102862dea16bc31305ad0c961c58c3e85af0b5c41681e5190d06066238181154d0c7e1c78bd6860b2f141c98bc082c305840a2886c85e30e641c98c0485cf0f146bd80f6855f00bc1b442a381b608aa147c46508ce0d8a142cb13145909261248a5c833b281c0ce82af14490a060f6882c84ef09dc25084a3184509de5f0849f17d509265f0839317c9060e5488183153107be18c882c83bf077c0f74245882e207211dc10101ba3224202422594aa295c1c58a5283df298c52f838b14c1077e0ef839907262fba0efc30517e506c6537838b14e103de11d80f6833b0e641c78b8683030e4c62640f581ea06041ce839714f106065418399183104962298124822708940898e0314fd05fe1ae83fc82b707140fe86de824b2a0c61483931841047620d8124822737c41c58a788203032c674405980b207bc017811c81eb30a453f839b182d036e07a897e8187157452840af8d2e2c3a046c1390da5004e22385150202004c45f851d0cbe19ac62b85fb01861e2c0d983250ffe0a04011808d002a23b407982dd015e2bcc06d40af917e06cc3ff81e9004602bc17388ce81e700540f482448187004c223851d0cbe315c28a80c306f223b447488bf0492036e4798a151165030e00987ff0202004c47488bf014e111c28e866b0bf607a406188e508661c4446740c3837e0c94140817e815f0a140f280231b8e044c0c0835b03be16a4079408d91d2004e08084250026023428580db107502360098425088e145c33585fb0cbe315c33085e50202008c046837903ca056c0ce831f0f32030c4888551015e2b220cec13d0c9a1e64173891082b704042198101011a07940118013084a04f40ad8d730f7611ac079415b80260fd2046c1010046004c21284470a2e19ac2fd86610baa145416e80a7054632840ea8d05086604f41928281011a0054122408d888e145c33085d508e1004e21284470a2e197c62b8101002602341bc850b10120be4419848b107502360098425088e145c33585fb0cc2175408080a703620bc2009c425088e145c33585fb0cbe315c33085e502021454011801306f207940468249063e030e4948b8d1259023600983790202109422385170cbe315c28589d3171a276a009c0130202008c21284470a2e19ac2fd86610baa145416e80a7054607540618015048a0a044fd8441011a19144d440c3888e145c33085d502b6029a009c425088e145c33085e508ca004c13b8117124a06740a680c2802711940808023088e145c33085d50a2a0b74053837d054632840ea810300260cac4c8801506c2091414783a6884b203422385170cc2175421287a71b66029c31281e512b2125c49e8109082e0d3c24c449783ca35cc49b44258a2a10941bc895d12b209244b18b651201109622385170cc2175405389591942109449b81031aee24f2178c645103906c6219882b03622022173c10905cd092613b82f1049111ae08182e6885328041d4c38f15050d4e084810b0ee10406080842284df09bc102417f831a23220adcca1020611aa080c10111d21ffc082835d119104160f4849882030404498817f0202111c28b88030cbe175c1d4410182fe040408284470a2e145421482dd014e1ac426b81d5020620cc232882d1ae629641c2882106e610fc0978b7502b604ec2958352885320b413bc1ed146905fe0bf893102fe111c28b865f0bae25bc13b8906848b093c12b85ed16fd05fe08082f3020a111c28b86610baa145412282dd014e32840818d8b132626141b9812f02b7119432f862f0cc21754214873913fe2dd409c815b02750406080817f088e145c33085d5095a029a0bfc10102fe07b46b9881a82ff20b4080c515087e05fc08081e9020a111c28b86670c82029c24b88c30f1623b457988d706e62a7447984fb0c51125e6b98b270f7505fe0808181083a05fa089c28514da078c08944718fce36cc053410191d2111c3f389590202249204bc2eb012d00d61e98034817f00bc05f419f803e067a0f8c0df1775002e0cc800a806b066401a4105820a23a4263801508e104161bc80a703e2125c26381050d6107c60f88422895f12bc0d9868912a112be3d281bf0fbd07c60f8882d098e11c2256c7210ecd07c628a843f002a12bc22383790a3a12b40f8865f0bae2bcc08387d10f4e09dc3cc44af86f2005444d44ad888e1a4405344a9983230841c58c2887eb24943f3895911d2193c4e5409981320fd2253c1b31b8511fe61e8c45071e2a921bcc4a708fe0de223ac25704aa0a1c12143798a1e11d4253851505de0de413d843e86f3129c05e801503e3111c28c865f0cd6315c2fd81f109ce0de429b89da88eb11d4253c74f1059036e22382fd01b61d9a057c455015d02862308a6b01fa028224bc82d132209a426b4487851a206a23fc2d715d10b9e28d85b50cc20a042d0870304ad0a7614e82e688fb005440d4479836a122223ac0151321112602b8032888f145425c8449018a10642234471950e206a235cd8b132108ee26e823b151a0e5c54b4453946e29fc1ca8c1c8893)) (q (ReplayFast.packedGroup 6 0x3b452e806101d22b6401b807f173603bc5ed80b7039605141b08b21066210bc185837f0266158c0f882cd17b90dfe0768a5d1736072c05b814516420cc421780fb1b8210740038a4286d70cc4590436994ba2f94124839918de2f7a1b0cb9b14ba072c0a285c916410c760138c2e84d309a4385428583d2012a0f1c503050906360c68418836b07a40c681b500460c7421d41b583d2063424d81e30a5e0f0c23a418d83d235cc265844118be008c21e415d98ca0bcc1ed808903d206340da815d06c20eac1c1436188ce113a0daca1305e60f6c6c580fd02ce02dc0648593144e12340da434587e616e20dac405144d05ee0838db3036a05ea19fc3d307b2312213cc46f07c609e20c9c007014d024e19f81930bfa024a193c41d14850ae6003889c803f007c15c42d185a20c9c1ca839114990c9e5de839d14910c96623832518990c3e26680c516650c16176854318c10b8614a82fd13dd06f608381bc85a30c1452842cf894a0f7c30442af84ba0efa052c0a5031d0a0e3b288290372202a120ca7d1502111451941f3839e001c0f942078bde0ba44ff83c4828312ac6af412b8a8a0ed200ec01d055d036e58b8a4d02822d6a068c387070a02ec39f40a5942e0482050c145175d01161f384de807f141c21e82d3008a0b64168840b0a1a144418c82cf014215f4027821d15ca02ec07684e117620e1c187803f0952036a050c2d3040e0b4420582d9008a07442888319059e2fa415b8235150609045fb8619199e158c54380a1014a2b9406882e102560a0c0f242e1807e2ec2167c40b03aa1244095820d8206145c33085d50552029a103c2d9040e086410582030a0e15f421e84130a0e002441c42078a0e10f416c850705a610fc2a481d1040e0bb463080a0840f0b4c16c820305a2102c16780ad070a0834004820705c10026004831d86ba126a170cb5d0662050a106c2d30a0e080c21f850d0402084c1068b5d00120cc41ae836b004e044c15142cf8a0e10f410182d905a60b442058319041a0b3c17043199ae60022168c2d905a60744168430f980230bc27a8c2a861b14a458042e195062dec0a08b3285b30b4c170854905b10c2e5f083dd17cd0b86170843e85e3097432d42ef88163172170c2d30a8e0b666c0882c823301ec012811883071c940c18393073230d213cc2790e7509d622c867e83a307a413181d1078d06c613a81b085a3141c41c426f84de28f2159c46f090a360c2ab42ad89a2276a0bdcc9702f50a763f6810d134d07760ee83fc851702b418742898a8e3602141c0ad070905b605681ea819b119408a816d065502862a482e300d60724145830b019a0282036cbd317aa0e4c11240578a5201b2015c05703e5006e00d802b06d22a3a13ec4cd05cd028605e80a102cd09ce3b381ef1039093e02b8cc9023508b6116889284731fa459388ea845b1f7c6d988e283a7012c4c8418790f6328446640d784e609f2054c1690151033664c8461064e033205fc711134502960528aec81470bb46ed404b88fa0026004850d014608b402585150a9602fc2d5881a817f145422080a3814608b4230854118c6206a051c0a3086602fc4cb84470a32197c3178186817f111c00480a3045a206c17984611936126428c86610bca0d841ad8007017e1144019814d03fe074c11c80a71ac2243204ac0d70129028e00380a2845b001c05387bb154624320c3c9691326262451489848147260c38880a68143028c05040bd88c20bb40c3404b890e002402582ed1036093c12b82d30afa0744116404b8012206c175824f04ae074402582d30459028623080a106fd002646480bd088e0a0c40d801300120a742328c8305110a76004801310360a0c2238263053a0c34144429d84861d4c3a442898a32197c62b8015131a26244c9872f132d002640d801300122d3c0a684470a3219842f2826304720a744864009903602f405f80130932116c3a982890012113a141c0bd080e004a0f7c10d0abe145a0f6c34f14c902f622380070a3a19842ea80a70f7636cc4644019838a07f400c406f8a920fb2003c06f000e02f40f74007800e140403741b194360bc40d841d9993a36f2037c06f000e02f40ec883883cb308460c8429095101be03781d913b101be03782ef050609ec0f28d73088101be0ec806f03da20ba037c06f03b220ba037c50b00de0a0e4c881d906322652122cde1178d076616b81d9017a004a0ecc82d03da126441681ed03b20b44159881b1ae60d3c081840b0a2e1984312824480df35cc21e403b807601ba0ecc2d7002505d60d9817483830704508408f9af60c72045c2ad176e0e64170400785ae10940f681d905b2004c0038345092a089c0c68994800f0b5c0ec82d900262784150842505ae0c440f681d905b2004c3f88453004e023c5e8808b000e16c4667846b07ea122c33b867d0bca17ec23884bd1862089c10b8c0310222fb41418239077e3154495408b8026106c045846b802625821fac01307ea378c2354471918a129c3da446b91de129c3f544538e9e1092045c83501161da2212c2d703b20b6400989d88117200417e81b30115106e009883c819b287c06644178196081202cc41d00b10a16287843c835b06b41b5416182c20a14508441595162ed40a28b3687931f3c1b987e485032bac11941d983b20b5c14082ef0689) (q (ReplayFast.packedGroup 6 0x5ae6c58267065505a668b825682cb03140b0406d80da08941cc831e82a30ccc2a5414f8afa0de403d414193b226540ae8838826f02e468c413587e611e201bc0370f0a042c3b54031870a0e1c0188416826726cc48c82fb1289043e145838081d703dc113811281d333fc48f40d381d2034c23789bf02a22ce44f8863709ca35ba074c0d301d209e44ec854d12b209d441640d381d203ac17d830304f211bc08783f301a6121432385d502660b5c09a80a715ce33fc67c810303aa35dc26289a4826b17540538ae719fe269c0818d768267258428388be821f03ac18182791186141c4be40eb88de33ec33b867b0baa17943218cab04fe14e41f980eb021e001c42f410f85ae029a075cb2302d633fa074c0eb02d2140c07440eb84f22652074c0e901d6259c3ac867b0c861cd2075c0d3132503a63dc80d30f59039e00382dc81b3118463140d387e60aca05fc3e7161102ce083871c812725dc461850712fa02cc3d98093120d02ce01a8812813f102c28e409599f207540204093888e286438581d5021a136418c896c812307a40c6804a81130a3413181e916b101de280831c80bf0584160841480b7149c5974055897a1f92023c1c30edd01066b9804a807b114414b805b0cc900ee0ed8b32806f04240838844806b0574142402980a603f40be811a802302fc0c9400f85f60bba000c0011735002e07d8326800300040058a5d001e2d8c09f8aeb1641003e0058a5d001e00445f28001004a2f7c525842105562f842be814f15b100460088be9001e02240058a5d0002088c500857d04522f2c5908ad917b601fc0698171097e02445ee856b0556173c5f08be706162fac03381990d0500460078a4b08420a7c0d380890016297400084b908160aac012802917c22f7c1858be5071a346c30689fd0c7e004413b84c280530384525842100020aac0128be117be2f9c185838d065a120c638400f80162974000800f17062f9c5908001004a2f7c0238b9502d6013c2be807b000e2f2c56c81850042034c0498be300522fa41148bdb097e2f740d582cd026900a65ef8029026e03246d04029808e10842178be106160cf41c68d1b06a606ea007c00b14ba0004575400b80e205140e58b2101f6002c2178d37026e14440648386801701c40a28b210396001c07d8071064e2f7c6e084310272141c21e840f17c200f406c800b0aca01da005c5ff0601000601b8be517ce00042418b9a80032f9c0008be1001e2b645cd807f00ce00dc5f283d3006a033c0058029006e2f941e9803b14ba03ac5ed825b17b2025430e856d06aa0aec5e5403b80e202dc0e5814506c22c84289833080532fac033803b00522f6c5cd80eb14ba00dc5f283d3006a033c26980410c3e0fda020c035016e337c0e3833508422d8c0a2836a80772e6c03f803717ca0f4c01a80cf0017002c6334029806e13b45f2400f80022f845f3803717ca039c5ed800f005213b45f5402981ca297401b8be517ce00d401d802917bd00ee1e9803d076100a65f18b9b0332039c5ed80e514ba00dc5f280bb017200a45ec825b04b20dd2014c05517c6039c0728a5d006e2f94014803b048e32f40f9403b94ba00ec5e54029806e2f9405d80b90ac6181412c8d26801f003c2b486210051003e01b8be507a600d4067800f07ed00a601a803717ca0f4c020400f97360394033803717ca0f4c01a80cf0c3e186c66f80290016043c00781cb172a0ddc2108a4a8053039c5ed80bb04c2096c5f58bd900520ecc01883068053039452e803700522f92000c03717ca2f9c1e9800100be2f8c1a6809f15b203940738a5d17b6098404a8beb0c3e06a42b38029877a00a204fcbe7006e2f941e9809f0aea188404a409f97ce000402f8be3069a02cc04f8a5d01d62f6c5cd826104b62fac5ec81a919160d540fa845917962c8422e81cf0891027e5cd809f028a2c8204fc071016e027a02fc03717ca0f4c05b80950c3e18742b386150ada017c5ed80e701d62b645cd81f51642027e0e5842f0661017e01b8be504be098412d8bdd00be2b6404f80e917bd027e04f833b088611140b48165172903a605d834918fd017e5ec803717ca039452e805f17d20cbc5e582471919017e5f5803717ca017c014c02917bd000601b8be517ce0f4c0008ad901ca025452e8061006e2f941e980cf0c36043c0e582ab1729025601a803717ca010606783f6800300dc5f28be707a600d4067807f00022d8c03181a301d100065cd807f006e2f945f383d3006a01042108133001600042f7809517c504ce01a803717ca033c633404197ce066403f803717ca0f4c01a80cf008203a63098c66808300d42178704806b00dc5f2803517d20e7452e80eb09ea2f6a01ac041006e2f9405d8133028212ac210842f06d235ec5b18be701d60394342806317b62b645cd80e90ad618f4005803504b614c469d8bd88267010405d8beb17ce04cc5ef8d57085e2d8c03181a3039600dc5f283d5019e03ac0728bdb15b2098403f85bb01d104ce01b8be50732297407584ed17b5010601b8be504922f8407580e500ce0e445ed8ad917362fa403f80e90ad601045f5826100162f9a020cbe71736066402040e986aa088c5e5404181ca2b6403f8b9b01d62f6c01b8be507a2019c06780bb04462f2c02083550ad619640f8825b17ba2f6429d8d24806f) (ReplayFast.packedGroup 6 0x26ec08689c3032602742058127138a06a450c81d503a6069c0bd8d7302d506a60d3810d1386049c4e28279122d069e289809c82f7043404bc097138505e60428646821b141c04e410b820e042c3de40a3820604346bb899c813b02744e180a3000e05ec3b9817910ed05ee04b80a38146111c0bd8d770206064c1a188de82f7074c0ea800710e61ebc46340a3814623720b5c2791359028e2238007111605ac3eb409d813a069c21b89ae813b069c21c80a3035202743de88cb052a36cc2e985d702f6243a04ec1a7013a06a60038873020a1fca0d3c5050352069c05141a98126001c44288d3135604d43e541a7800e06a40d38847025e0a9c42a41a78352069c0838787057a1e520d3c46f012606ac3c3812f1942174c317842b06e6069a0d5c16f0e6a191c2ea8cff115906a600380a70faa236c14a8db30ba6175c0bd891e834f140c3ec41a381da08220c7c3930125062e1ca8092830b0ab44e9417d871e024a0bdc303193d00fe003803e81ff03fc27387148127024c4bb83d71025024e4be817b1026064c4b481050126004a0bdc81312ee25f40bd8069118505ee00380a7088e1ebc4b481d502ba35cc3d9817912d903662a480d8822b07041ff8114826b36cc6ef813482f31ba4053412b800e04aa079c1d501e505de110805e82d3142c211401b88be006a093c1690a860244093412b8806029a093c16910360c14286812703aa04aa093c041088e001c0934169905a0bac2a181691a3e00420b4c50d02d105ae28e86610baa36ca0b4c00702a1059628a84cc82a3074c0ea889b0d6223a20a7c44703a607543d788e881e703cc3fb412b800e045a093c273014d045e05386b10ffd045659d8a09073a2cf2046c327011904461ad849881b7036c0b082d1073a0e4418b8a08820b117c64040f399f2201203ec07d059d03a603e871881cf01f409340e580fa35a2058c07d0161005e03e801681270adc04940cd98320ea461040cb88da11cc46a40b583661f2a051c501138902760fc89e71159025e3ed86e91335023e22385190cc2175467c891a810b042c1dd408387720d92040c2c7046d01fe6e48029169d01f603f807d0a3a111c03e407f800e029c33085e503ae1bca03ec07d00fe020c357407f810601fc00386a880ff025c041875700fe0a8404286b90372041c0bd86ab05aa020403f8ad3172200a4587408581061d5c0428439086e023c3594097810a1a8a041c0830eb614043ab4083810a025c3518081010602740bb859f0bc60b94379409d80fa1bfa04bc07d0eae0214040807f01061a8c37986ff0e860b942f485a50e2e04ac0538d6508721c7a042c75700fa021404e80970102001c05a86ad0d52028c3d840b5812e1aba051c6b9037e1aba04ec5010d8a025e38b815d0e99021657a800708721acc354810b01461ab203ec07d0eae02141768a1c810b01f43ab82d7010a025c34786a90cfe042422a8d6d0da1025e21b808f013a025a047c08100fe1a2c04786b6813b117c33f4097810201fc3498713011f07646b2408580fa1d5c21c82d70d9a1a6408380a30ddd01f604e807d0eae001c39b808f016a021404080cb18a2112c03f80cd08761cc45a6850d012e1a72066c4350e3d032e31c863b0c6617ac0eb85030ea2032c37884350ddd032e206846919621baa05ac0850d9a10d436783450d8d023e04780a6814735c40eb409d80fa1d14399809d0e4e10340408085000e1134053863b0bd6075c48f409d85ae10d405389a1011f042c6b6407d811e01f43ab409782f61b8a03ec00700fa1ab413a86ec80fb151c03e80a3014e020403f81d70bd216946b2809c80fb01f43a180970e3e075c2f5867d086a1d6c37383410e59025e2a386cd086a02d203ec07d012e1c7a05ac6db0d9e028c069868e812f10d401f408f810201fc003808f012e1b6437b81d70bd2169405a86a71aca1c8c22b8c830d8502d617685431bb5025e00380970d5209d436440978a86028c04b809d8d1609d434940978102025c22b867f0d5a1a940594097810201fc04e8179012e168a04ec10d0d6609d438740978c4e325465082a509fa104428686e0811f001c040807f0e8a029c1ab869f0a1a0734372406381d2029a010c02108ca008c0c4850b0a26018c047831080c7018c047c50f083a02744bb843308ca10740108097011e0ff401180cd009210d4082842d01ed027621a84930a1e0412047c09d03ba0b2a031c41d0866008c2328021019a012408b8103086a142c28980e700261fc46058a7700c60e3c2168c0c80c724cc4c08973118a0b84438404980f603940c54021886a143c024802102fa0454289829f0a16008c013808f020a032c088837b01e603146178b7b15ca2ffc5d88c191852018c0ca82610169044604780cb0092144c14f850b029e0442065c433009200840be84650a16144c01183fd0196371468f8cf702a1053e0478105009203d2082c1050999044601382a2819703bc0ee408f883a0082024c4330a26039c010817d051a008c129851301ce00840be8413051a044401184ff02d2087c110850f048625dc05c80c7019601240b3808f1a4203da010c4330562053c0118465065600840b5835b086a144c14f816482d701ec072818e82cb13340b2414f865610d421985131b1605ac1b381e907fa0a7c011804b029e0e9c06dc24501b5)))) (q (q (ReplayFast.packedGroup 6 0x118c0198513091e2d02019c00903d200a40108513002200842058035000e05b42f88221043e024c0ea809f0cc21754231850d00a600cc20f803d08fe040c00b82a908e6221a019c21f04420044010840b083a0b240b04029802200d40108513081600240f48b4103ce118c0038515005200cc1fd83c1176201ec12580731506205420e8145061d00ce014800903d20044010840b006a144c04984630082081c2548c21024a10741e4857d007500a6004802103d2145428884cc8013004423180090042027c33386110816144c0498515008200cc014835f013601a41e583fb00b22bac078405980220d7c010805d020602c2019ca8f0e52021c0f6874a8053004401080090082118c014851500d200cc02c841f091e0d3c28a84cd0042027c33386110816024c1f7850d074606145a381451791016628a800900820044266802100d200a406b80bf09b5014e01a800700a500ce28a80410012133401a8011001201642318389002200cc1178007006a046c07e80fb00120164010851500d20104231809304620b9c14382c3035900ce00880210a2a01a4003803502da118c2898041040e0024205809303fe0804019806d00be016407d80fd03ca085415f81ad04f901b6004816480bf00440108123069e0104004809f0cce184420580350a26024c02f80710afa08541d08bb115ca2ccc0b883c880bf017c040802080bf004423180350042144c02082070052002420580930a2a0dec109820f184203346a083c9083a076c187405387d21fa2014c0290083144401040298022118c0108513040e00a429580990012102c0498515083a13340208069011e09ec1e0805305ee095419181850301014e137811505a2102c15b8035089e0cfc02f80db028a058c1628aa114b6299c51d80e114450106008835f00f500a601a80110042144c2318007005217bc1e2816d0be100a600880210052080c24e852b0132002428980530246010429580110126118c01a8007078202b403f83c501d601b40c181df01160edc0d88199079a03a2029c01108c62bac0f582970afa1a32014c009005201060108513168100a600884630042144c103852b0816024c28a827b004e061426683c1064900260088021056e00d4289809308c6001c28a801501220d746bb811100120e14295843f01320f0408c8dc91922022c08980eb00da06c40c180530052037c10b8c851b42077c0ce83cd04ba0abc66180e4806b010401a80210816001c053882d04d2249205ac15f002d010601a80110042102c003804106ba075410681228163102c00389250e16029a01ac991006a206a04ac011000e02c2025c021013e19842ea804b0022001c4048095105902ce00380f303a5012e010804b0a260b62025c2d303a10046095801100961454289843c801f3434273800e8163202404ac095014d02a614b80168147113c00b409d969e005a04cc09903a501fe02c807e812f0db447f408f812604941e0843e810b23c4495830313c101e62be8079075a0f2a03ac545091d015602a8092809707a40254073812603d406683e5021d00860258007004207540f48116809700840208021009601cc0ae812a80e70084020800700e6029c4678b270f8901ce2238007014e07bc3c58d0506850086009882d05ae0544010812700ea01cc16b80930472146c04286610baa08b2042c5e1002e146c33085a1010a118c228814d01661f9a042c6970a3619842ea83af030d008603a85150882008421f407580e604140a7407385ae226a031c1130125018625e8092802f26fc412801702ba262200bc093002e01844e08061002e018c0f4882680c7018400b80851ae6262a00bc7db00c6041c04781b30aaa36542da851b164e2a8c54e825f0cc2197c334829905361684317858f0292052c0a3824d00e601d40d0817302b2165c2cd85990b0e005c19b80b102620dbc18484771bfd023e047894c80c7001c3ed808f10c6018c030888f0a3619ac2fd809704e227143f985410122222a04bc00710a902163ed8061000e023c054808510c6223c43b81b302d209b428d89c50cc219a413285cb0b42163c0ba8147033603e45398158810b025c030c063086e01840428439014606cc3de809d03f2141c3c340a380c610dc030808508720274047893d03f2141c45d4085811e02d44a14061813a018c21c810b000e047c21b8b0f0a4e01844cc80850b1a052c16a88d3052a1c1c1cd8b1a80c3023c00380630872047c04e810b161e1204086806100e601d416a80a30b1a17d43188147025e04a409688bb11961e1c4f38d090dfa1024311862d09f60a642d3817502b2165c2ce8599002e17cc1b78351068e109c1ec847b01620bfc190410d80c610e404e810b0296163428380a38216175465086251a12232a04ec507000e0274442808f10c61dcc0d98063108e04bc21c887701521be46de409d886e018e047894d00c6001c04e8773037221544b881b707e6223c05182f90a0e211a051c0070ee606e419c409d80c61f6c0dc897107e606dc04e84890c8e17542838db311bd02764e0891d1316028c1f981b919fe19442ec40639372001c053808f123e25243ea8157138a023c4a48007014e1f5448f83a511b6041c03185db104619ac04f8987137a14fc0da408f904a0274003810510e604344e1809d020a074c0ea808e813b) (ReplayFast.packedGroup 6 0x47c04b806715de1b4c013c57d0006088c1148219163a2c9406080008023054c01b82fd0022042403a400b812a002c0138057012e017c4ff8085000e1b4c0468143007a03f405a805b0481009e02f800b010a001c013809b09261b4c4f5802b0465009e02f800b0126015401381850455017e04281e28017015402f857d08c20214003800b140202941798cfd073d00a60148a7680af021404b81e300ad02ce0808cd2816330540128a7a80f3307c61185331819011e5a28000801f12e4058818f001d004e04981e100f100460088046801f004c00740b18186003a03bc077001d02b61eb800e8157004440640a380220c4a050c0110279027e00884ae813b1d74007409b95ea003a04cc521001d020e281800e80ff00444a34075802224f202fc011062101360088292809700444ad40498a46003a020c1791ad50056008837c8017003c2308074800b2eb4003800514fe05141f58b2f0016018c21785ef14960cc400a80c9013a16dc1c04005801e0044003809901062cbc0268bad15d615f41bd80b9016e2b8c5fe80410a0210e409089eb023e03f42308b9700920bcc18a823f181e00145fa4041801e02640418b2f009a0dec5fe857d15c62bac067808f16ee10ec20e8c17008601042648219044603440008bcf183a07140ad825d03fa0cf403f80e703ed010604c8083165e023c21d841d182e2bac05d80b71852017c60e83810bde00bc020804b002902660078505001e141c5c24097886e003a04ac51f001d024e265800e80f3067c135401f80f202845404011801e007c008875c811f1414007408788e611b43e6401f801e0b6c00785471b02007a02bc05313fe021a00fc00f0036007c04782d708720244049835d00ad024e007808f05ae10e400d88290fea1fec3b2816f103d0246283800e80af1fe43f78819102e05bc3b0401f801e147c00f40558a02003a00fc00f011e0b5c28382db0a061404048805506660c34249841f1946093c00f828080ab003c16d85030a0e023c16b843900360a4402b837b170a087457580f109360ff40338083014e041c02a87e1185a120c5d84057801e0b6c283801b00ae2db4369800f00ae0ca408e4057801e024428182db0a0e023c16b8057083e124c00f824f0465024600782db0511023e00785471695022e60d8c2b00f6308a044c08915222a7c03d8a9881130224037818f1869022661c817d1881021e0368a7a80130024036c05300da3082004ca8314f60024029408193fe0ba4605806f181d01b60368c1c80b7062c02d407996620cc4518406b936a11cc1fc405380a6062c0398a7e80a70204541403f807629e40c78c14807701ec0378a7a806b00fc5954029981605f4606402194ee0084037818f0192302c6378c0c80432e9c53b823d028a1724594401b886a008421a803503d235cc21a8028802b00546124011803600d4008801b886e10e428182db000e014c2a4801b0996019c08f840103920ad407e803a80cf021c599401b85b6006c23082e305be01aa02dc6bf175500fe501817d1659006e21b84390a060b6c00380530a920c6c08f80871666006c595803f00b60ba45988d81161e2cb41ee819900ce05f45018559045208640018b2505e2000201fc07b00de2cb40688a02803710e4003811f05b6014c2818437010e2ccc1b189ff08be2cb400d805b031e280c03c8024803710e400e836305b6001c21b8d3d003600fc0464087810e2cac4ff8b2d031601cc5018d3d165d021e034805f165e0ba45964053880e001c042875f080e001c042805301121a5a042c439001d020e5bb813f175900566138445172d002600a8503001100560108009002a00d2020c04101450026041800902fe0312041c083001201841fe835d0a0e239a041c009056e018406e83fd06ba107421a8d3d0276020c28089d68107001c44c89b5052a272423783cf1bd60bf416d8956801310e403080088103063c614407f86e2024a03dc38b012501ce1c8809280e30fc4049406f8732024a036c39d012501a61cb809280bf0e34049405d87e6024a02cc3730125012e2218166802f116c00b404188ae005a01ec34b010500ee06c80bc8067118c53440138a4e2eaa007c193006600ec0078041007a0bec00983590095002600489dc80a700240fd404b80121fb2020c00912c100f6004892a807700244f0400f801200d400789cf00230414014400f8012004c495800f09020042007c009006a0bac019892b0076004c3f68007014e0a744ca806f08b2003c04b8513010900ee0048141001200cc49589e10fda00ec4e780d3136e144c478809305ae04d4053403b806a115c6404035801220e2019c009004200cc4e78541107206344ca40338a160642014c0091329008600489d8802700240a040118012273c00b87ed000e06f4053400f801227844e780d3136d00260258013001e027c33085d500120252007c04b0022024c01a8009000e0bd4007827b0012272c01a804b050606da007c04b013e19ac2fd80091062202c00788068023027c33085d50166002600480ab03a5002600880350042001c0b6815500220084289800903d22d0401d85410a56118c01980290442086c10f809301ee09bc20e803d0082113c00b821f0816012c029817708e604ca020c2f70646094a01ec21f0442102c0c080530a6605da01dc0110042)) (q (ReplayFast.packedGroup 5 0x222004c0ad000700040018097170a04e409d802d018e028c4168083040a024c11a4003812a0004416800308762e1409d8a6d016e032406e83810015000e00d809c8003020c000801303d2024c001801900120034005813700490036000801303d20034210809300620e1c00a82348017014c002803b00da02c2004c019001a1084001843b0002004c0f48093017202ec01c838700160014004803e8033003421080030876004c000809300aa0344027857d01da13846518033000a00dc00c80788027000404984d90e36007a006c001001a01fc01084d9002500960058038804300040f480ab001b020c000800d136a004c0ea81e900421ff400380ff014d008602a8836801b0154001800d011e23644d8800101260154001806100ba001438d8137047608142d640138002024c00d8013003f126c0288233040a02e4012400d8002024c268806100ed000604780030876006c00685310006007c0008a011a7a02a40108baf08e6032c03f82fd04762e9a010c01b003e0004500800d000634f4054857d00422b2c5778b7902e20cac0434021803600342988003003e000469e8a010152020c068813f00ce2cc410c81a3004e01ac11d80468003006c041801f01a200140008019184201a40154019803601cc03d8b7b1762306409f841d00cd0006002801b0106007c068857d001a14c410c82290446000407180210056010401e8ba117522b4c5cc8025003213845d940418afa2dcc5658b6b16c2009400c84e116f900f600283d1003603442be813f007a2fe456f8b2b179a006457584e1011500f60ca801b01a210740128b25163a009c2708ca3168a03a2015cb75182a2eac20e813f16590086032807b16ea2eac5708bfb032a010c12e80710cb1007e003801b001a14c404186d3034a283c00f800500c601bc1c38d5f15022a1408085330041007e00d808305d2001c36981a5001a14c400180dd026e08ec0228029045614cc00f400d80aa00ac0068083000627440df803d084201644e8805d000a0ba45d5403d801a0ae400189d11366017400d8041134500de4e883fd00ba0012015c08300aa275a006c0550095002e077804c8007017c015809700aa000c06883870202020453b4003801a0214003800b000600dc0cb805502a600ac04b805b0002015c01e84a516e202cc5be405780ae2dd202dc57d000e17b4105821104a21d7a02bc13f175500f60cb8059094a04fc4f9807e800700ac00380850016047c04b80551652019c5778101070e2cb45878195001a15f411182290432000c58e8b250002035466981c500fa2cd2006c007010a002c006402b800e0154042800b0022) (q (ReplayFast.packedGroup 2 0xd40088028800b000c000800d003604ec09c80b70192037401780050702002c024800f0b560282006c001053e00240018007087610bc011800d0b9203ec08f81a501ba0f844f28017011200dc23689ca801b000c21d8023000210bc14f8009000e003404f80ae801b06242338017051e00dc4e583fd08da) (ReplayFast.packedGroup 1 0x4c8091011e00045c280550012000c0008007000a025c042829f16de2db409d8139019200bc00e8381035e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20418 : (runProg 6 (evenMask 217) (s20418,get4 s20418 0) p20418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h100 h108 h111 h117 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s20418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5220 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z948 84),Z6737,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7696 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3633⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5380,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z6845 u28 28) u111 111),Z1182,Z1182⟩,Z2454,Z3939⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5517 u53 53) u93 93) u117 117),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1563,Z7059,Z1563,Z1563⟩,(R u123 (R u121 Z3045 121) 123),Z4461⟩,⟨⟨Z686,(R Z5707 u100 100),Z686,Z686⟩,⟨(R Z1813 u100 100),Z7267,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3390,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1011 84),(R Z6754 u28 28),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2189,(R Z7752 u28 28),Z2189,Z2189⟩,Z3696⟩,⟨⟨Z295,(R (R Z5413 u53 53) u117 117),Z295,Z295⟩,⟨Z1288,Z6876,Z1288,Z1288⟩,Z2620,Z4102⟩,⟨⟨(R Z490 u76 76),(R Z5570 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7097 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u123 (R u108 Z3107 108) 123),Z4582⟩,⟨⟨(R u7 Z722 7),(R (R Z5770 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1842 u44 44),(R (R Z7434 u28 28) u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3452,Z4983⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6782 u80 80),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7824 u111 111),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3756⟩,⟨⟨(R u71 Z327 71),Z5441,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,Z6896,Z1373,Z1373⟩,(R u56 Z2683 56),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u12 Z548 12),Z5616,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1672 1),(R Z7164 u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3293 126),(R (R Z4658 u53 53) u117 117)⟩,⟨⟨Z782,(R Z5826 u50 50),Z782,Z782⟩,⟨Z1963,(R Z7472 u80 80),Z1963,Z1963⟩,Z3503,(R Z5015 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z6811,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2390 126),Z3859⟩,⟨⟨(R u7 Z343 7),Z5486,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6994 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2877 u117 117),Z4331⟩,⟨⟨(R Z646 u93 93),(R (R Z5648 u53 53) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1758,(R Z7205 u28 28),Z1758,Z1758⟩,Z3341,(R (R Z4926 u22 22) u38 38)⟩,⟨⟨(R u84 Z894 84),(R (R Z5871 u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),(R Z7590 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3579,(R (R Z5038 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),Z6741,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2086 57),Z7713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3645⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5386 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z6853 u111 111),Z1210,Z1210⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3971⟩,⟨⟨(R u12 Z453 12),(R (R Z5530 u93 93) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1579,(R Z7068 u80 80),Z1579,Z1579⟩,(R u123 (R u121 Z3055 121) 123),(R Z4486 u100 100)⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5728 u38 38) u53 53) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1817,(R Z7275 u111 111),Z1817,Z1817⟩,Z3427,Z4959⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5292 u22 22) u50 50),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1015 84),Z6759,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z7761 u28 28),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3712⟩,⟨⟨(R u7 Z306 7),(R (R Z5419 u93 93) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6884,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u123 Z2644 123),(R Z4191 u22 22)⟩,⟨⟨(R u12 Z497 12),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1634,(R Z7128 u28 28),Z1634,Z1634⟩,(R u126 Z3202 126),(R Z4600 u50 50)⟩,⟨⟨(R u71 Z745 71),(R (R Z5785 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1897 u53 53),(R (R Z7445 u28 28) u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3469,Z4989⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5320,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R Z6786 u80 80),Z1110,Z1110⟩,⟨(R (R Z2318 u46 46) u61 61),Z7835,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3760⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u123 Z1377 123),(R Z6902 u80 80),(R u123 Z1377 123),(R u123 Z1377 123)⟩,(R u84 Z2701 84),(R Z4271 u38 38)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5625,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R Z7173 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3306 126),(R Z4674 u50 50)⟩,⟨⟨(R u1 Z823 1),(R Z5838 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),(R Z7488 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3519,Z5020⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5350,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),Z6821,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2402,Z3863⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1539 126),Z7039,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u56 Z2884 56),Z4362⟩,⟨⟨Z652,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z652,Z652⟩,⟨(R Z1762 u100 100),Z7231,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3359,(R Z4935 u22 22)⟩,⟨⟨(R u84 Z903 84),(R Z6716 u80 80),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2016 71),(R Z7595 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3595,(R Z5046 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),Z6746,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7739 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3656⟩,⟨⟨(R Z268 u22 22),Z5396,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1225 84),(R Z6860 u111 111),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2602,Z4062⟩,⟨⟨Z473,(R (R (R Z5547 u53 53) u93 93) u117 117),Z473,Z473⟩,⟨(R Z1601 u93 93),(R Z7073 u80 80),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u123 (R u121 Z3059 121) 123),(R Z4518 u38 38)⟩,⟨⟨Z705,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z705,Z705⟩,⟨Z1824,(R (R Z7297 u28 28) u80 80),Z1824,Z1824⟩,Z3439,(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5302 u22 22) u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1019 84),(R Z6764 u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u123 (R u108 Z2225 108) 123),Z7796,(R u123 (R u108 Z2225 108) 123),(R u123 (R u108 Z2225 108) 123)⟩,Z3718⟩,⟨⟨(R u7 Z317 7),(R (R Z5425 u50 50) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6888,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u123 Z2656 123),(R (R Z4210 u22 22) u38 38)⟩,⟨⟨Z519,(R (R (R Z5594 u53 53) u100 100) u117 117),Z519,Z519⟩,⟨Z1650,(R (R Z7134 u28 28) u111 111),Z1650,Z1650⟩,Z3211,Z4619⟩,⟨⟨(R u12 Z769 12),Z5801,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1919,(R (R Z7451 u28 28) u80 80),Z1919,Z1919⟩,Z3488,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5328 u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),(R Z6791 u80 80),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3799⟩,⟨⟨(R u7 Z335 7),Z5472,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1422 84),Z6923,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u56 Z2830 56),Z4283⟩,⟨⟨Z609,(R (R Z5634 u53 53) u117 117),Z609,Z609⟩,⟨Z1714,(R Z7191 u80 80),Z1714,Z1714⟩,Z3321,(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5849 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z7538,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3547,(R (R Z5025 u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5361 u100 100),Z141,Z141⟩,⟨(R u71 Z1163 71),Z6832,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2412,Z3875⟩,⟨⟨(R Z386 u80 80),(R (R Z5504 u53 53) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1545 126),Z7044,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u56 (R u54 Z2891 54) 56),(R Z4387 u93 93)⟩,⟨⟨Z663,(R (R (R Z5683 u53 53) u100 100) u117 117),Z663,Z663⟩,⟨Z1771,(R Z7248 u28 28),Z1771,Z1771⟩,Z3376,(R Z4940 u100 100)⟩,⟨⟨Z909,Z6724,Z909,Z909⟩,⟨(R u56 Z2036 56),Z7607,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3611,(R Z5198 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5261 u22 22) u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1006 84),Z6750,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 Z2173 108),(R Z7746 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3670⟩,⟨⟨Z289,(R Z5403 u50 50),Z289,Z289⟩,⟨(R u57 Z1244 57),(R Z6866 u111 111),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z4083⟩,⟨⟨Z486,(R (R Z5553 u50 50) u93 93),Z486,Z486⟩,⟨(R Z1605 u93 93),(R (R Z7079 u80 80) u111 111),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z4558⟩,⟨⟨(R u7 Z714 7),Z5753,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R (R Z7401 u28 28) u80 80),Z1831,Z1831⟩,Z3446,(R (R (R Z4975 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6776 u111 111),Z1023,Z1023⟩,⟨(R u108 Z2280 108),(R Z7809 u111 111),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3737⟩,⟨⟨(R u71 Z321 71),Z5433,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,Z6892,Z1355,Z1355⟩,Z2666,(R Z4227 u22 22)⟩,⟨⟨(R Z543 u76 76),Z5609,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1658 u80 80),Z7145,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4642⟩,⟨⟨Z774,(R Z5817 u50 50),Z774,Z774⟩,⟨Z1951,(R Z7463 u80 80),Z1951,Z1951⟩,Z3495,(R Z5007 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z6803 u111 111),Z1129,Z1129⟩,(R u126 Z2382 126),Z3833⟩,⟨⟨(R u7 Z339 7),Z5480,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1435 84),(R Z6961 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2873 u117 117) u120 120),Z4307⟩,⟨⟨Z625,(R (R (R Z5639 u50 50) u53 53) u117 117),Z625,Z625⟩,⟨Z1743,(R Z7195 u80 80),Z1743,Z1743⟩,Z3328,(R (R Z4718 u53 53) u117 117)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R u7 Z1992 7),(R Z7568 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3569,Z5031⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5375,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1171 71),(R Z6840 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2423,Z3883⟩,⟨⟨(R u1 Z398 1),(R Z5511 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R Z7050 u111 111),Z1554,Z1554⟩,(R u57 Z2945 57),(R Z4422 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5696 u50 50) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,(R (R Z7254 u28 28) u111 111),Z1788,Z1788⟩,Z3384,Z4947⟩,⟨⟨(R Z940 u20 20),(R Z6733 u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2058,(R Z7689 u28 28),Z2058,Z2058⟩,Z3618,(R (R Z5211 u22 22) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z6738 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2080 u120 120),Z7704,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3635⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5381,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1191 56),(R Z6846 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2463,Z3955⟩,⟨⟨Z440,(R Z5519 u93 93),Z440,Z440⟩,⟨Z1566,Z7061,Z1566,Z1566⟩,(R u123 (R u121 Z3046 121) 123),Z4462⟩,⟨⟨Z695,(R (R (R Z5713 u38 38) u53 53) u117 117),Z695,Z695⟩,⟨(R Z1814 u100 100),(R Z7269 u111 111),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3417,Z4953⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5285 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1012 84),Z6756,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2200,(R Z7753 u28 28),Z2200,Z2200⟩,Z3707⟩,⟨⟨Z296,(R (R Z5414 u53 53) u117 117),Z296,Z296⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6877,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2623,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z491,(R Z5571 u93 93),Z491,Z491⟩,⟨(R (R Z1630 u30 30) u64 64),Z7102,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u108 Z3114 108),Z4583⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u44 44),(R Z7435 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3454,Z4984⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5316 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z6783 u28 28) u80 80),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2295,Z7825,Z2295,Z2295⟩,Z3757⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5450 u53 53) u100 100) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u123 Z1374 123),(R Z6898 u111 111),(R u123 Z1374 123),(R u123 Z1374 123)⟩,(R (R Z2690 u20 20) u50 50),(R Z4247 u22 22)⟩,⟨⟨(R u12 Z551 12),Z5617,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1674 1),Z7165,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z3294 126),(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z811,(R (R Z5833 u53 53) u117 117),Z811,Z811⟩,⟨Z1968,(R (R Z7480 u80 80) u111 111),Z1968,Z1968⟩,Z3505,Z5016⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5344,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z6813,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2391 126),Z3860⟩,⟨⟨(R u7 Z344 7),(R Z5488 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6996 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u56 (R u54 Z2879 54) 56),Z4335⟩,⟨⟨Z647,(R (R Z5649 u53 53) u117 117),Z647,Z647⟩,⟨(R Z1759 u100 100),(R Z7217 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3351,(R Z4927 u22 22)⟩,⟨⟨Z897,Z6713,Z897,Z897⟩,⟨(R u71 Z2007 71),(R Z7591 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3589,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5241 u22 22) u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z999 84),Z6742,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2089 57),(R Z7733 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3647⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5391 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1213 84),Z6854,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 Z2491 108),(R Z4055 u22 22)⟩,⟨⟨(R u12 Z456 12),(R (R Z5531 u93 93) u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1585,(R Z7069 u80 80),Z1585,Z1585⟩,(R u123 (R u121 Z3056 121) 123),(R (R Z4490 u50 50) u100 100)⟩,⟨⟨(R Z702 u80 80),(R Z5730 u38 38),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1819,Z7276,Z1819,Z1819⟩,Z3428,(R (R Z4962 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),(R Z6761 u111 111),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z7762 u28 28),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,Z3713⟩,⟨⟨(R u7 Z309 7),(R Z5421 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1325,Z6885,Z1325,Z1325⟩,Z2645,(R Z4195 u22 22)⟩,⟨⟨(R u12 Z499 12),(R (R (R Z5582 u53 53) u93 93) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1637,(R Z7129 u28 28),Z1637,Z1637⟩,(R u126 Z3203 126),Z4602⟩,⟨⟨(R u71 Z748 71),Z5789,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,(R (R Z7446 u28 28) u80 80),Z1899,Z1899⟩,Z3470,Z4990⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5323 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z6787 u80 80),Z1113,Z1113⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7846 u111 111),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3762⟩,⟨⟨(R u71 Z332 71),Z5465,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R Z6907 u28 28),Z1384,Z1384⟩,(R u84 Z2707 84),Z4274⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5626 u50 50),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u65 Z1692 65),Z7180,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z3315 u120 120),(R Z4676 u50 50)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1976 u118 118),(R Z7491 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3524,Z5021⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z6822,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2403,Z3864⟩,⟨⟨(R u71 Z366 71),(R Z5498 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1541 126),Z7040,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u56 Z2885 56),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z653,(R (R Z5661 u38 38) u100 100),Z653,Z653⟩,⟨(R Z1764 u100 100),(R Z7238 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3372,Z4937⟩,⟨⟨(R u84 Z904 84),Z6719,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2019 71),(R Z7596 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3596,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1003 84),Z6747,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7740 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3661⟩,⟨⟨(R Z269 u38 38),(R Z5397 u50 50),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1232 u120 120),Z6861,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z4079 u38 38)⟩,⟨⟨Z476,(R Z5549 u93 93),Z476,Z476⟩,⟨(R Z1602 u93 93),(R Z7074 u80 80),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u123 (R u121 Z3060 121) 123),(R Z4519 u38 38)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z7298 u80 80),Z1825,Z1825⟩,Z3441,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1020 84),(R Z6769 u28 28),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 Z2269 108),Z7798,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3719⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6889,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2658,(R Z4215 u22 22)⟩,⟨⟨Z535,(R Z5596 u100 100),Z535,Z535⟩,⟨(R Z1653 u80 80),(R Z7135 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z3231,Z4623⟩,⟨⟨(R u12 Z770 12),(R Z5806 u50 50),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1920 u117 117),(R (R Z7452 u28 28) u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3489,(R (R (R Z4998 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5330 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),Z6798,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3823⟩,⟨⟨(R u7 Z336 7),Z5473,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1425 84),(R (R Z6936 u28 28) u80 80),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u56 Z2832 56),Z4294⟩,⟨⟨Z615,Z5636,Z615,Z615⟩,⟨(R Z1734 u38 38),(R (R Z7192 u28 28) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3322,Z4702⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1986 7),Z7539,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3563,Z5027⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5365 u38 38),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1165 71),Z6834,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2413,Z3880⟩,⟨⟨Z387,(R (R Z5505 u53 53) u117 117),Z387,Z387⟩,⟨(R u126 Z1546 126),Z7045,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4407 u53 53) u93 93) u117 117)⟩,⟨⟨(R Z673 u30 30),(R Z5691 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1773,(R Z7249 u28 28),Z1773,Z1773⟩,Z3378,Z4944⟩,⟨⟨Z915,(R Z6728 u111 111),Z915,Z915⟩,⟨(R u56 Z2047 56),Z7613,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3613,(R Z5200 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),Z6751,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z2175 108),(R Z7747 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3689⟩,⟨⟨Z292,(R (R (R Z5404 u50 50) u53 53) u117 117),Z292,Z292⟩,⟨(R u57 Z1245 57),Z6867,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2612 u118 118) u122 122),Z4086⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5562 u53 53) u93 93) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1606,(R Z7080 u80 80),Z1606,Z1606⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z4570⟩,⟨⟨(R u7 Z716 7),(R (R Z5764 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R (R Z7413 u28 28) u80 80),Z1834,Z1834⟩,Z3447,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u22 22),Z6777,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7810,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3741⟩,⟨⟨(R u71 Z322 71),Z5435,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,(R u56 Z2671 56),(R (R Z4230 u22 22) u50 50)⟩,⟨⟨(R Z544 u76 76),Z5610,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,Z7153,Z1659,Z1659⟩,(R u123 Z3255 123),Z4646⟩,⟨⟨(R u12 Z775 12),(R (R Z5819 u53 53) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1954,(R (R Z7465 u80 80) u111 111),Z1954,Z1954⟩,Z3498,(R (R (R Z5008 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5338 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6804,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2384 126),Z3841⟩,⟨⟨(R u7 Z340 7),Z5481,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1438 84),Z6965,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2874 u117 117) u120 120),Z4311⟩,⟨⟨Z626,(R Z5642 u50 50),Z626,Z626⟩,⟨Z1746,(R Z7197 u80 80),Z1746,Z1746⟩,Z3333,(R (R Z4719 u53 53) u117 117)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z5859 u50 50) u53 53) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u7 Z1993 7),(R Z7578 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3570,(R (R Z5032 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5376 u50 50),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),(R Z6841 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2425,Z3885⟩,⟨⟨(R u65 Z415 65),(R Z5513 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,Z7051,Z1557,Z1557⟩,(R u57 Z2946 57),Z4430⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5698 u53 53) u100 100) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1789,(R Z7255 u28 28),Z1789,Z1789⟩,Z3385,(R (R Z4948 u53 53) u117 117)⟩,⟨⟨(R Z942 u20 20),Z6734,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2071,(R Z7690 u28 28),Z2071,Z2071⟩,Z3619,(R (R Z5216 u22 22) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z6739,Z969,Z969⟩,⟨(R (R Z2081 u100 100) u120 120),Z7705,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3642⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5382,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6847 u28 28),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z3959 u53 53) u117 117)⟩,⟨⟨Z446,(R (R (R Z5521 u38 38) u93 93) u100 100),Z446,Z446⟩,⟨Z1568,(R Z7065 u111 111),Z1568,Z1568⟩,(R u123 (R u121 Z3047 121) 123),(R Z4477 u100 100)⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5721 u38 38) u53 53) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1815 u100 100),Z7270,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3422,Z4956⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),Z6757,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2207,(R Z7754 u28 28),Z2207,Z2207⟩,Z3708⟩,⟨⟨Z297,Z5417,Z297,Z297⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6881 u111 111),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2632,Z4114⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7118 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u108 Z3116 108),Z4586⟩,⟨⟨(R u7 Z725 7),(R (R Z5779 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z7437 u80 80),Z1871,Z1871⟩,Z3456,(R Z4985 u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z6784 u80 80),Z1103,Z1103⟩,⟨Z2310,(R Z7830 u111 111),Z2310,Z2310⟩,Z3758⟩,⟨⟨(R u71 Z329 71),(R Z5452 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z6899,Z1375,Z1375⟩,Z2694,(R Z4251 u22 22)⟩,⟨⟨(R u12 Z557 12),(R Z5619 u50 50),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1675 1),Z7166,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 Z3302 126),Z4667⟩,⟨⟨(R u1 Z814 1),(R (R Z5834 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1971 u118 118),(R Z7481 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3506,(R (R Z5017 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5345,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z6815 u111 111),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2393 126),Z3861⟩,⟨⟨(R u71 Z361 71),(R (R Z5490 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6999 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u56 (R u54 Z2881 54) 56),Z4343⟩,⟨⟨(R Z649 u93 93),Z5652,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1760 u100 100),Z7219,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3352,(R (R Z4931 u22 22) u50 50)⟩,⟨⟨(R u84 Z901 84),Z6714,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2010 71),(R Z7592 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3591,(R Z5042 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1000 84),Z6743,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2095 57),(R Z7734 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3649⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5393 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1219 84),Z6856,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 Z2497 108),Z4058⟩,⟨⟨Z459,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z459,Z459⟩,⟨Z1588,(R Z7071 u80 80),Z1588,Z1588⟩,(R u123 (R u121 Z3057 121) 123),(R (R (R Z4498 u53 53) u100 100) u117 117)⟩,⟨⟨Z703,(R (R (R Z5734 u38 38) u53 53) u117 117),Z703,Z703⟩,⟨Z1821,(R Z7284 u111 111),Z1821,Z1821⟩,Z3433,Z4965⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z6762,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u123 (R u108 Z2223 108) 123),(R (R Z7766 u28 28) u111 111),(R u123 (R u108 Z2223 108) 123),(R u123 (R u108 Z2223 108) 123)⟩,Z3715⟩,⟨⟨(R u7 Z315 7),(R Z5423 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1326,(R Z6886 u80 80),Z1326,Z1326⟩,Z2646,(R (R Z4199 u22 22) u93 93)⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5583 u53 53) u93 93) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1641,(R Z7130 u28 28),Z1641,Z1641⟩,(R u126 Z3209 126),(R (R Z4607 u53 53) u117 117)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5790 u50 50),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1902,(R (R Z7448 u28 28) u80 80),Z1902,Z1902⟩,Z3471,(R (R Z4991 u38 38) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5326,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R Z6788 u80 80),Z1116,Z1116⟩,⟨(R (R Z2320 u46 46) u61 61),Z7848,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R u71 Z333 71),(R Z5467 u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u123 Z1386 123),Z6909,(R u123 Z1386 123),(R u123 Z1386 123)⟩,(R (R Z2713 u100 100) u120 120),Z4275⟩,⟨⟨Z599,(R (R Z5628 u53 53) u117 117),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z7188 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3318,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R u65 Z840 65),Z5846,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z7523 u28 28),Z1977,Z1977⟩,Z3545,Z5022⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5352 u38 38) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6826 u111 111),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2404,Z3866⟩,⟨⟨(R u71 Z367 71),(R (R Z5499 u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),Z7042,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u56 Z2888 56),(R (R Z4379 u38 38) u93 93)⟩,⟨⟨Z654,(R (R (R Z5668 u53 53) u100 100) u117 117),Z654,Z654⟩,⟨Z1765,Z7240,Z1765,Z1765⟩,Z3373,(R Z4938 u93 93)⟩,⟨⟨(R u84 Z905 84),(R Z6721 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2022 71),Z7604,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3609,(R (R Z5052 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5256 u22 22) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),Z6748,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7741 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3663⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5399 u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u57 Z1239 57),Z6862,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z4081⟩,⟨⟨Z484,(R Z5550 u93 93),Z484,Z484⟩,⟨(R Z1603 u93 93),(R Z7075 u80 80),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z3071,(R (R Z4530 u38 38) u50 50)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R Z7322 u28 28),Z1828,Z1828⟩,Z3443,(R Z4971 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5305 u22 22),Z35,Z35⟩,⟨(R u84 Z1021 84),Z6771,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z2271 108),(R Z7800 u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3733⟩,⟨⟨(R u71 Z319 71),(R Z5429 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6890,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u123 Z2659 123),(R Z4218 u22 22)⟩,⟨⟨(R Z540 u76 76),(R Z5601 u38 38),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1655 u80 80),(R Z7136 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4630⟩,⟨⟨(R u12 Z771 12),(R (R Z5807 u53 53) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1921 u117 117),(R Z7459 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3491,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5332 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),Z6799,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 Z2377 126),Z3830⟩,⟨⟨(R u7 Z337 7),Z5474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1429 84),(R Z6937 u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2868,(R (R Z4298 u53 53) u117 117)⟩,⟨⟨Z620,Z5637,Z620,Z620⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7193 u80 80),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z3325,(R (R Z4714 u53 53) u117 117)⟩,⟨⟨Z864,(R Z5855 u50 50),Z864,Z864⟩,⟨(R u7 Z1987 7),Z7541,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3564,Z5029⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1167 71),(R Z6836 u111 111),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2415,Z3881⟩,⟨⟨(R u1 Z389 1),Z5508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1547 u93 93),Z7046,(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u56 Z2897 56),(R Z4413 u93 93)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5693 u50 50) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1779,(R Z7250 u28 28),Z1779,Z1779⟩,Z3380,Z4945⟩,⟨⟨Z932,Z6731,Z932,Z932⟩,⟨(R u56 Z2049 56),(R Z7647 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3615,(R (R Z5202 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z6752,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z2177 108),(R Z7749 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3690⟩,⟨⟨Z293,(R Z5407 u50 50),Z293,Z293⟩,⟨(R u57 Z1248 57),Z6868,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2613,Z4087⟩,⟨⟨(R Z488 u76 76),(R Z5564 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1614,(R Z7085 u28 28),Z1614,Z1614⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4574 u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),Z5766,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,(R Z7416 u80 80),Z1837,Z1837⟩,Z3449,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5312 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z6779 u80 80),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7815 u111 111),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3750⟩,⟨⟨(R u71 Z325 71),(R Z5437 u50 50),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1364 u28 28) u59 59),Z6894,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,(R u56 Z2672 56),(R Z4234 u22 22)⟩,⟨⟨Z545,(R (R Z5613 u53 53) u117 117),Z545,Z545⟩,⟨(R u1 Z1663 1),Z7156,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3261 u111 111) u125 125),(R Z4650 u50 50)⟩,⟨⟨(R u12 Z776 12),Z5821,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1957,(R Z7469 u80 80),Z1957,Z1957⟩,Z3500,Z5013⟩⟩,⟨⟨⟨Z87,(R Z5339 u93 93),Z87,Z87⟩,⟨(R u7 Z1135 7),(R Z6808 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2386 126),Z3854⟩,⟨⟨(R u7 Z341 7),(R Z5482 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1443 u76 76),(R Z6982 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R (R Z2875 u117 117) u120 120),(R Z4322 u100 100)⟩,⟨⟨Z629,(R (R Z5643 u53 53) u117 117),Z629,Z629⟩,⟨Z1755,(R (R Z7199 u80 80) u111 111),Z1755,Z1755⟩,Z3337,Z4730⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R Z5864 u53 53) u117 117),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨(R u7 Z1995 7),(R Z7588 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3572,Z5034⟩⟩,⟨⟨⟨Z194,Z5377,Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z6842 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2426,Z3886⟩,⟨⟨(R u65 Z418 65),(R Z5514 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,Z7057,Z1560,Z1560⟩,(R u57 Z2947 57),Z4434⟩,⟨⟨Z683,(R (R (R Z5703 u53 53) u100 100) u117 117),Z683,Z683⟩,⟨Z1790,(R Z7256 u28 28),Z1790,Z1790⟩,Z3386,Z4950⟩,⟨⟨Z943,Z6735,Z943,Z943⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7692 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3620,(R Z5217 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),Z6740,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7707,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3644⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5384 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),Z6849,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3967⟩,⟨⟨(R u12 Z452 12),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1574,Z7066,Z1574,Z1574⟩,(R u123 (R u121 Z3048 121) 123),(R Z4478 u100 100)⟩,⟨⟨(R Z700 u80 80),(R Z5725 u38 38),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1816 u100 100),Z7273,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z3425,Z4958⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5290 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1014 84),Z6758,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z2210 u44 44) u59 59),(R (R Z7760 u28 28) u111 111),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3710⟩,⟨⟨(R u7 Z304 7),(R Z5418 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6883,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2634 u59 59),Z4115⟩,⟨⟨(R u12 Z496 12),(R (R Z5576 u50 50) u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1633,Z7123,Z1633,Z1633⟩,(R u108 Z3117 108),Z4595⟩,⟨⟨(R u71 Z742 71),(R (R Z5784 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z7444 u28 28) u80 80),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3458,(R (R Z4987 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z6785 u80 80),Z1108,Z1108⟩,⟨(R (R Z2316 u46 46) u61 61),Z7832,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3759⟩,⟨⟨(R u71 Z330 71),(R Z5456 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u123 Z1376 123),Z6900,(R u123 Z1376 123),(R u123 Z1376 123)⟩,(R u84 Z2696 84),(R Z4267 u100 100)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5621 u53 53) u117 117),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1680,Z7172,Z1680,Z1680⟩,(R u126 Z3303 126),Z4670⟩,⟨⟨(R u1 Z817 1),Z5837,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u118 118),(R (R Z7486 u80 80) u111 111),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3517,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5348 u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z6816,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2394 126),Z3862⟩,⟨⟨(R u71 Z363 71),(R Z5494 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7038 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u56 (R u54 Z2882 54) 56),(R (R Z4355 u53 53) u117 117)⟩,⟨⟨(R Z651 u93 93),(R (R Z5658 u38 38) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1761 u100 100),Z7220,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3353,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩,⟨⟨(R u84 Z902 84),Z6715,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2013 71),(R (R Z7594 u28 28) u111 111),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3593,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5249 u22 22) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1001 84),(R Z6745 u111 111),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2136,(R Z7736 u28 28),Z2136,Z2136⟩,Z3651⟩,⟨⟨Z247,Z5395,Z247,Z247⟩,⟨(R u84 Z1220 84),Z6858,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2504 u80 80) u111 111),Z4059⟩,⟨⟨Z465,(R Z5543 u93 93),Z465,Z465⟩,⟨(R Z1600 u93 93),(R (R Z7072 u28 28) u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u123 (R u121 Z3058 121) 123),(R Z4515 u38 38)⟩,⟨⟨(R Z704 u80 80),(R Z5736 u38 38),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1822,(R Z7290 u111 111),Z1822,Z1822⟩,Z3437,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5301 u22 22) u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),Z6763,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z2224 108),(R Z7768 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3716⟩,⟨⟨(R u7 Z316 7),(R Z5424 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1328,Z6887,Z1328,Z1328⟩,Z2649,(R Z4203 u22 22)⟩,⟨⟨(R u12 Z503 12),(R Z5586 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1643,(R Z7132 u28 28),Z1643,Z1643⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4614⟩,⟨⟨(R u12 Z759 12),(R (R Z5792 u53 53) u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1908,(R (R (R Z7450 u28 28) u80 80) u111 111),Z1908,Z1908⟩,Z3472,(R Z4993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5327 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),(R (R Z6790 u80 80) u111 111),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3789⟩,⟨⟨Z334,(R (R Z5469 u53 53) u117 117),Z334,Z334⟩,⟨(R u123 Z1387 123),Z6910,(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2825,Z4279⟩,⟨⟨Z603,Z5630,Z603,Z603⟩,⟨Z1712,(R Z7189 u80 80),Z1712,Z1712⟩,Z3319,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5848 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z7526 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3546,(R Z5023 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z6831,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2407,Z3868⟩,⟨⟨(R u71 Z370 71),Z5501,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1544 126),(R Z7043 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u56 (R u54 Z2890 54) 56),(R Z4383 u93 93)⟩,⟨⟨Z657,(R (R (R Z5676 u53 53) u100 100) u117 117),Z657,Z657⟩,⟨Z1767,Z7241,Z1767,Z1767⟩,Z3375,Z4939⟩,⟨⟨Z908,Z6723,Z908,Z908⟩,⟨Z2030,Z7605,Z2030,Z2030⟩,Z3610,(R (R Z5197 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5259 u22 22) u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1005 84),(R Z6749 u80 80),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7743 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3666⟩,⟨⟨Z287,Z5402,Z287,Z287⟩,⟨(R u57 Z1242 57),Z6864,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2610 u113 113) u122 122),Z4082⟩,⟨⟨Z485,(R Z5551 u93 93),Z485,Z485⟩,⟨Z1604,(R Z7077 u80 80),Z1604,Z1604⟩,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5749 u38 38) u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1830,(R Z7357 u28 28),Z1830,Z1830⟩,Z3445,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5306 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1022 84),Z6773,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 Z2274 108),Z7801,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3735⟩,⟨⟨(R u71 Z320 71),(R Z5430 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z6891 u28 28),Z1341,Z1341⟩,(R Z2662 u113 113),(R Z4219 u22 22)⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1657 u80 80),Z7143,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z4635 u53 53) u117 117)⟩,⟨⟨Z773,(R (R Z5812 u53 53) u117 117),Z773,Z773⟩,⟨(R Z1923 u117 117),(R Z7461 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3493,(R Z5005 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5333 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),Z6801,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2380 126),Z3831⟩,⟨⟨(R u7 Z338 7),(R (R Z5477 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1431 84),(R Z6939 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2872 u117 117) u120 120),(R (R Z4300 u53 53) u117 117)⟩,⟨⟨Z621,(R Z5638 u50 50),Z621,Z621⟩,⟨(R Z1736 u50 50),(R Z7194 u80 80),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z3326,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5856 u50 50),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u7 Z1990 7),Z7547,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3566,(R Z5030 u50 50)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5374,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1169 71),(R Z6839 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2418,Z3882⟩,⟨⟨(R u1 Z392 1),(R (R Z5509 u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z7048,Z1553,Z1553⟩,(R (R u56 Z2903 56) u64 64),(R Z4415 u93 93)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1787,(R Z7252 u28 28),Z1787,Z1787⟩,Z3382,(R Z4946 u50 50)⟩,⟨⟨(R Z938 u20 20),Z6732,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2052 u38 38),(R Z7650 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3616,(R (R (R Z5204 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5279 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),Z6753,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2187 u105 105) u122 122),(R (R Z7751 u28 28) u111 111),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3691⟩,⟨⟨Z294,(R (R Z5408 u53 53) u117 117),Z294,Z294⟩,⟨(R u57 Z1250 57),(R Z6875 u111 111),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2619,Z4095⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5568 u53 53) u93 93) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7090,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u123 (R u108 Z3105 108) 123),(R (R Z4575 u53 53) u117 117)⟩,⟨⟨(R u7 Z720 7),Z5767,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u44 44),(R Z7427 u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3451,Z4981⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5313 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z6780 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7817,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3754⟩,⟨⟨(R u71 Z326 71),(R (R Z5439 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,Z6895,Z1372,Z1372⟩,Z2674,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩,⟨⟨(R u12 Z547 12),Z5615,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1666 1),Z7158,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3291 126),Z4654⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1961,(R (R Z7471 u80 80) u111 111),Z1961,Z1961⟩,Z3501,Z5014⟩⟩,⟨⟨⟨Z88,(R Z5340 u100 100),Z88,Z88⟩,⟨(R u7 Z1137 7),Z6810,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2388 126),Z3858⟩,⟨⟨(R u7 Z342 7),(R (R Z5484 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z6993 u28 28),Z1461,Z1461⟩,(R Z2876 u120 120),Z4330⟩,⟨⟨Z632,Z5645,Z632,Z632⟩,⟨Z1756,(R Z7200 u80 80),Z1756,Z1756⟩,Z3339,(R Z4921 u22 22)⟩,⟨⟨(R u84 Z892 84),Z5868,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1996 7),(R Z7589 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3575,(R Z5036 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5378 u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6843 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2427,Z3923⟩,⟨⟨(R u65 Z424 65),(R (R Z5515 u50 50) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1562,(R Z7058 u28 28),Z1562,Z1562⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨Z684,(R (R (R Z5704 u53 53) u100 100) u117 117),Z684,Z684⟩,⟨Z1791,Z7265,Z1791,Z1791⟩,Z3388,Z4951⟩,⟨⟨(R u84 Z945 84),Z6736,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2078 u100 100),(R Z7695 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3621,(R (R (R Z5218 u22 22) u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20418 ok20418)
