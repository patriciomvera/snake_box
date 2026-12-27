import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s12991 : Store4 := (node (node (node (node (node (lf 1138821) (lf 4362510377) (lf 16175194319) (lf 7969930263337716285448)) (node (lf 11879456909) (lf 663623) (lf 3522875) (lf 11879456909)) (node (lf 8265006124671624773776) (lf 1728707) (lf 1117009265149542484) (lf 8265006124671624773776)) (node (lf 130304007577765) (lf 15101321431) (lf 7084387488397454164012) (lf 130304007577765))) (node (node (lf 10000375941) (lf 4362575901) (lf 811091) (lf 693635710636474388)) (node (lf 117110136283283) (lf 113813212455107) (lf 3482023) (lf 117110136283283)) (node (lf 99517145063587) (lf 119311441748167) (lf 131952670539816) (lf 99517145063587)) (node (lf 106114751783085) (lf 1013431976714764448) (lf 864791190724673590) (lf 106114751783085))) (node (node (lf 92368171745412) (lf 13624713411) (lf 2007221) (lf 792723698531827748)) (node (lf 12550660251) (lf 8707854109071898083468) (lf 11543863340) (lf 12550660251)) (node (lf 6715398561535624495238) (lf 66526963769431) (lf 105565599039546) (lf 6715398561535624495238)) (node (lf 3959857203) (lf 130857051930790) (lf 9150593983432754987092) (lf 3959857203))) (node (node (lf 1187975) (lf 116561924366530) (lf 16376496348) (lf 936857579513495614)) (node (lf 10805829787) (lf 132506252353741) (lf 918820095219302428) (lf 10805829787)) (node (lf 129204361732267) (lf 122060556353690) (lf 136355146301546) (lf 129204361732267)) (node (lf 134152566751380) (lf 1071986469458690250) (lf 7231871349203642138632) (lf 134152566751380)))) (node (node (node (lf 1138823) (lf 1405158271735988264) (lf 1080995317913600174) (lf 693631312589963276)) (node (lf 11879587985) (lf 581641) (lf 3424597) (lf 11879587985)) (node (lf 11208532131) (lf 12544308436063486623764) (lf 131950724382820) (lf 11208532131)) (node (lf 1062946280693907596) (lf 1008928926440472734) (lf 1116987273641754668) (lf 1062946280693907596))) (node (node (lf 13221666949) (lf 4362592311) (lf 2023635) (lf 972859988790198294)) (node (lf 810733704834072708) (lf 15772262603) (lf 3416479) (lf 810733704834072708)) (node (lf 99517145063557) (lf 119311441649815) (lf 100067638165556) (lf 99517145063557)) (node (lf 106114751766697) (lf 1925347) (lf 9150666024534118629430) (lf 106114751766697))) (node (node (lf 1663115) (lf 14161600707) (lf 974903) (lf 7305793449980110340134)) (node (lf 18143888236557) (lf 16040730831) (lf 12483354682) (lf 18143888236557)) (node (lf 401449) (lf 8120901717) (lf 123158993305676) (lf 401449)) (node (lf 12148170915) (lf 8121098341) (lf 9150593984532266614870) (lf 12148170915))) (node (node (lf 1302667) (lf 954875284410613892) (lf 210014103650366) (lf 7674737355146901635140)) (node (lf 14966579355) (lf 8855446076609906966672) (lf 1116978478823964700) (lf 14966579355)) (node (lf 8633913991695749628042) (lf 1843421) (lf 7084387479601361141788) (lf 8633913991695749628042)) (node (lf 4228309015) (lf 1071985919098699946) (lf 7969759126551875895304) (lf 4228309015)))) (node (node (node (lf 1335443) (lf 12550815898) (lf 132507191877809) (lf 7231889365801174908940)) (node (lf 10403094675) (lf 729157) (lf 3424613) (lf 10403094675)) (node (lf 11476983971) (lf 121510599237781) (lf 1117024658312331376) (lf 11476983971)) (node (lf 11879702699) (lf 1585320401054597152) (lf 9150422829054728552500) (lf 11879702699))) (node (node (lf 1122439) (lf 4362592289) (lf 1728691) (lf 7969876227838769135638)) (node (lf 118209782145171) (lf 1495237412451287052) (lf 3539325) (lf 118209782145171)) (node (lf 810742502000967812) (lf 9076798002144061571222) (lf 128654940913716) (lf 810742502000967812)) (node (lf 132504104607917) (lf 15772442787) (lf 1116994970223149114) (lf 132504104607917))) (node (node (lf 112711552835717) (lf 8338874188302428700867) (lf 2023639) (lf 7969930279830390702118)) (node (lf 88521223397525) (lf 14966972615) (lf 14362435670) (lf 88521223397525)) (node (lf 97318121808009) (lf 136904298930391) (lf 123159530176596) (lf 97318121808009)) (node (lf 12282388627) (lf 827433) (lf 1117021358502264932) (lf 12282388627))) (node (node (lf 1695879) (lf 14430036163) (lf 3260711) (lf 1695879)) (node (lf 106113677910173) (lf 5839167571) (lf 1053934681110429736) (lf 106113677910173)) (node (lf 24741897609229) (lf 15101305045) (lf 7822338313941447966760) (lf 24741897609229)) (node (lf 135252212596886) (lf 16175177933) (lf 972852292208803848) (lf 135252212596886)))) (node (node (node (lf 872488965) (lf 4094124085) (lf 1085498367919390896) (lf 7969786150348663422988)) (node (lf 12013723795) (lf 5973352457) (lf 3441003) (lf 12013723795)) (node (lf 15235113123) (lf 9003002018649834406036) (lf 136349911810076) (lf 15235113123)) (node (lf 16040452267) (lf 123709890961569) (lf 9150593965840568942644) (lf 16040452267))) (node (node (lf 9740061023700435124228) (lf 1581216) (lf 958549) (lf 972862187813453850)) (node (lf 1269787) (lf 8117504253868195217548) (lf 3441023) (lf 1269787)) (node (lf 11342766243) (lf 1777753) (lf 12214632502) (lf 11342766243)) (node (lf 132504104607889) (lf 16040648871) (lf 1117004865827799116) (lf 132504104607889))) (node (node (lf 7527046280383705464964) (lf 6778691653) (lf 136905708437720) (lf 972874282441359408)) (node (lf 990879889489084564) (lf 6510223437) (lf 16107233392) (lf 990879889489084564)) (node (lf 96768366002312) (lf 136354006221012) (lf 131956428636256) (lf 96768366002312)) (node (lf 3557072917) (lf 61030076604459) (lf 7231799291609604079624) (lf 3557072917))) (node (node (lf 7600842271574581133446) (lf 5973270597) (lf 3277113) (lf 7600842271574581133446)) (node (lf 123708011454609) (lf 14295916691) (lf 954875280517398604) (lf 123708011454609)) (node (lf 11068316686594672508964) (lf 14832803997) (lf 1116985074618499112) (lf 11068316686594672508964)) (node (lf 8120623157) (lf 1957999) (lf 7674737322161552801800) (lf 8120623157))))) (node (node (node (node (lf 1204357) (lf 8120705077) (lf 16175194287) (lf 8781623031379431981064)) (node (lf 10805715081) (lf 5436399625) (lf 3547567) (lf 10805715081)) (node (lf 1008911880453079184) (lf 1728659) (lf 123154631262304) (lf 1008911880453079184)) (node (lf 130304007577741) (lf 123710025162959) (lf 9150422824656682041388) (lf 130304007577741))) (node (node (lf 11074117765) (lf 4094074925) (lf 13651122103079349665842) (lf 720657308400746516)) (node (lf 99516339626117) (lf 13893214411) (lf 3359091) (lf 99516339626117)) (node (lf 99517413499043) (lf 119311441748119) (lf 136350717116456) (lf 99517413499043)) (node (lf 106114751783081) (lf 1013431976714698912) (lf 8855301946572114755638) (lf 106114751783081))) (node (node (lf 1155211) (lf 14161584323) (lf 991351) (lf 7969786163542802956324)) (node (lf 6862900449933387776138) (lf 14027448523) (lf 12080734260) (lf 6862900449933387776138)) (node (lf 2751782921) (lf 8120901719) (lf 136351925076026) (lf 2751782921)) (node (lf 3959873587) (lf 135255098441894) (lf 1117009263874310228) (lf 3959873587))) (node (node (lf 1302673) (lf 954875284410613892) (lf 210014640652382) (lf 972888576092618814)) (node (lf 10805829783) (lf 1080987069898670284) (lf 954848892238331932) (lf 10805829783)) (node (lf 6862972516324592599178) (lf 122060556288154) (lf 136355548954736) (lf 6862972516324592599178)) (node (lf 1098977826827436180) (lf 1071986469458690218) (lf 7305658325498614562824) (lf 1098977826827436180)))) (node (node (node (lf 1204363) (lf 11584834534455804051498) (lf 7584210993) (lf 720652910354235404)) (node (lf 14027071633) (lf 5973352517) (lf 3490133) (lf 14027071633)) (node (lf 11476967587) (lf 12544308436063486509076) (lf 136348770959460) (lf 11476967587)) (node (lf 1062944631225090188) (lf 1843297) (lf 9150638997438796218412) (lf 1062944631225090188))) (node (node (lf 13221798021) (lf 4228341815) (lf 2023603) (lf 999881586957074454)) (node (lf 954848892909928580) (lf 129206509461699) (lf 3441021) (lf 954848892909928580)) (node (lf 99517413499013) (lf 135804250415255) (lf 102266661453876) (lf 99517413499013)) (node (lf 97318390276241) (lf 1859779) (lf 9150449853951027707962) (lf 97318390276241))) (node (node (lf 42334217805837) (lf 15235342531) (lf 2040055) (lf 7674728331454972461094)) (node (lf 15944730714125) (lf 13893198023) (lf 12483387450) (lf 15944730714125)) (node (lf 335881) (lf 8120967257) (lf 131955086458956) (lf 335881)) (node (lf 12148170899) (lf 925797) (lf 9150666042126304673878) (lf 12148170899))) (node (node (lf 1433739) (lf 116561924366468) (lf 3383707) (lf 7969885260326791331908)) (node (lf 14966579351) (lf 1080987069898670224) (lf 819747500486737960) (lf 14966579351)) (node (lf 26941055131685) (lf 1810645) (lf 774711501595705384) (lf 26941055131685)) (node (lf 3691307031) (lf 16175177963) (lf 882780298319216648) (lf 3691307031)))) (node (node (node (lf 1597587) (lf 12550750362) (lf 132507057660081) (lf 7674611223571009454092)) (node (lf 12013707411) (lf 5973254153) (lf 3457381) (lf 12013707411)) (node (lf 12013854883) (lf 119311307415701) (lf 94568469331996) (lf 12013854883)) (node (lf 11879702695) (lf 123710025179297) (lf 9150449850652492824628) (lf 11879702695))) (node (node (lf 1237127) (lf 4362477601) (lf 1108019663920054450) (lf 7674737329858134196246)) (node (lf 819742003734659206) (lf 1495239061920055308) (lf 3359103) (lf 819742003734659206)) (node (lf 810742502202318980) (lf 9076770979996205891734) (lf 136351522422836) (lf 810742502202318980)) (node (lf 106114751733905) (lf 13134604253569890156580) (lf 9150666026733141884986) (lf 106114751733905))) (node (node (lf 112711552966797) (lf 1613893) (lf 2023607) (lf 7969786166841337839658)) (node (lf 121506572230805) (lf 16040714439) (lf 15033491552) (lf 121506572230805)) (node (lf 792726454291169416) (lf 136904298930389) (lf 136353669906516) (lf 792726454291169416)) (node (lf 12550824099) (lf 991345) (lf 1117024657037197412) (lf 12550824099))) (node (node (lf 1433759) (lf 14430101703) (lf 3457325) (lf 1433759)) (node (lf 123708011454623) (lf 14430150867) (lf 1116987274916986924) (lf 123708011454623)) (node (lf 33538124898317) (lf 15101305037) (lf 918826689671823400) (lf 33538124898317)) (node (lf 1107986125593821334) (lf 16175177901) (lf 7305793433487435923464) (lf 1107986125593821334)))) (node (node (node (lf 9463472261) (lf 4094124077) (lf 132507124760752) (lf 882782497342472204)) (node (lf 12013756563) (lf 663561) (lf 3457387) (lf 12013756563)) (node (lf 1351717) (lf 9002984002601856041108) (lf 98967321215016) (lf 1351717)) (node (lf 16040452263) (lf 123709890896033) (lf 9150639001836842729524) (lf 16040452263))) (node (node (lf 92918464454789) (lf 12953452704) (lf 958517) (lf 7969786161343779700768)) (node (lf 10671595675) (lf 8707800064226900869260) (lf 3506559) (lf 10671595675)) (node (lf 11745435815) (lf 53332287348821) (lf 128655075131446) (lf 11745435815)) (node (lf 7084346957107568115856) (lf 16577519783) (lf 9150639015030982262860) (lf 7084346957107568115856))) (node (node (lf 7527046286980976582794) (lf 55531042086981) (lf 16712106200) (lf 891820483057057854)) (node (lf 990879889489084556) (lf 7583965261) (lf 16644104312) (lf 990879889489084556)) (node (lf 96768365985928) (lf 136354476007638) (lf 136354475212896) (lf 96768365985928)) (node (lf 93091568025196665124454420) (lf 1630363545429098538) (lf 7305586267904576503816) (lf 93091568025196665124454420))) (node (node (lf 1140957193) (lf 581701) (lf 3359035) (lf 1140957193)) (node (lf 864779649745649808) (lf 1761491) (lf 112159514984524) (lf 864779649745649808)) (node (lf 11068316686594672508940) (lf 14832738461) (lf 9150666016837537234984) (lf 11068316686594672508940)) (node (lf 4362526761) (lf 7584211051) (lf 7969885227341442498568) (lf 4362526761))))) (node (node (node (node (lf 1335429) (lf 8120606761) (lf 16040943823) (lf 666609714825691148)) (node (lf 11879456905) (lf 729159) (lf 3457357) (lf 11879456905)) (node (lf 1008911880453062800) (lf 46734814781461) (lf 1080987065200279648) (lf 1008911880453062800)) (node (lf 792728653582860428) (lf 14967038159) (lf 954857685714108460) (lf 792728653582860428))) (node (node (lf 13221601413) (lf 4094009373) (lf 2007219) (lf 6272613643467817746454)) (node (lf 117110136348821) (lf 13758980291) (lf 3449251) (lf 117110136348821)) (node (lf 99517413531813) (lf 122610110881991) (lf 105564659515436) (lf 99517413531813)) (node (lf 132503030849705) (lf 1013430876934635680) (lf 9150449851752004452406) (lf 132503030849705))) (node (node (lf 1269899) (lf 15235326147) (lf 8121147447) (lf 972868784883220518)) (node (lf 1286173) (lf 14027448519) (lf 12214919222) (lf 1286173)) (node (lf 335911) (lf 6510288981) (lf 12885721152) (lf 335911)) (node (lf 12282405043) (lf 135255903748262) (lf 9150639019429028773972) (lf 12282405043))) (node (node (lf 1433745) (lf 112163408068740) (lf 210014640652350) (lf 972891874627551294)) (node (lf 14966595743) (lf 1008921229322190992) (lf 85771235917852) (lf 14966595743)) (node (lf 8633859947400709554314) (lf 120960373571738) (lf 6862963500321660567580) (lf 8633859947400709554314)) (node (lf 134152566636692) (lf 1071986469458493610) (lf 7674593206973476683784) (lf 134152566636692)))) (node (node (node (lf 1335435) (lf 11584825526706189451290) (lf 132507192107217) (lf 738667308863750156)) (node (lf 14027202705) (lf 663621) (lf 3490145) (lf 14027202705)) (node (lf 12013838499) (lf 119311307530389) (lf 1080992562758418538) (lf 12013838499)) (node (lf 1062946280693858444) (lf 1585320401457315920) (lf 9150666019036560490540) (lf 1062946280693858444))) (node (node (lf 73735) (lf 1581121) (lf 1859795) (lf 7305793441184017317910)) (node (lf 954862087049461892) (lf 15772246211) (lf 3473789) (lf 954862087049461892)) (node (lf 810742502202319010) (lf 9076798002144061571270) (lf 105565196386356) (lf 810742502202319010)) (node (lf 132503030833321) (lf 1859747) (lf 954865382295502906) (lf 132503030833321))) (node (node (lf 112710479126669) (lf 14161633475) (lf 16712130775) (lf 7969876236634862157862)) (node (lf 18143888187405) (lf 14966972619) (lf 12886007872) (lf 18143888187405)) (node (lf 97318121824421) (lf 123709622509781) (lf 136353133035596) (lf 97318121824421)) (node (lf 12550856883) (lf 991333) (lf 9150666047623862812768) (lf 12550856883))) (node (node (lf 1695883) (lf 118211393151171) (lf 3260681) (lf 7969930296323065118788)) (node (lf 1318945) (lf 1080987069898653840) (lf 1008898684836642856) (lf 1318945)) (node (lf 26941055131661) (lf 1810637) (lf 9150359772062875484200) (lf 26941055131661)) (node (lf 100617260679318) (lf 15906726093) (lf 891787497708175368) (lf 100617260679318)))) (node (node (node (lf 1597603) (lf 102816283967642) (lf 132507124990160) (lf 7969759128750899150860)) (node (lf 14161191059) (lf 565257) (lf 3506533) (lf 14161191059)) (node (lf 15235080355) (lf 121510330671253) (lf 100066027552796) (lf 15235080355)) (node (lf 16040468655) (lf 123710025113761) (lf 9150503893848021368884) (lf 16040468655))) (node (node (lf 1368199) (lf 12953452704) (lf 991349) (lf 7969930271034297679894)) (node (lf 963857191810515078) (lf 121510062301381) (lf 3383707) (lf 963857191810515078)) (node (lf 88858040197222780681601030) (lf 9076798002144061472918) (lf 102266795671606) (lf 88858040197222780681601030)) (node (lf 132504104607913) (lf 15235342503) (lf 9150539935839179931724) (lf 132504104607913))) (node (node (lf 6346382602072256233604) (lf 5704884293) (lf 16577650871) (lf 972870983906476074)) (node (lf 88521223348365) (lf 16040845519) (lf 1106020) (lf 88521223348365)) (node (lf 96768366002340) (lf 1117015867454570708) (lf 123159664394326) (lf 96768366002340)) (node (lf 12550824083) (lf 925737) (lf 9150666053121420951658) (lf 12550824083))) (node (node (lf 1695903) (lf 963883583311200390) (lf 3522861) (lf 1695903)) (node (lf 106113677893777) (lf 1745107) (lf 100064887078966) (lf 106113677893777)) (node (lf 26941055082509) (lf 15101304989) (lf 954855486690852904) (lf 26941055082509)) (node (lf 135252212498582) (lf 15906480301) (lf 7674728314962298044424) (lf 135252212498582)))) (node (node (node (lf 10000343173) (lf 4094124061) (lf 132506990543024) (lf 936825693676224524)) (node (lf 1220629) (lf 729097) (lf 3506539) (lf 1220629)) (node (lf 55528894341157) (lf 9003002017000365523092) (lf 105564391079976) (lf 55528894341157)) (node (lf 1450033) (lf 123709622460577) (lf 9150666023434607001652) (lf 1450033))) (node (node (lf 79174032212100) (lf 12953452704) (lf 2040053) (lf 972865486348337184)) (node (lf 10537361555) (lf 8707854109071898132620) (lf 10470121500) (lf 10537361555)) (node (lf 12282306727) (lf 5973401685) (lf 131953610063926) (lf 12282306727)) (node (lf 8855234388183685070992) (lf 135255903977670) (lf 9150666036628746534988) (lf 8855234388183685070992))) (node (node (lf 7527046286980775231620) (lf 117111747289283) (lf 25502318652) (lf 936856480001851454)) (node (lf 990878240020267148) (lf 62128917192781) (lf 16644137080) (lf 990878240020267148)) (node (lf 1400875) (lf 136354476007636) (lf 16107044964) (lf 1400875)) (node (lf 99517816152213) (lf 1630361895557480490) (lf 7674521149379438624776) (lf 99517816152213))) (node (node (lf 9731940489) (lf 4765294601) (lf 3391803) (lf 9731940489)) (node (lf 1008894837821505680) (lf 14430134467) (lf 1117004867103031372) (lf 1008894837821505680)) (node (lf 97318390292645) (lf 1826911) (lf 9150395803058917769260) (lf 97318390292645)) (node (lf 8120705079) (lf 16175194347) (lf 8191246156226359771144) (lf 8120705079))))) (node (node (node (node (lf 1597573) (lf 8120705065) (lf 16040943791) (lf 6272568601973985820684)) (node (lf 14026940553) (lf 5973270537) (lf 3490125) (lf 14026940553)) (node (lf 2886000675) (lf 12544308436063486623812) (lf 128652189450340) (lf 2886000675)) (node (lf 1062946280693907620) (lf 14967038111) (lf 9150539918246993887276) (lf 1062946280693907620))) (node (node (lf 11074183301) (lf 4362592315) (lf 2023651) (lf 7969741119849947774998)) (node (lf 117110136283269) (lf 129206375243971) (lf 3375485) (lf 117110136283269)) (node (lf 95119098552453) (lf 135804250415303) (lf 136350985551916) (lf 95119098552453)) (node (lf 132504104607919) (lf 7181475939) (lf 1116992771199893558) (lf 132504104607919))) (node (node (lf 1400971) (lf 13624729795) (lf 974935) (lf 999890383050096678)) (node (lf 18143888236565) (lf 14966989007) (lf 12214951990) (lf 18143888236565)) (node (lf 335909) (lf 66526963769429) (lf 136352327729216) (lf 335909)) (node (lf 12550840499) (lf 1108016365385072806) (lf 9150666041026793046100) (lf 12550840499))) (node (node (lf 1695889) (lf 116561454579844) (lf 210014640521278) (lf 1071975465952673854)) (node (lf 10671579287) (lf 1080978823360118928) (lf 1080949681804935196) (lf 10671579287)) (node (lf 8633913990596238000266) (lf 122059885199514) (lf 7084324429206577840156) (lf 8633913990596238000266)) (node (lf 4228309031) (lf 1062978719843958954) (lf 7969741112153366380552) (lf 4228309031)))) (node (node (node (lf 1597579) (lf 12550815914) (lf 132507192107185) (lf 7969732107153134878732)) (node (lf 10134659219) (lf 5436383241) (lf 3514795) (lf 10134659219)) (node (lf 15235063971) (lf 121510330785989) (lf 1117021359777448042) (lf 15235063971)) (node (lf 3154468903) (lf 1585320401457315872) (lf 9150404814656219037748) (lf 3154468903))) (node (node (lf 319495) (lf 4362592305) (lf 1859763) (lf 7674728322658879438870)) (node (lf 954862087519248516) (lf 8634004080183119200394) (lf 3506557) (lf 954862087519248516)) (node (lf 774711505958748292) (lf 8191327264458147414166) (lf 12080414772) (lf 774711505958748292)) (node (lf 106114751766673) (lf 15772442819) (lf 9150539925943575281722) (lf 106114751766673))) (node (node (lf 112710479093893) (lf 15235375299) (lf 16712130743) (lf 7674737338654227218470)) (node (lf 10478020867438799962132) (lf 16040714443) (lf 14228217940) (lf 10478020867438799962132)) (node (lf 92919941079177) (lf 136903762043093) (lf 117661971955796) (lf 92919941079177)) (node (lf 12282388643) (lf 8120999977) (lf 1080992560946430052) (lf 12282388643))) (node (node (lf 1302663) (lf 13893165251) (lf 3522845) (lf 7969930297422576746566)) (node (lf 53330676293661) (lf 1728595) (lf 92368305684520) (lf 53330676293661)) (node (lf 33538124898341) (lf 1810589) (lf 864783494143279144) (lf 33538124898341)) (node (lf 135252212596902) (lf 15906726061) (lf 936823494652968968) (lf 135252212596902)))) (node (node (node (lf 7158066364012550996100) (lf 4362575931) (lf 132507124990128) (lf 792710504392294412)) (node (lf 10403111059) (lf 729169) (lf 3391851) (lf 10403111059)) (node (lf 12013887651) (lf 9003002018649834406084) (lf 105563585773596) (lf 12013887651)) (node (lf 11745452199) (lf 123709890961617) (lf 9150548929844295155764) (lf 11745452199))) (node (node (lf 1630343) (lf 1581232) (lf 958565) (lf 720660606935629850)) (node (lf 963870385950048390) (lf 130306155323589) (lf 3408255) (lf 963870385950048390)) (node (lf 100616656707747) (lf 9076798001593970114710) (lf 105565330604086) (lf 100616656707747)) (node (lf 132503030800529) (lf 16577847495) (lf 9150593979034708475980) (lf 132503030800529))) (node (node (lf 7526974222789667537028) (lf 6778626117) (lf 16712122612) (lf 1071950177185021994)) (node (lf 121506840682645) (lf 1712209) (lf 1138788) (lf 121506840682645)) (node (lf 92919873962120) (lf 123159866687700) (lf 136353804124246) (lf 92919873962120)) (node (lf 1482805) (lf 991273) (lf 118755108257854) (lf 1482805))) (node (node (lf 1695919) (lf 5436399685) (lf 3424565) (lf 1695919)) (node (lf 123708011454621) (lf 14295916739) (lf 1080963975456096310) (lf 123708011454621)) (node (lf 33538124849165) (lf 14832804045) (lf 1080956277062664232) (lf 33538124849165)) (node (lf 4362526773) (lf 1080994218401956012) (lf 7969876220142187741192) (lf 4362526773)))) (node (node (node (lf 11074084997) (lf 4362575917) (lf 974931) (lf 972854491232059404)) (node (lf 99516339626131) (lf 1663051) (lf 3285391) (lf 99516339626131)) (node (lf 95119098552483) (lf 9003002018649834291348) (lf 11275108392) (lf 95119098552483)) (node (lf 97318524526761) (lf 1013431976714764496) (lf 9150422830154240180278) (lf 97318524526761))) (node (node (lf 756683911430455428) (lf 13356277955) (lf 2007253) (lf 7969759141945038684196)) (node (lf 12550643867) (lf 8707854107422429315212) (lf 11275395112) (lf 12550643867)) (node (lf 12282290339) (lf 6510288983) (lf 136351656640566) (lf 12282290339)) (node (lf 1466419) (lf 135255903977638) (lf 8265105231896812109908) (lf 1466419))) (node (node (lf 1187979) (lf 117111747289221) (lf 1941725) (lf 972885277557686334)) (node (lf 990879889489035404) (lf 7584096337) (lf 756690508633669660) (lf 990879889489035404)) (node (lf 58827831877675) (lf 122060556353738) (lf 16643981412) (lf 58827831877675)) (node (lf 134152566751396) (lf 130307900137643) (lf 6125057697579801018376) (lf 134152566751396))) (node (node (lf 10805715085) (lf 5973352519) (lf 3473723) (lf 10805715085)) (node (lf 1008911880453079196) (lf 14430134419) (lf 1053958870366240852) (lf 1008911880453079196)) (node (lf 97318390243469) (lf 6510338135) (lf 9150404810258172526636) (lf 97318390243469)) (node (lf 8120623145) (lf 132507192090799) (lf 7969903241739952013320) (lf 8120623145))))))
set_option maxRecDepth 524288 in
private def p12991 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7427381b50839041e26f823d036a139c1e484e4818b131c26080c5020e10d410d84a70ce611140f44107886a135c0e18445005a086c22e8475094e012402284ff02be0e9c08382ef0d7213e411b804b033a05ea062c4c1068e1bc424580c5083e1114183825909e9031606284f5079e0f2427580c909ed0316304838b086a01b4034805f0092010c02381ff041a13bc0628507019214241d483e707da13ec174862300960b7430e40c5843611ac062420d83fe0e2c10d84350c1201a402f8043008e117425384810ce603141e481e909e2032428641e98092011c1d483e907f208ac23240c9836a08da062c1c3018a086c0af80cb041a07a430380c901fa1892378c21b086a128a305c3f10c15190613382be88ff010c02381b108fd126e0218045093518de1b8834d0d9d188e11584f48c2f05c40b586168c1b18340b686408c17012402182e10579126e1ba80f701b500b6024804506d60bd41b24019803200b223fc3f3031103360af820d07b6126c23f40cb84360462063c0cd018e188c065860a819b033431b46a5807e08f231cc2eb0579110e1be822b0885187e31c863d0192187a310c049008a1a92304c00b00d202ca302c06d00be0baa066c621019a1822063c0c7019218122bac14d0d4515c60128058894b15d412b85708233057c2524117822e046421946ef8112039403c417d832205f408581628ddb004c32b867101551b1e17d86c68dd70e9c1d9463185320a3c31846e980ca040a32bc3ab08a610ca313c06700ca10220c1c1830102016225cc15f07f6195a19dc1cd041d0c260f4862685e30bc419d837f0612122425c46e786e21182372c371062d1b8e17d83608dc3024406146df85ea0c5a36ec3eb08c109ae014826484c30984003826a8db7122c25146d9889a116236bc36b05ea0c6210ac1c704291b5617a831c8da7071c0f046d18846126c1ee46cf85e60c62366c44108c11b2e07b82388d930dbc363c0bf06c111be237845c8d8b0bd41af46c3814a078a360c1b104751afe08581648d7b02940f246bb835208da35cc36d06c9040604581008d6f0ea41f046b586ea037a359c38505f60d7a358c0e7012e030a357c3f5057d1a9e04d81c701851a7617d836907020d7a23dc12d025e07240f043b187621a9a0bfc08908f60354010818302fe015c05783770d391ab61bc84608497092c12484328877021421d46ab838a077a354c31508c11a7e07580b2896b0fb41f3439588261182080c395020112c61bb8460815f02ac057809303bd12be042803c895b123c13344a588d6082a098c23f04e900be098802e89430b141724471802a099221ec43d08c104c6238847904110266008809903c204c224fc23f04cd124604580fc891f09141218432871b12341c641f581160b9200fc01f007907b60f6842b03e910ee00e803c807300dc34f402d805a00e21d9c4370765076e21d81da861710e4185430988720c22183c439060d120e25284908903120c2404475890611d2237c48308dd1236247848c8917123c2454487891e121a24dc4a1093512162508484892712842494107896a041a23cc49f08f11176258845c894712bc22e4423895a1172083c4a3084500be017810688cf00d4233469586f21a52176c04705d919ee01b867a80bb010c02e4059808601620f1c44103c5050601a8140855f01241574169808e05a20b1c04702c50596023816488e7011c2394167808e059a18cc43f063102ce01980b280af010c02b40558086015202dc04300b502de01980b6816b00cc05a431f887e0c7a18dc43f06350c5e21f8316863b10fc18e41e1888207820f2c44103c9115e21e8456818701140614275806e09d2343c4410d0d1a0e1238682826b038c01981348d4f0ebc00b467f803e19fa352c2fb06c900fe00f803e8d470424097469f811a0b1403c418f87260cca083c18f020d12de023819100f112a60da823a8377018c0dd4447806a111a23ec4b7095211f224bc043010205fc351446783260502223c1930d3d0dfe223837f08cd01f623d823c8037006c03e803c88f701fc24b446b88d611ea020c01f008119de1648078896700740204443886a110c22e8677096512ae255845c8d47008c02a46a1803a19fa161c049058601e224bc04301aa1a8209ac08f016504ce25b84a9092d04b609680050265041e08381348d43008402a469f82120502020c03100810456168839e8227044c08a8432809b0dec026469d887e1182221c44308cd1a6e220869a88d711ac253c4a708b91a6e0e281e08d33043400b4695887a0bcc1a786948d2f11242334695814a0c6222cc43d08b1122625284888d2710f422584568d23084410981d302c911de25284768d1f08ec346c1b9034e01e2026c0f5009a036a176c19702c90b8e171806705d9098e001801304c5077e22081de8d171a2c30082810bf51a2e14b82850bf11a26033807501f91a1e0e381de8d0b01b40388016821b043408784328d0700dc16582748d03109c21683308cff020c01ec0310079041604780aa81ff041403180fe88b70fd42304335887a116a01fc031010a054401f432f866a10a4197439b8736118233ec451066119ee16282748cf30dec2304677896a129a239c11102c505e60bc845d08e61284256467586e61182339c4b5096519c617b82f9002d16de16d82df0b6d) (ReplayFast.packedGroup 6 0xa0c31641f986661a7c19641db885611620eac159003e05520e6c04f03bd05be1fb8460809b0de418c40318062138402681cd038e14e40fc852e809b05bc018c4e1009a075401881cd09bd00c602680310ac10756270804d038e14c2026c3cd0062149c018843709c206fc0e383a7009a10c4299837903b5074e21682f709c905de228843302730eac2104101875a04e41e140ef8926005a06ec02b04ca02fe00a812e809f04840948016809b00c42af8031009a13842188425085610bc0e6857f0062162c1d384f3017e0dbc364836506fa1a44109819902ba0bb406e83c70b1a013c165404d8202118c27081cd084a10c4018804d01de1582026c0310b1e00c42cd83a7017e0dbc364836506fa0a7c0bb859504b601342464177809e167425880dc81df047421b822301dd05ce12d830b08d504ce17e865681bb0fec06e813307b505be018855e809b05dc1ee816f009904060188552809f0fc433c404d82e609a2018c04f03a60b3415880bf06de040417d837d070a0e1c1b2821100620754059834f009a12dc109434f889a0b2c1578333000e0d3c22442cd838e120424a81e085470a8c099846885470e9c1ed404f817e0dbc02781d302020bec1c2836504220abc0e381d5000e090402c84e70159074e166843109c1013e1b780bf0546188408082fb070e0df435c8031054a08440e9804f0d221ba406d42a3817e126c15142cd86de02fc364836509c60b32151c0bf0d721b2415184e30711123e24782648337066c08944fb80ce0e22231c0bf09011126056805881bb0fec224846280b3036406e807f00b113e609a867c89ef080c102851c8983156c1a285528403080429141f783ee1302271c06909c50b36166838889e3010c024805f00da18e21a0c4f1068a0d02278c4f7069213c227bc5bf0686170227ac27500dd13c619e85c889df071c05281e089db0d0c2aa41d383a6075400b43b3808a010c06e41038206036a0fbc4ed045a0ecc0fb853e89db0ecc2a344eb81b2037403f810289d303d411d44e785e60d3c18b44e587860efc169c2d304e9138e039869089630574109449d87a60f342e7449981660cda0edc223023a076a24ac0d10471124e22983ad0865122e01080818102015223bc45106b50ece10181f90a6d0a1621f83f10961094e14b8291050a19a20edc4ab08ee120c0ed8253076509ae1b582f504d5121e228843284d70c5c36b824104d5094e129809d0639113e09e848a86170c2c24a42b1839a0cec22782ed03dd05de12d8499093a120c243846b02ee0ac2211c45303e503be211849301dd138605f821089bf07e429d44bb85c20e8a0dbc1b7034a01e2134c2b104d20eca011c02300b9128e2158456891b096c21c84a3095612ec2438483056205c4235424f849a093a245c4530919012e02584a3090e0ac2185c48b0615134e36d830a899f11441de42cb848e0b2c157430788960f1a15ec2fd002d0766185830703b20af2265c08b05d513261678408898f112c1de44c388ae0cd4226835685ff0bfc21944b7896e08da077c2590dd5033e07780ce832f06c411b41118222065c0b443418aa60d042a744c18a6614b40fe852889770e9c3684099811e026225cc6170c19033610d80cc868f0a241a3436785120d9a159c36d05650b7621f82dc80c30dec030410186de1b1a072c0e5020111ce0cb8472893710c4108448d839a07ba242c42f078512060e38210888f05342234475840614aa235c25b0dd511961b8831886a31a2c144835088bb0f541e98578888b042c097444381d21b82210c3ad002d107e11f867a85db044417643c587da0ebc15383e087830dd41b1439786ee0c721c8c39708c10e3e14a829b0cd10e3613b85dc868f0a041a3438b850a0a442f94367852a0a74335436387e611821a8c29b053a19ba1a3c27b0be90ba6220867880df0f1421383c080c30fd402982c08063018422b806f006e00c4140829b0bf901c6226845680df01c4037844d0711018619a807100de0c14262834708ae10ac226838900de018401a803305d208ac2648211047202fc07e4347898a134c19c84cd04521a5c1c684ba860b113c22b411382260502127c24f086502a60498005039202a2177c44108b50b76179845508650af6210830507650ace15482be84d3121c24a419d8096108c24282b28313072c05081e282f70fd40298188820f010c02381a9018b04940c2406b89961a4c15e849b098e0314036806b008e13cc2748269033a0dcc288802d02f61024083850e84d313f4025850b09fa010c0078001005a1404134825b0456186a15ec0c5057a1372076c439038603b215ec2bd05b90ba631581eb0c8d0b7622b806d00d20124022842907120d9a15ec06900be18841b780fd047108361a886d8818b0314263419d86e6182a062c4c1018a086c024804508860d8a0bdc0490086003c00083ed0c81041e11584b881db08ac06540c5818a0da40ff84ed0192140c1e48504818b130406284c701da12f4021804506f2037405281f9098503b6083817b099e0d1c07686f1091a0e3c1be819c83d30dec15e419d809201141b7836282f7010c022836f01b5041e26384e30de21234083817b01da08f427281ff09be0f240da84e682f70d1c0248045071e0df41b1410789c60d1c378848d08be0db427081ff09be041c076839105ae)) (q (ReplayFast.packedGroup 6 0x1134296447b806a00cc0f68693099a13b426d445d87e61b321e1c02b08f5066e217842b08620f0c0cd858e83330f841f381990a1d0c7e1bc831e87ab12742e883cb0ba9020e041823c87670f541e6845d07ae15da13dc27b0765053e0a78040887310dc21c85c286070c0c18080168a7704940f241bb81c608e40dd446f811a0baa067c46f019d14d621882f705f2013c36143bf885610bc1df45118002144223ac4750a85047e1e6856e80f7047c0938016803301ec00c452b85e61b9220ec2e10839142e17d86e30d6219f2282c42b084a10c42bc43ff885e10ac2188117022214a41df40e781ce0d921a2c3450a75036e21f80da86970a942bd42b3811a0aca18ec4510b810aee0d8850a8563114428240d586d61b1202bc0d500ad0a661f5852a85270bcc29a428b801e0aea0bac2fb02e902661f583fe8007000c04c425b8562096a143c23f04920c7213fc0270d3109e61b983a4845708ac1a5828704fe09e42fa422b84560a64149828b0bf10a6633482990be508ae115866a8a77165401844bb86e612ea115c22b0cdd0ace164859a81770e1c05d42a9855214ec18180ab0052008415944f986ee0c5a269c4f907410cce199808f03f1076e0ed81de86ff0d4c19a434587da19e20ecc34504b20762113c22706fd0f3e1e781ff0a71103e2078460884310842b382170ac9108610f821b0ad100de01b8420894b10e4269407f80fe12942b94011849609d2002c005002202aa252c25509491256051809f027101fe12c84a480b701fc02d42bd812a0af221ec3ef087903be0e2849501dd015e03f802100ad051e0a281468b9f00540b1816703320f122e4c011000604ba1cbc3f10ce908ce17982f70465097e12f83968a1b143435545c1875609c41de457587ea06322a0c1c50d561a6c11b81ef004e15d2115c34b051e17ea025c225009508a609580a703c507a61fa81e8833b0674114822b0a8116fe1fa82c186da0b022cfc3ed0d6d116e173845b05ce0dcc175459d876a0eec21945378a6e0e922cdc41105d515e608b81688a6f117c20e407580ea018c17544c1800e0b4a075c69306b502d607580b4831f063c19b434b869617dc141866c869709dc13e8600869313041a4834a89fb077c34d8327804e02aa190c5430a7e046610d81c3023106b61f981ad0af108061938321086502ee1b780ba82970ff427e4147828e052c2ef419d840214da061c2570339026e04d80c287670a3433740db85e6121a056c1b502b500b60528379076500362c583cd09ad002601680090086003c0058001001a02ac056836f01b516561fa8678820f011c083806a8b1f10ac21783bc871f04f40ac428985120e3a242c391083908562158484808f011c02282148b171a4c26e457f827a06b40aa457b80260c0435c80e781ce0d7a2bcc125030d15461e3868307c1080e2a282030a5d11fe23f806a8a3f0f3428f4205840a147a1a5c34b0aa1158e2af85558796158a27fc37709fd153e21f86ac864b0c94341453b8d72110c1af4471800a11c2273c43f09cd14d631b8371069a14c6014831688d30ea4234452d86f20c72295c3fd0d6d022e02381990115145628b851903fa1452118c4290461040622881010a0a005a294c19902d1147609e815487ab0f542bc83cb0af50f561ea83d10ba5146e21f86e68a23003c132450f822e058a275c06300ea0b9a073c0e90185036627580e301b1025e04b80e6825b04b4351850d838a009c0f0450b87e6061a284c2a90d71141e04780b68947128c0ef4505875609c41e14503814a1a6a280c43108560cc224ac441092913fe1f6843c89fb0ea41df44f7855a0d7a27ac02b02d913ce07080c289db07f426244e786d6118220bc3f30362105a067c221019d11a61f584688617014c18542b387da0aca249c369092502f61b780bc89c70dac36f42bb802a1bb215cc2bb08be0ae2270c1ad024a056a0d7c1af034201e2131c02904c602aa26fc12503bd133e0e581e08117022c33b44b7824a1a1a258c18d031606840b44103808a010c08142bf8086012415f449b808a01241b243db86ce0f6c2fb444984e61004267423388a604f4272422f845e1964119863c82eb0dbc0ba434f81ee1ad2100c2270a6905d617683650d6603a403c40df8402112427b834e81b7037c06d809f02e912560e2865689270e04371446987fa0f8a17fc45105fd05d6022801682e311cc166410380be01a4081416d809211a20b5c16b0ca618640b8864282d705b40b581750c2905b6307816d0c7d12361638388859b01bc1348682817b02f4166447d84d213d20c8c19102c5039e07380b4837701cc0dd410b8216059a235c0e7012e02ca234c241002d118e18e844d88620782224c4f70a590f6e13d85fa817702ec1b0433d867a0f6a210c23f07b9070611381c1019510661a584ec87ff0f9c1ff816287f7027c00b43dd8392072c00b432b839e0f72191c32b064610ca1eec1d1002d0f6e2d5822b0b490e16172841883d3014c0f44231886207ba117c22f046218ea100c5330402151a1a7c2070a3507ee2a3853f03f6148a19ec229044e167a105c217044e082c23e84688127024c04a8432865b07440f7430b86f61aba176c36f06bd0b2e16c82ca859b0c0c1b042cb84aa0d1433642b186860d242a7426988a20efa12dc553067a155a109c62f0bb2) (q (ReplayFast.packedGroup 6 0x50e02084a30bba06e412d83590476050c1a8839b04c208fc1f882d3083d0e6e1a88683053601fc1f882b9082a130402a429b8cda0a6c2fb4143888210441ca814307b60efc1db423b87a207f42af414783c61aac11d84a3028e07f4291423b88ce08ea014c02904cd01062ee839b0af601021dbc4990cf50e6e2ee80c904720edc236839b08f2117c25281c9025e001c08a835088f30e6c1db846d0bba105425281c9025e001c209c2d306a10e6e2ee839b082608da1cdc239076e1774220839b00e608dc2088441094a07142bb446d8bba0d6422b842b019212921dbc1970bb9045613a81150d110e6e1cd84908613104c1c842b585a608261db824a803300640f586310c6900be01785e682870ad4130402f8c9a0a3c3284019828600bc104847908da0064308828f0c25079e18481eb03ce18a2184c3090c8914c62e282550b7500d601a8530817f02fc13345f9888e08da2eec1fd0bb917ce0ef81e5085610bc00e80928bd308fc1a84131856e04c22f2c013000e02aa2f1c0af03c91786032807301f910261df821504de10222efc67f0d4917763498562822304440e2810489930eac03784c904a116b6162846e8b0f114c0f7401184961a14008458584ce0a222abc39d047914c62f285e104ee178a01ac035051e0a0c3244035806a193a292c5e90c060f642ff4517851e09f4319439f805200ac0f24131873e0d44168813081030fdc04082b88a27007c01e80a703c9141e1ce82388a0b0c4c212c25d08490cfe2ad833f0aad13f6171860509ef0ddc17c84f90632097405084d184be0732266c4b300820792054c44708ce077c05481e4886b110402381c70da610d41afc42f07560d7a265c5ad02be1612262c15f0b0d123e23784cb047904160ef81e1004e041221cc3b503e510d61868432833f067c0f243438686134217dc6a705f5109612f81e0880309c40fcc35d03f107a6215835d0a890186030816d03d10ffe35e80a5078612720dbc0e1036d0fce1f9851a84bf10c412f43ad884e14c21a5c42507fd0c0e1bc84c4855300b427b422986da0d2a112c435087108861b682a881df1104077421f838a13f20cfc029015d044628384cf016d031629d80a7096e06a406281110451013605283030099054e28b82250a49014e10f82210a2501461fa81250a76137c0e48053015e01440c681530315014e02984cd02a7067c0b440c589be04940a9801b007a03140328504852710bc215843104a213241e34229824a100406241a5888208a4247417788820bcc31b8293014205da09dc51f034a04ea1afc3ad06bd0d1e02381c70da602841a34487808e121a2ecc495009e07922e9c2710a89097e0e4849504be0f7217cc43105f2170617b81cc8b0306a40ad4577886210ac08983be818303041b2419b884a066a2b2c237047203c426a4499802a004c003812f0ac90bee37081e0817b14d4094812107d902ee05d82fb017a12622a2c431039607e229ac1df03ca028c1ee44db80c6019c07a84da87db0f741f681e08a3f071c34386bf041d12960ef81e1064f172419341e38392078a21fc25509490d1e21f853485130a241a385f3051a17e2074c0e9071110861ee835f892a078204dc2f306d60d7c1b28577070e026a20fc415083e01ba1e7c36901cd07f62b983cd03fa03241e744018036056a0fec11f03ab14e40fe85448277019409d81d4879f047c1e7851e843b1004139806e8127024c05542078842081c10e82250b0114be00a8007025d1476179833681770bec05d411f8a3a15cc229811f032e14bc0e286ab025a07ba17ac2f506d6039c048836489f7018c27d452f879a0816102852e8aef10fc17a84328517001c1454495814e1252103c2210841047e28e811f040e147a298c42d076a0cda1ebc5310631047e1eb811e8a8b0f342a2451d8ae614742bb859b827a15d622985748a3b06d428e838f0af719fc2544577879a080a2bac1c503dd15ce1e683d30ab912560508016890f1b4c0e381df024204a422082bd090e05dc24a80a10839121e15e84868adf0bf40bb452b81f2134e0d9823c883b071c0ef8129080f0844369809101550dce1f8841c85c30bcc1b882e0869b0d3429542e18c6e0d34269427985c209e2177c37305dd1016202840700f1045e08b81668ad300ac25f453585e605da257c3b107d105560ab84af02a9036623580d8860702942264233885a08ca0f1c00503c500ce019830284ff00cc13f44f7806614d203dc03300f506de01981b6857b00cc15e4139806604e20bbc03302ed1256019849481df00cc07742c380660b0a27ac03309e904060198100811700cc04541af806606ba0bac03302e905b6019816c87bb00cc1ee432b80660caa26dc0330d1d013e019804e851700cc14544d980661bba26ac0330d1901e60198078802f00cc00b44bf806619c21d3c4410db903361d380cc80a70fd4029818a88f700cc18184f7002d0ec601983b0839b00cc0e643fb84ba13e21f6c03301460fea019c0330896115c019403584fa192a019c4db006a11ec01981b509b20f2426a4033806612fa0ffc3ed06e61b3201ac23708f500ce26d8035006607b40ff44c5814a1b0c218831883ff07fc262456787e21b322b2c0ab03c5035e06b86c088cb10c4232452d814a14b2276c36b0da90c7e052831e899b014c2ba449d814a) (ReplayFast.packedGroup 6 0x4419a849d01f902a60208011066a127412d86cd07e2110436586ab03be0f6c054829b015a08ec03f40a9872a056c1f884a1081a01942bb408389b61282020c36f002100e617b802b050a099200cc5ed04ee17ba008c0190022144c26681b30105004602080c90082004400c80a901ba0e7c01c81890d56077c34381e502b6041c0e4803707ba064418981a30366097407c8350807308dc02081b30346053409080dd073e00640708107084208fc12e803881f313ac0be4039842a00e40f0831306a1038615d804081bb010405480110032037435581df03ca056c0ab81070862072405381a30366108407c868301c1037606e823681f30ea422082510b3a0eec1dc81c70a1e0fa206ec041024204a400880190366037402486830842038615582a705ce0a2206ec0410366068c0a68121025202a43498011003215d408382f908420ebc128826f00f2037422f831706b603cc11c40dd88821adc1f382b5038e0642054c1250b0102060b682f480fb06a42ac82db0a91010600880410d56077c215842f00fa02a41f583fd0aa101f602084a3076501060088019088201041f586dd00fa0c3c18a86d303c210ac21781cb039213d40cb819880fb010400c801107d6146c349835b01f2029c0cb844508d1010600c80410766015e22b833508560c4c0f040418766004400c837f08ae0cd427f82e30856109c0f080a7062210f4222852f01c20a22008c0190082015c1b880110d56077c0f280c50392029c366842100fa09741fb80c900221aac0f28019008203140ef807d014e0724210823f033501f6008807d02ae08dc00c80570022077c1b886ab088202040d3840f0aed02060208057002200640ef84310dca141c0f28371047205fc0d0407d8032015c00883710d9a079405386ab008201f40548237036a0202054c0a9046d01f600c80570022077c21885070dc9004600880c90082004400c807d050a037203ec057025a17e400c807d0dca04c621481d280fb004402b80410032110403e40d58426145c0f1407d8a5e01f40eb807d051209d416880d480fb0c242ab4011808204b4062801900ae004403e8371026213dc0ed413180fa0dc406e81310d9904b62cd8041021304b42ba407d86e20c4c34d80c50a0a076a008c01900ae01f400840c5808e01aa008c6e505ee10a421680110bf21392008c6e5085211641b8846303ba0284053844103de042425f801107b60d0c26e407d8032015c1b88463008201f4062837103430a2434182b903b50316283805680fb125c03e40578082006422080570d56077c34381e5039201ac0538421018a0a140fa8313047e0c541a88395034107d602b801909c6128c1ad40c58032015c0ef81c903ca029c02086ab0d0e01ac21080c5062a09740edc3f70d990316020805703be072434381670862006406281db09f20444171822b0d060ecc0ab829b07720f5414a8524818b006402b81df0392079405380410d561a1c035842108820c44062846083c70e342ed405780ae032402b8019050a010406e805700321a4c1ad8111008203e405386a3025e14bc08784e508520c5c22f81e3082610520f1c67b07b5068611e868903e902060eb8080830f139c062c22907ed015e020801901d60cd408880570252048427e80c5030e0e3c08385e90841061e00c80eb09c503160908129066a11040d1814d02ca15d408382f909ee10841fb840903c21aa41ea844109921a0c15a8525052a0a6a02bc0eb066a0eca020c019008207940ef81c9032e1a1c35580c5030e0bbc1a581a1047a015c0c241a1885e10ac0d08467081213920c3c0190082079405381df018a061c22f83f503fe078c11b41ff88621aac18b8511006e066a0f1c04103be07243558019018a119c0d081e5014e065c18981e300921a0c149842083c7010400c81e50d0e0bd20c3c1df039210ac2188687088212c40f181870af2178411a41e383be07240f280a7008610840cb86ab018a0684233840883af1a0c14441a985b20b7c2a54115862a097427884948083010411b411188320cfa07cc44d0635010600c818109cd00662208019008217ca02dc42904a1006611b80f900b606a400c81e3033e077c34381e5085e0644057800701c21a4c1ac80fd84b60f6a070c68305a60fa200cc69306b203e41648107029a125c09081a3035206cc0da811100b608b41d48239003207fc079803900f2101403782cd0d6e09bc22f81148033096c1ac81d701fa01d434480e109020d4413a823f005e0a6c0c88019051a180203ac2e300ea0acc161859e85970e7414442c981f20aee0a6857482fb0b9c16482c300da12ba01cc2e709d600e4164806e828316dc2de85c70596173207cc2370282078c02d80f903621a1c0b5c19108d1050611b81410da603e402d817d08d1050607c823703620c9a07cc3b30282078c355805b03b6077c34381e506ae10bc057800104720e6407c80f3087a10140b58683046e06441f4416b860e119c11b414182820eca0a3c3e307ca01241d8414180b60cd422b842b03c2009c11c835701560e6421e85c880b71774020805b028212a40a1c6a103c90506266805b8bba03240208687046e177402086ab03c6128c0a382bb0286059c12d835908ce05042f0837300b605ac1cd856d079a15aa1cdc3d103fa162215dc2bb0a52105a0a3c041028d)))) (q (q (ReplayFast.packedGroup 6 0xebc1f4401f85420942008c58d0baa16cc2d480ed0b8d002e00f803d003a0792002c185031a0fbc2bc4001800a000401f80250479001600081e50d4208f4000843b03c9000600286cb000a000434d80110016035c22e40118002004422a80050a0607142868441001612b4030805f00da116c18280fc80c300040e28011000a1104005813300f1002e0358001800a1b2c0058197002201c40058005002211040308001001e017c036802d08b6099c07e40618016018425b83b280c3001400580790d76019c030823c80f314d4091812b07d9018600280f101ea002c0088441002a004c003807902f60184045845b078a01dc0b44079832602940c181e080cf002c00284410b2a064c35e81810a9d00de0098451080100d6096802e801708dc0628005002200dc03c800b036a06e401a81e1014602fc038835d088203f406e84a106f60e5201ac005018a002c2b2842f08920042005c0c5006e01e422380050022110400581e10146024c09780bf00ce043c07e86d90646080406a803503d614f41e58538812700140f080a3013e004422080898ade02f2005c0370856077406280790016019c1e180050022115c07e400b839610ac0028011017a115c0054079800a004424e83ff073e02b41328241034606cc0ba4037800a077c00880c50d7a14d40f2809f0d26002e21584310801001611b801100f211540e28005047203cc0058541069a0bbc0d2400b88aa0714286869b0d56110410f8093020a002c0f9814d075a00dc1c181ae80f308dc0028079002206d40d880c5047203cc26a838305c2050c2528431085609cc0c74079800a004410680db00f204941d94079846e031407b807903c210bc06d8011088e022203cc011000a078429581a301b6072c027842b086208e40798079028609b40c740f781ee036c0ee80c5000a00440bb84a481ef036c06281a3000a14ac0138011047204d4079807907060b84055801304ce09cc165832e81b7001400880db041a0eca044c239011206f40ca826881b708dc0d181e503be00142958107085610c40088239026a03cc0c7827300f1001634980db032e00140088455038a05f400286ab01b6048c08083f50022071434d837705ba045415f835e81b70014035c01108aa150201bc1c50949001611b810d036203140d381b5000a036c008845104e613540dd803703c210c411c835d09b20cc201bc10d036a06c400280db0202122c035801104e209cc22881b1018a06d41f8844103be10c4217803701ee0b04159847c821b043411b41138882056c01381dd0242015c1da8158821b001406d81010b5a055c086811303c1043608080db000a16b408681578002010c024849f0571043600280db02020044220845104e611bc0868157092e009c0ee806b095a16fa0abc1df022700dc089410d800a004413981a3036601e400884870202036c1ae836d070e142a035c1dd0949019e033846e800b036c00284410002003c02f806d008e01ac23f845b0b09001600880db02ae07840ef8027000a04320abc1e90021043622882bd06ba0cca06dc10100220ddc2b3810d02ae09c406d4157808e06a403540db86be097c06d410d8202055c1bb856700220bcc2208451034204340cd81e101b6029c1af812f03530fd427841a18336077a0abc101020e13dc28283770ace004417981a106be0944150823708de0a22080c01102ae0b8c08086ab0d3614340d481d308aa07142208093020a10e20e9c1c508aa110412582f3014209fc288859d08460ca401741a982021a6c0ab82e301f106660558091042104060808071002103e614480f906a104060cc810702ae0b8c008810104e20684130811283430d7c06d81cb03921762080c15705c60404130828882030664083823700220d7c06d81cb0392176400381a1088e04020d0c199020e00441af80db08a215140ab82e303ca0c4c144419982ae0eca0c9c35d069201fa0c1c271033505fe0e2817d820a07c20abc69302ad04e62288139078d055e11b81b503fa05162af83d10a4500de1cf8036828704d426780b2825b17a413340fd81fa044e1ae802e811b0e941d0808d072a0b1c17341098062084406983a681fb0bcc29640f98626098a07bc1930225019e03b806703790386332828f0cbd00be017829d05220a5c2fa40dd87b60d9c1c5401981ba006413e828f0cc1037632e85eb0506196a054c3a900ad01fe1718261005d015e17f856f002d00ae1f58484804b19fc0a14011802200942ef81e48023009400880a30d4212cc269803c804b00443658011005600941ab804180ae1272015c02500221b2c1ad4025866a0094054802b0022010403f80ad805a029421240a9804a0e7c0088303008201fe133823f06a20adc1744041804a004401cc08304c2144423880a5060615a418c402580221b2c008831f04b600bc0128011063e096c1ed82c5091d00be14d828d052a1802012c02f002200e4012805700fd0096008835906b600940168504804b02941a7802501ee1b0428d80410ae100e60178011015202b4052830300720c62056c02f0ace0982054c02f0022020e1bc837b04c100be0178011093a01fe36583568083060c274402f832e02a4017859b021100be05680a90082004419a849d04b61b341f881970d96031404180c9053617e403f8145005d020e1f88082815b) (q (ReplayFast.packedGroup 6 0x2607685d0800b171c2e682f10b95000e0018009001600940428087000a14dc19a806a800b0024005803b000a178c09280090016018c000803b000a021401280030d26006417d85e302360ce4220819d00d60e5c01580bf004607f42b0809d0aa605cc2a64019838e101a002c00900160194001844106e20d4c00281c70d0e083c26f812102ca1b7403540058012002c00d8065010a110400c84df024a10c4215800480330024005800306a60dc4043800100be02140128441003e077c0f08121092a028418680190dba0e8c20d81fd06fa0fe42b085430a4e14fc2a381c302be082a00fc00306a60dc422084310396007c1cb81fd01ce0a7c2af85270a32153421b82570095007e004800b0862110402f803b07ba072c001801984520dc4230806707ed00263498009038e1b4c3438129033200240e384df000611041b880190dba04ea00cc001007e02fa004c0010032017c03480fb0011006600f802903c210ac22c802903c2079409483dd003200841148260804300a40f281e102520f7400f801900020674010825b008500a600c85e5003e00a419a80010032179400f802f008a00d4072804f0cf60372027c441009d0146331865507b2199a022c02f0032179400f800300d60da4022404f8a021a0417f81cc808b09e4220808d01ba044c33d40438cbe0a542f8402f805e007e00f869309c201aa01fc3cd0ac500d60718142803f1a4c00f81e1039607940908129002e00640018359006a07842158431007d008e011806c807f0e0434e8247066d00d62358492803f1a4c0018441003e07f41cb8562803f000400c8225003e07f419e85610642149a00fc019067200fc000809d040e15cc2a9843f0a99006600c84df0a7610c40e4849500aa006400183f306a601aa00cc0030032007c23281e0803f00640018371014200d418b801f00a500d621885c0803f0974268401980060dc400c81e503c2118c09081290862072c0b683ce8033000c1b880a1061a0064279839306c10066189830d00060d4c1b880190002000c22081fd0a32149c1038397003e0b5c2af854d086e030a00fc001074601e4221832506c90066050801f009e061c050801f0032013a00fc00100060c4c053844103be0f7400f82f50452091c1fb839100f1007e05383dd00330c340494003800203fc0018047001300240218045033a031c25e40038032049400f84df0862071c215803509c2000c028819f0002018200fc01909be10c40e381c90a76125400f805587f6014e13582f4804310ac2e9401f803214ec26f81c9092a049421881c7085600d400083130042137c0928431038e10ac01a84e1085e007c0ad40198032107400c800300a600040fe819d066a0d2429385430a7e15842eb811880a7007400cc00103fa00640e386d30422027405c8071066a014c28c855b0a8e157c21b80ce8033000400c8335000607f42a1853f0386015200cc001000600640f081bf0856115c02a405d810e002a02ac1fd033a149c2a1855f0ac210dc06540198032077409081290842110407580130add0066000805503fa07940ef8189014e10ac1ee845706b60064005801b010a018c059833d0856115c1ee81bf00020c7413883f90a3a0df429385430a8e12e4105401983be10ac22b81e506260c44000844100ba0d6c0fe833d04e2006202ec39502b50156001805d0d0e1b4c28f8121025212540328077097e0154175808107f601f2040c31301020a9403e4081857201f61fb84e680e301d421a405d80ba0484094842100e21b5c009812102520204271407180ba04840948421002612fc038836b09da05b4073407180e201d6225847680e301740ee8121025212fc220835f086501760ef842b00ba1164035c1fd0ac501760ef8003039206242ec805d0016189c18e80ea80bb077c0e481890bb207940ef815b000210c4189842f00ba007e17185ad003e11ba02ec313004301e412382f48007000400184df024a14ec1f784310856071c01a84e100ba02bc0cf8021031606340b081ab003a067419a8075069203842f8406185c6067403e865d052a17ba02ec00309be071c21881c90a76029c0498420806b1104005801b010a0194002401d86ae01c41ae400380d600740948003006a078405580950122142201ac1c707ba173c030400380d6130c00e8129024201ac0008003006a0f7400b81e101220d241ae805d01fe08440ce861f0a2900fe23483a905320ff40b8403580260ebc05586d3055a0262001c00101fe0074035812902420b8c001835d015200d4000803f029e026a054c441016e0f7405440b785fa00da001c105000610c421583dd080202da029c05302a503060f3822f0b420f342d240bf83aa157a04cc3eb01320f82035c01d024204a42108013097e01ac04986d3017e002c27d836b08f502fe00984bf06d60ab4060847b0712123416882d5078a03e204dc11106b608bc0f385a50b460f242d0409380260dac15680e680d700740908129068e01aa045c46b042101ae210806b03c210ac1d782ad013501b6063851480d711040ee80a8803b07940ef8687039201ac03680af003a05ac0ad406d80d60794343822100d901e60ce801880db0004343819d0d260b8c1ae834900fa1992035c1df03ca1a1c0e48495055a0bd2030c42f00c20f72033c2ad079d018615384b4807b) (ReplayFast.packedGroup 5 0xcf4004800b84c20d6412d800a8013000c00281df000f10ac218837509361a741c080bd048e02ea002c003000a071c36984df021200240018005038e13bc00783350682000426f8031008e02f400383c50d0e1b4c04584410422083c06980d108c20f7c00882490b3a01fc0a880c080230984011400f8012001400184ef06ad00260028003008e02f418e80078006001402380bd038e137c01883af0d0e04a409084ef0882001c19a805706ad001e0028003038e137c22084ef008e02f41ae801b068a098417182090031001600180010042001400f80070012137c1a581ac801300040018005003a007c00381fd067a00540b38009048208fc122831d077a01d419f80510ac1002600a8167000207f424e84c3067a002418e834106aa197c0078654800f0fac1d7800707c2137c123858e801f09640074007800e004c00a83c507d600a40a382ab02c606440328384801f171426285ae800b007c18e800f000600041e281fd0d260cf4002802b047e0c2c24e801107960022002c06f0b1e077c0f0814d067e0d6c04e80a50cb2199c2058004801f003c11f8003093a000413882e303fa1a4c1a08355067a050433240238756016c1de400f8006003c01184410049008e00f8003093a0eac2638022804b020c13080a50a7605ba007c0070026003c00a801f00060ebc01783e1007a117c1f7816300e601dc180847b04a20e24012869504c1009600f83af005e0f841f7803d08e6000c0038013001e009409c835b007100be017801f075e131a017c01f000609041d78025893a008e1de845106aa008a00fc0030002007c010c0210179007e001801f0056092413880248057012412380bc801316c42d385890012170a00fc6930056000c00f837b005e000c00f80ad00560dec0008103017a090c01b8024805f000c0008103017a005400383ab00660942015c01f0006012415280bc803b0cd422b842b03c2029400e402586de0bb41b282d501d1007e00f8003004a01041304025893a130a00fc003003e0092014c3af01310096026826101ba017400c4023809a0b8c1308018803f000c00f81250d7a0d72010c36f0205007e035801f07f20a64000800303fa0cf41ae807506b602941bc82a901b20cdc1be85610a4e150c2af815f0545007e0018049017a090424e82cf003e0d5c010401f8882000c02480bd003e1144127401f8006012405e801f04820b3c010c01905ca021c06e401f8006012405e8241093a0d5c2158003009202f4120849d049a004c34981f88033094c00c401b87fa100c28f401984f619b4140866a8017197c32a85310016132c12a82590b71002e12b82590b69))) (q (ReplayFast.packedGroup 4 0x8642c9400b8d7600143498003023e113c01240058bba03241828013000a002c013813d05620874249869d07020abc25d81b706e5004e01180268017001409e845304620cb40f68097016a002a008c4750b5500162278005004e047c00180230022158421b85430a8e14cc0e08526802315fc0938014800b113c002811f000610dc25584a70906122433980210ab607642a9400586b60dac1198453002204f40028013062e007c0f78017047e0852013c11f0aa9007e0e8808f003d0096012857d04361642012c2230432160a011c453027a052a010c5990b26165c1138590803f04f4211401d8d4607ba004c1230011006e35581230d36009c0e284410516108200ac13d05620554195801500f50066229817e802b02c4211401383de10c41eb4011839e04dc0f7400f886e04740bc400d800607da005c36906c1002601980ee8007166c001400782be1582002c3190d9e04c2001c441000600141ba85dd0dba001c1b1813a800f001422085dd072e0024092800500061774003837508821b740858129024200040fe8693067a002c052802d08420a1c0f080590b1e06fc05c83f90a8615842af80cd0a4d001e0028009000604a400381e1013e1104006808880130004001800506ea11042ee86dd03fa077c35e843108560f041cb8457022e) (q (ReplayFast.packedGroup 3 0x1426b4003800e002c34d809f0d56114c00180088017001c0058019000e07142c3813f08820a2c24a400b8d36001e008800f0022002c0648007000a1572008c305000a157a007c0050409002e0028202800f0c1400283d30abd001608f869309ba114c003800500161aac34d809f0013028c00480108017114c00381c502fa001c00d8007038a00142528007038a001434d86ab0b0e029c3514007800e1a4c08f8532800f002c002869301be047c0cb85230292149c111800f02ba0cec23480070a8500460e286ab0d36028c00e400b800a0f441e58520800b047c2c580050006047c00583050026113c0084013842e) (ReplayFast.packedGroup 1 0xd2607f403580010a8e03240a24001800e00040018004800f08b400181f6800b00340fd40038006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12991 : (runProg 5 (evenMask 217) (s12991,get4 s12991 0) p12991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h109 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12991 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u28 Z1405 28),(R u115 Z2857 115),Z6874⟩,⟨(R u71 Z363 71),(R u52 (R u36 Z1824 36) 52),Z3596,(R u71 Z363 71)⟩,⟨Z808,(R u121 (R u109 Z2126 109) 121),Z4584,Z808⟩,⟨Z1115,(R u109 Z2428 109),Z5222,Z1115⟩⟩,⟨⟨(R u65 Z66 65),(R u62 Z1516 62),(R u57 Z2945 57),(R Z7059 u95 95)⟩,⟨Z476,Z1898,Z3830,Z476⟩,⟨Z892,Z2217,(R (R Z4765 u12 12) u76 76),Z892⟩,⟨Z1210,(R Z2503 u128 128),(R Z5437 u114 114),Z1210⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u65 Z1692 65),(R u126 (R u121 Z2998 121) 126),(R Z7513 u95 95)⟩,⟨(R u109 Z641 109),Z1976,(R (R Z3984 u12 12) u76 76),(R u109 Z641 109)⟩,⟨Z964,Z2248,(R (R Z4813 u12 12) u76 76),Z964⟩,⟨(R u57 Z1242 57),(R (R u115 Z2662 115) u116 116),Z5772,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1759 u100 100) u114 114),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7777 u95 95)⟩,⟨(R u71 Z733 71),Z2070,Z4080,(R u71 Z733 71)⟩,⟨Z1053,(R (R u109 Z2344 109) u125 125),(R (R Z4899 u12 12) u76 76),Z1053⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z2766 u125 125),Z6810,(R (R Z1337 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u28 (R Z1415 u12 12) 28),(R Z2875 u127 127),(R Z6923 u95 95)⟩,⟨(R u71 Z368 71),(R u52 (R u36 Z1828 36) 52),Z3710,(R u71 Z368 71)⟩,⟨(R u65 Z840 65),(R Z2159 u46 46),(R Z4684 u114 114),(R u65 Z840 65)⟩,⟨(R Z1126 u94 94),(R Z2452 u127 127),(R Z5301 u114 114),(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z70 65),(R u63 Z1560 63),(R u121 Z2956 121),(R Z7261 u95 95)⟩,⟨(R Z487 u76 76),(R u109 Z1905 109),Z3875,(R Z487 u76 76)⟩,⟨Z904,Z2224,(R (R Z4784 u12 12) u76 76),Z904⟩,⟨Z1219,(R u121 (R u115 Z2544 115) 121),Z5506,Z1219⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u65 Z1700 65),(R u63 (R u57 Z3031 57) 63),Z7605⟩,⟨Z654,(R u71 Z2013 71),(R (R Z3994 u12 12) u76 76),Z654⟩,⟨(R u52 (R u28 Z988 28) 52),(R u36 Z2256 36),(R (R Z4852 u12 12) u76 76),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u121 Z1270 121),(R u52 Z2677 52),Z5800,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z1763 u114 114),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7798⟩,⟨(R u71 Z746 71),Z2080,Z4116,(R u71 Z746 71)⟩,⟨Z1075,(R u126 (R u109 Z2377 109) 126),Z4966,Z1075⟩,⟨(R u28 Z1347 28),(R Z2771 u125 125),Z6825,(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2914,Z6974⟩,⟨(R u65 Z418 65),(R u52 (R u36 Z1832 36) 52),Z3778,(R u65 Z418 65)⟩,⟨(R u65 Z849 65),Z2175,Z4724,(R u65 Z849 65)⟩,⟨(R u71 Z1158 71),(R (R Z2480 u46 46) u64 64),Z5338,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u28 Z1612 28),(R u121 Z2963 121),Z7268⟩,⟨Z535,(R (R Z1949 u46 46) u54 54),Z3879,Z535⟩,⟨(R Z915 u114 114),Z2238,(R (R Z4795 u12 12) u76 76),(R Z915 u114 114)⟩,⟨Z1223,(R u121 Z2551 121),(R Z5575 u114 114),Z1223⟩⟩,⟨⟨Z292,Z1706,(R u121 (R u115 Z3058 115) 121),Z7623⟩,⟨Z679,(R u71 Z2021 71),(R (R Z4016 u12 12) u76 76),Z679⟩,⟨Z1008,Z2274,(R (R Z4861 u12 12) u76 76),Z1008⟩,⟨(R u121 Z1277 121),(R u52 (R u36 Z2682 36) 52),(R Z5858 u114 114),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z329 71),(R u115 Z1805 115),Z3503,(R u71 Z329 71)⟩,⟨Z787,(R u57 Z2086 57),Z4176,Z787⟩,⟨Z1082,(R u126 Z2386 126),Z5138,Z1082⟩,⟨(R (R Z1390 u92 92) u95 95),(R u126 Z2812 126),(R Z6852 u95 95),(R (R Z1390 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 Z1507 62),(R Z2928 u128 128),Z6988⟩,⟨(R u65 Z427 65),(R u36 Z1836 36),Z3805,(R u65 Z427 65)⟩,⟨(R u65 Z856 65),Z2185,(R (R Z4749 u12 12) u76 76),(R u65 Z856 65)⟩,⟨(R u71 Z1171 71),Z2493,Z5401,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u62 (R u57 Z2971 57) 62),(R Z7366 u95 95)⟩,⟨Z599,Z1972,Z3883,Z599⟩,⟨(R u115 Z947 115),Z2242,(R (R (R Z4807 u12 12) u76 76) u114 114),(R u115 Z947 115)⟩,⟨Z1228,(R u115 Z2658 115),(R Z5741 u114 114),Z1228⟩⟩,⟨⟨Z296,(R u36 Z1726 36),(R (R Z3120 u92 92) u128 128),(R Z7701 u95 95)⟩,⟨(R Z701 u94 94),(R u36 Z2041 36),(R (R Z4038 u12 12) u76 76),(R Z701 u94 94)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z4886 u12 12) u76 76),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u28 Z1302 28),Z2735,Z6756,(R u28 Z1302 28)⟩⟩,⟨⟨(R u71 Z333 71),(R u36 Z1820 36),Z3585,(R u71 Z333 71)⟩,⟨Z804,(R u121 Z2119 121),Z4516,Z804⟩,⟨(R Z1098 u54 54),(R u126 Z2393 126),(R Z5181 u114 114),(R Z1098 u54 54)⟩,⟨(R u28 Z1398 28),Z2825,Z6864,(R u28 Z1398 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 Z1407 28),(R u115 Z2858 115),Z6880⟩,⟨(R u71 Z365 71),(R u36 Z1825 36),Z3620,(R u71 Z365 71)⟩,⟨(R Z809 u76 76),(R u121 (R u109 Z2128 109) 121),(R Z4652 u114 114),(R Z809 u76 76)⟩,⟨Z1118,Z2432,Z5233,Z1118⟩⟩,⟨⟨(R u65 Z67 65),(R u62 Z1518 62),(R (R u57 Z2948 57) u61 61),(R Z7073 u95 95)⟩,⟨Z483,(R u109 Z1899 109),Z3833,Z483⟩,⟨Z895,Z2219,(R (R Z4766 u12 12) u76 76),Z895⟩,⟨Z1213,(R Z2504 u128 128),Z5440,Z1213⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u65 Z1694 65),(R u63 (R u57 Z3019 57) 63),Z7518⟩,⟨Z646,(R u71 Z2007 71),(R (R Z3988 u12 12) u76 76),Z646⟩,⟨(R u28 Z978 28),(R u36 Z2250 36),(R (R Z4824 u12 12) u76 76),(R u28 Z978 28)⟩,⟨(R u57 Z1248 57),(R (R u115 Z2663 115) u116 116),(R Z5777 u114 114),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1760 u100 100),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7783 u95 95)⟩,⟨(R u71 Z736 71),(R Z2077 u100 100),Z4084,(R u71 Z736 71)⟩,⟨Z1070,(R (R u109 Z2345 109) u125 125),(R (R Z4901 u12 12) u76 76),Z1070⟩,⟨(R Z1339 u94 94),(R Z2767 u125 125),Z6811,(R Z1339 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1469 u61 61),(R u52 Z2885 52),(R Z6937 u95 95)⟩,⟨(R u71 Z369 71),(R u36 Z1829 36),Z3713,(R u71 Z369 71)⟩,⟨(R u65 Z843 65),(R Z2162 u46 46),(R Z4688 u114 114),(R u65 Z843 65)⟩,⟨(R Z1127 u94 94),Z2454,Z5308,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z71 65),(R u63 Z1566 63),(R u121 Z2957 121),(R Z7262 u95 95)⟩,⟨(R Z488 u76 76),Z1909,Z3876,(R Z488 u76 76)⟩,⟨Z907,Z2225,(R (R Z4785 u12 12) u76 76),Z907⟩,⟨Z1220,(R u121 (R u115 Z2547 115) 121),Z5519,Z1220⟩⟩,⟨⟨Z267,(R u65 Z1701 65),(R u121 (R u115 Z3046 115) 121),Z7607⟩,⟨Z657,(R u71 Z2016 71),(R (R Z3996 u12 12) u76 76),Z657⟩,⟨(R u52 (R u28 Z990 28) 52),(R u36 Z2259 36),(R (R Z4856 u12 12) u76 76),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u121 Z1271 121),(R u52 (R u36 Z2678 36) 52),Z5814,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z1764 u100 100) u114 114),Z3341,Z7799⟩,⟨(R u71 Z749 71),(R Z2081 u100 100),Z4132,(R u71 Z749 71)⟩,⟨Z1077,(R u126 (R u109 Z2380 109) 126),(R Z5067 u114 114),Z1077⟩,⟨(R u28 Z1349 28),(R u126 Z2800 126),(R Z6848 u95 95),(R u28 Z1349 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2920,Z6977⟩,⟨(R u65 Z421 65),(R u36 Z1833 36),Z3780,(R u65 Z421 65)⟩,⟨(R u65 Z851 65),Z2177,(R (R Z4734 u12 12) u76 76),(R u65 Z851 65)⟩,⟨(R u71 Z1161 71),Z2487,Z5350,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u28 Z1623 28),(R (R u121 Z2964 121) u125 125),Z7273⟩,⟨(R Z540 u76 76),(R (R Z1950 u46 46) u54 54),Z3880,(R Z540 u76 76)⟩,⟨(R Z916 u114 114),Z2239,(R (R Z4797 u12 12) u76 76),(R Z916 u114 114)⟩,⟨Z1225,(R Z2585 u54 54),Z5584,Z1225⟩⟩,⟨⟨Z293,Z1712,(R u121 (R u115 Z3059 115) 121),Z7639⟩,⟨Z685,(R u71 Z2022 71),(R (R Z4022 u12 12) u76 76),Z685⟩,⟨(R Z1017 u92 92),Z2280,(R (R Z4866 u12 12) u76 76),(R Z1017 u92 92)⟩,⟨(R u121 Z1279 121),(R u52 (R u36 Z2683 36) 52),(R Z5860 u114 114),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z330 71),(R u115 Z1808 115),Z3531,(R u71 Z330 71)⟩,⟨Z794,(R u121 Z2112 121),Z4248,Z794⟩,⟨Z1084,(R u126 Z2388 126),(R Z5142 u114 114),Z1084⟩,⟨(R Z1391 u92 92),(R u126 Z2813 126),Z6856,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z1509 62),(R (R Z2929 u116 116) u128 128),(R Z7001 u95 95)⟩,⟨(R u65 Z430 65),(R u52 (R u36 Z1837 36) 52),Z3806,(R u65 Z430 65)⟩,⟨Z864,Z2186,(R (R Z4752 u12 12) u76 76),Z864⟩,⟨(R u71 Z1174 71),Z2495,Z5413,(R u71 Z1174 71)⟩⟩,⟨⟨Z179,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u62 (R u57 Z2972 57) 62),Z7440⟩,⟨(R u109 Z629 109),Z1973,Z3885,(R u109 Z629 109)⟩,⟨(R u115 Z950 115),Z2243,(R (R Z4809 u12 12) u76 76),(R u115 Z950 115)⟩,⟨Z1229,(R u115 Z2659 115),Z5748,Z1229⟩⟩,⟨⟨Z297,Z1729,(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z7769 u95 95)⟩,⟨(R Z702 u94 94),(R u36 Z2042 36),(R (R Z4042 u12 12) u76 76),(R Z702 u94 94)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z2293 u76 76) u100 100),(R (R Z4887 u12 12) u76 76),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1313,(R (R Z2741 u54 54) u61 61),Z6757,Z1313⟩⟩,⟨⟨(R u7 Z335 7),(R u52 (R u36 Z1821 36) 52),Z3589,(R u7 Z335 7)⟩,⟨(R Z805 u76 76),(R u121 (R u109 Z2121 109) 121),(R Z4532 u114 114),(R Z805 u76 76)⟩,⟨(R Z1100 u54 54),(R u126 Z2394 126),Z5190,(R Z1100 u54 54)⟩,⟨(R u28 Z1399 28),(R u63 Z2827 63),Z6865,(R u28 Z1399 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 Z1409 28),(R u115 Z2863 115),(R Z6892 u95 95)⟩,⟨(R u71 Z366 71),(R u52 (R u36 Z1826 36) 52),Z3675,(R u71 Z366 71)⟩,⟨(R Z810 u76 76),Z2145,Z4664,(R Z810 u76 76)⟩,⟨(R Z1123 u94 94),(R u109 Z2438 109),(R Z5271 u114 114),(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z68 65),(R u62 Z1520 62),(R u121 Z2953 121),Z7190⟩,⟨Z485,(R u109 Z1902 109),Z3861,Z485⟩,⟨Z901,Z2220,(R (R Z4771 u12 12) u76 76),Z901⟩,⟨Z1215,(R Z2506 u128 128),Z5441,Z1215⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u65 Z1695 65),(R u57 Z3022 57),(R Z7601 u95 95)⟩,⟨Z652,(R u71 Z2010 71),(R (R Z3990 u12 12) u76 76),Z652⟩,⟨(R u52 (R u28 Z979 28) 52),(R u36 Z2253 36),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u121 Z1265 121),(R (R u115 Z2664 115) u116 116),Z5784,(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1761 u100 100) u114 114),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7787 u95 95)⟩,⟨(R u71 Z740 71),(R Z2078 u100 100),(R Z4100 u114 114),(R u71 Z740 71)⟩,⟨Z1072,(R (R u109 Z2346 109) u125 125),Z4923,Z1072⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z2769 u125 125),Z6813,(R (R Z1340 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1472 u61 61),Z2907,(R Z6950 u95 95)⟩,⟨(R u71 Z370 71),(R u52 (R u36 Z1830 36) 52),Z3762,(R u71 Z370 71)⟩,⟨(R u65 Z845 65),Z2166,Z4712,(R u65 Z845 65)⟩,⟨(R Z1128 u94 94),(R (R Z2475 u46 46) u64 64),Z5310,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1606,(R u121 Z2961 121),Z7265⟩,⟨(R Z490 u76 76),(R u109 Z1914 109),Z3877,(R Z490 u76 76)⟩,⟨(R Z912 u114 114),Z2236,(R (R Z4786 u12 12) u76 76),(R Z912 u114 114)⟩,⟨Z1221,(R u121 (R u115 Z2548 115) 121),(R Z5545 u114 114),Z1221⟩⟩,⟨⟨Z288,(R u65 Z1703 65),(R u121 Z3047 121),Z7608⟩,⟨Z663,(R u71 Z2018 71),(R (R Z3998 u12 12) u76 76),Z663⟩,⟨Z997,Z2269,(R (R Z4857 u12 12) u76 76),Z997⟩,⟨(R u121 Z1274 121),(R u52 (R u36 Z2680 36) 52),Z5850,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z326 71),Z1802,Z3355,Z7808⟩,⟨Z758,(R Z2082 u100 100),Z4164,Z758⟩,⟨Z1079,(R u126 (R u109 Z2382 109) 126),Z5071,Z1079⟩,⟨(R (R Z1388 u92 92) u95 95),(R u126 Z2806 126),(R Z6849 u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1498 u94 94) u125 125),(R (R Z2925 u116 116) u128 128),Z6978⟩,⟨(R u65 Z422 65),(R u52 (R u36 Z1834 36) 52),Z3782,(R u65 Z422 65)⟩,⟨(R u65 Z853 65),Z2180,(R (R Z4736 u12 12) u76 76),(R u65 Z853 65)⟩,⟨(R u71 Z1165 71),Z2489,Z5371,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1653 u92 92) u94 94) u95 95),(R u62 (R u57 Z2966 57) 62),Z7283⟩,⟨(R Z541 u76 76),Z1961,Z3881,(R Z541 u76 76)⟩,⟨Z938,Z2240,(R (R Z4799 u12 12) u76 76),Z938⟩,⟨Z1226,(R u115 Z2655 115),Z5715,Z1226⟩⟩,⟨⟨Z294,(R u36 Z1723 36),(R u121 Z3060 121),(R Z7656 u95 95)⟩,⟨Z689,(R u71 Z2023 71),(R (R (R Z4026 u12 12) u76 76) u114 114),Z689⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z2289 u100 100),(R (R Z4869 u12 12) u76 76),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u121 Z1280 121),(R u52 (R u36 Z2685 36) 52),Z5869,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1813 u100 100),Z3534,(R u71 Z331 71)⟩,⟨Z798,(R u121 (R u109 Z2115 109) 121),(R Z4348 u114 114),Z798⟩,⟨Z1088,(R u126 Z2390 126),(R Z5151 u114 114),Z1088⟩,⟨(R (R Z1392 u92 92) u95 95),(R u126 Z2818 126),Z6858,(R (R Z1392 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 Z1510 62),(R (R Z2930 u116 116) u128 128),(R Z7004 u95 95)⟩,⟨Z440,(R u52 (R u36 Z1838 36) 52),Z3808,Z440⟩,⟨Z882,Z2187,(R (R Z4755 u12 12) u76 76),Z882⟩,⟨Z1182,Z2498,Z5415,Z1182⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u126 (R u121 Z2992 121) 126),(R Z7457 u95 95)⟩,⟨(R u109 Z632 109),Z1974,(R (R Z3976 u12 12) u76 76),(R u109 Z632 109)⟩,⟨(R u115 Z952 115),(R u36 Z2244 36),(R (R Z4810 u12 12) u76 76),(R u115 Z952 115)⟩,⟨Z1231,(R (R u115 Z2660 115) u116 116),Z5750,Z1231⟩⟩,⟨⟨Z298,Z1743,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7771 u95 95)⟩,⟨(R Z703 u94 94),Z2044,(R (R Z4044 u12 12) u76 76),(R Z703 u94 94)⟩,⟨Z1023,(R (R Z2294 u76 76) u100 100),(R (R (R Z4891 u12 12) u76 76) u114 114),Z1023⟩,⟨Z1322,(R (R Z2744 u54 54) u61 61),Z6759,Z1322⟩⟩,⟨⟨(R u71 Z361 71),(R u36 Z1822 36),Z3591,(R u71 Z361 71)⟩,⟨(R Z806 u76 76),(R u121 Z2123 121),Z4548,(R Z806 u76 76)⟩,⟨Z1103,Z2401,Z5206,Z1103⟩,⟨(R u28 Z1401 28),(R u115 Z2852 115),Z6866,(R u28 Z1401 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u28 Z1412 28),(R u115 Z2864 115),Z6905⟩,⟨(R u71 Z367 71),(R u36 Z1827 36),Z3677,(R u71 Z367 71)⟩,⟨(R u1 Z823 1),(R Z2157 u46 46),(R Z4680 u114 114),(R u1 Z823 1)⟩,⟨(R Z1124 u94 94),(R u109 Z2440 109),Z5275,(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z69 65),(R u63 Z1557 63),(R u121 Z2955 121),Z7223⟩,⟨Z486,Z1903,Z3873,Z486⟩,⟨Z902,Z2223,(R (R Z4782 u12 12) u76 76),Z902⟩,⟨Z1217,(R u57 Z2512 57),(R Z5497 u114 114),Z1217⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u65 Z1698 65),(R u63 (R u57 Z3030 57) 63),(R Z7602 u95 95)⟩,⟨Z653,(R u71 Z2012 71),(R (R Z3992 u12 12) u76 76),Z653⟩,⟨(R u52 (R u28 Z985 28) 52),Z2254,(R (R Z4836 u12 12) u76 76),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u121 Z1268 121),(R u115 Z2665 115),Z5786,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1762 u100 100) u114 114),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7793 u95 95)⟩,⟨(R u71 Z742 71),(R Z2079 u100 100),Z4112,(R u71 Z742 71)⟩,⟨Z1074,(R (R u109 Z2347 109) u125 125),Z4924,Z1074⟩,⟨(R u28 Z1346 28),(R Z2770 u125 125),Z6814,(R u28 Z1346 28)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2908,Z6955⟩,⟨(R u65 Z415 65),(R u36 Z1831 36),Z3763,(R u65 Z415 65)⟩,⟨(R u65 Z847 65),Z2167,Z4716,(R u65 Z847 65)⟩,⟨(R u7 Z1141 7),(R (R Z2477 u46 46) u64 64),Z5325,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u28 Z1611 28),(R u121 Z2962 121),Z7267⟩,⟨(R Z492 u76 76),Z1920,Z3878,(R Z492 u76 76)⟩,⟨(R Z913 u114 114),Z2237,(R (R (R Z4793 u12 12) u76 76) u114 114),(R Z913 u114 114)⟩,⟨Z1222,(R u121 Z2550 121),Z5549,Z1222⟩⟩,⟨⟨Z291,(R u65 Z1704 65),(R u121 Z3048 121),Z7613⟩,⟨(R Z675 u46 46),(R u71 Z2019 71),(R (R Z4012 u12 12) u76 76),(R Z675 u46 46)⟩,⟨Z999,Z2271,(R (R Z4859 u12 12) u76 76),Z999⟩,⟨(R u121 Z1276 121),(R u52 Z2681 52),(R Z5857 u114 114),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z327 71),(R u115 Z1803 115),Z3458,Z7823⟩,⟨Z774,Z2083,(R Z4168 u114 114),Z774⟩,⟨Z1081,(R u126 (R u109 Z2384 109) 126),(R Z5121 u114 114),Z1081⟩,⟨(R (R Z1389 u92 92) u95 95),(R u126 Z2807 126),(R Z6851 u95 95),(R (R Z1389 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 Z1504 62),(R (R Z2926 u116 116) u128 128),(R Z6983 u95 95)⟩,⟨(R u65 Z424 65),(R u52 (R u36 Z1835 36) 52),Z3803,(R u65 Z424 65)⟩,⟨(R u65 Z854 65),Z2183,(R (R Z4738 u12 12) u76 76),(R u65 Z854 65)⟩,⟨(R u71 Z1167 71),Z2491,Z5388,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u62 (R u57 Z2970 57) 62),(R Z7298 u95 95)⟩,⟨(R Z543 u76 76),Z1962,Z3882,(R Z543 u76 76)⟩,⟨Z945,Z2241,(R (R Z4800 u12 12) u76 76),Z945⟩,⟨Z1227,(R u115 Z2656 115),Z5736,Z1227⟩⟩,⟨⟨Z295,(R u36 Z1724 36),(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z7659 u95 95)⟩,⟨Z691,Z2030,(R (R (R Z4028 u12 12) u76 76) u114 114),Z691⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z2290 u76 76) u100 100),(R (R Z4874 u12 12) u76 76),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1288,(R u52 (R u36 Z2686 36) 52),(R Z6585 u95 95),Z1288⟩⟩,⟨⟨(R u71 Z332 71),(R u36 Z1819 36),Z3566,(R u71 Z332 71)⟩,⟨Z800,(R u121 Z2117 121),Z4360,Z800⟩,⟨Z1093,(R u126 Z2391 126),(R Z5180 u114 114),Z1093⟩,⟨(R u28 Z1395 28),(R Z2821 u114 114),Z6859,(R u28 Z1395 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 Z1515 62),(R u57 Z2940 57),(R Z7005 u95 95)⟩,⟨Z472,Z1871,Z3823,Z472⟩,⟨Z891,Z2188,(R (R (R Z4762 u12 12) u76 76) u114 114),Z891⟩,⟨Z1209,(R Z2501 u128 128),Z5429,Z1209⟩⟩,⟨⟨(R Z190 u100 100),(R u65 Z1689 65),(R u126 (R u121 Z2997 121) 126),Z7508⟩,⟨(R u109 Z635 109),Z1975,(R (R Z3978 u12 12) u76 76),(R u109 Z635 109)⟩,⟨(R u115 Z958 115),(R u36 Z2247 36),(R (R Z4811 u12 12) u76 76),(R u115 Z958 115)⟩,⟨Z1235,(R (R u115 Z2661 115) u116 116),Z5754,Z1235⟩⟩,⟨⟨(R u71 Z318 71),Z1756,(R u126 Z3207 126),(R Z7772 u95 95)⟩,⟨(R Z704 u94 94),(R u36 Z2047 36),Z4052,(R Z704 u94 94)⟩,⟨Z1032,(R (R u109 Z2342 109) u125 125),(R (R (R Z4892 u12 12) u76 76) u114 114),Z1032⟩,⟨(R (R Z1336 u92 92) u94 94),Z2755,Z6793,(R (R Z1336 u92 92) u94 94)⟩⟩,⟨⟨(R u71 Z362 71),(R u36 Z1823 36),Z3594,(R u71 Z362 71)⟩,⟨(R Z807 u76 76),(R u121 Z2125 121),Z4576,(R Z807 u76 76)⟩,⟨Z1114,(R u63 Z2407 63),Z5220,Z1114⟩,⟨(R u28 Z1403 28),Z2855,Z6870,(R u28 Z1403 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12991 ok12991)
