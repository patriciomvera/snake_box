import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1671244) (lf 155653) (lf 155653)) (node (lf 11678343330) (lf 1130534362850115672) (lf 11678343330) (lf 11678343330)) (node (lf 1728595) (lf 111056043720726) (lf 1728595) (lf 1728595)) (lf 8121032793)) (node (node (lf 1433745) (lf 8486457142587358347328) (lf 1433745) (lf 1433745)) (node (lf 434227) (lf 8560054936911655288840) (lf 434227) (lf 434227)) (node (lf 123709622509781) (lf 7305658340891777351716) (lf 123709622509781) (lf 123709622509781)) (lf 3522869)) (node (node (lf 1253401) (lf 1130534357481406472) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 7305604284502109274124) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 8191327250706466537534) (lf 15504007331) (lf 15504007331)) (lf 3375485)) (node (node (lf 12819095707) (lf 16844980256) (lf 12819095707) (lf 12819095707)) (node (lf 5973270537) (lf 972858889278324756) (lf 5973270537) (lf 5973270537)) (lf 1957999) (lf 7084324429206577840156))) (node (node (node (lf 4630585349) (lf 1884262) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 5682263782215928414216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330785989) (lf 7453232287984164061210) (lf 121510330785989) (lf 121510330785989)) (lf 3285391)) (node (node (lf 5436219409) (lf 126457528238156) (lf 5436219409) (lf 5436219409)) (node (lf 12148048020) (lf 8560172030501967134728) (lf 12148048020) (lf 12148048020)) (node (lf 6376022043) (lf 891803991053746214) (lf 6376022043) (lf 6376022043)) (lf 3408201)) (node (node (lf 5972893705) (lf 137998641659924) (lf 5972893705) (lf 5972893705)) (node (lf 12953567408) (lf 7231871351402665394188) (lf 12953567408) (lf 12953567408)) (node (lf 57731273252903) (lf 8781623064364780814404) (lf 57731273252903) (lf 57731273252903)) (lf 116558433779736)) (node (node (lf 2617548835) (lf 1130514568285077542) (lf 2617548835) (lf 2617548835)) (node (lf 630859) (lf 7969885233938512265236) (lf 630859) (lf 630859)) (lf 62129856946225) (lf 116558702215196))) (node (node (node (lf 83572548509828) (lf 117659287601196) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879702699) (lf 6125012661583527231496) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 972870983906312224) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362526773) (lf 8781623031379431981064) (lf 4362526773) (lf 4362526773)) (node (lf 6510338127) (lf 8781541985277836836906) (lf 6510338127) (lf 6510338127)) (lf 3359067)) (node (node (lf 10604470418) (lf 138000520839190) (lf 10604470418) (lf 10604470418)) (node (lf 8338874188302428700867) (lf 891789697402585100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1044946171204337738) (lf 135805189808295) (lf 135805189808295)) (lf 7822284261949826400280)) (node (node (lf 10773132750418740527108) (lf 1130512369932877872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12249124497688531337228) (lf 111055640723478) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974931) (lf 105565196386356))) (node (node (node (lf 112710479093893) (lf 9150593965840568942644) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 7305649318299359805448) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973401685) (lf 107757508788256) (lf 5973401685) (lf 5973401685)) (lf 3326241)) (node (node (lf 99516339626117) (lf 1130484879457419272) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228276251) (lf 7969660049559096819724) (lf 4228276251) (lf 4228276251)) (node (lf 1585320401457315872) (lf 1044931877553176624) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309935)) (node (node (lf 86321998758028) (lf 1130511268944838682) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007486173379) (lf 693635708623208468) (lf 127007486173379) (lf 127007486173379)) (lf 1630363545496207434) (lf 8855446045267516456984)) (node (node (lf 1324114369164197927) (lf 1130525565414785092) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6375989319) (lf 882802288551657494) (lf 6375989319) (lf 6375989319)) (lf 958517) (lf 136351656640566)))) (node (node (node (node (lf 1161964990027153412) (lf 131955623329876) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 24741897609229) (lf 5460866824533992112136) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 999917870841004054) (lf 14430150867) (lf 14430150867)) (lf 16712122584)) (node (node (lf 1695919) (lf 117660629778496) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 792708306576998408) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 7969849213937586257956) (lf 123709622509721) (lf 123709622509721)) (lf 3277113)) (node (node (lf 18143619768329) (lf 137998104789004) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372703) (lf 747674506507845644) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906709701) (lf 7969885260326791331908) (lf 15906709701) (lf 15906709701)) (lf 3473789)) (node (node (lf 53328528793629) (lf 1130494776941264932) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436383241) (lf 7969759133148945661972) (lf 5436383241) (lf 5436383241)) (lf 62129856897071) (lf 8855247889082935050268))) (node (node (node (lf 9463472261) (lf 8855247897879028072492) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 74768938352648) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 891797393983979546) (lf 119311307415701) (lf 119311307415701)) (lf 3514795)) (node (node (lf 96766755176584) (lf 8265105231896812109908) (lf 96766755176584) (lf 96766755176584)) (node (lf 3691307031) (lf 8191246156226359771144) (lf 3691307031) (lf 3691307031)) (node (lf 190221820510234) (lf 1044926379995037734) (lf 190221820510234) (lf 190221820510234)) (lf 3457357)) (node (node (lf 14496768148) (lf 1130500273425743892) (lf 14496768148) (lf 14496768148)) (node (lf 1581232) (lf 765688907835981836) (lf 1581232) (lf 1581232)) (node (lf 108203214782563847118569510) (lf 972886377069412422) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 131951596797976)) (node (node (lf 6644097059) (lf 1130534359494672422) (lf 6644097059) (lf 6644097059)) (node (lf 113263389532354) (lf 999880487445594132) (lf 113263389532354) (lf 113263389532354)) (lf 62129722695729) (lf 136349911810076))) (node (node (node (lf 10201727113) (lf 9150666019036560490540) (lf 10201727113) (lf 10201727113)) (node (lf 11745452199) (lf 8781343808202534502408) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 891809487940616224) (lf 135804653084887) (lf 135804653084887)) (lf 3326223)) (node (node (lf 86321931657363) (lf 9150621011627589025888) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120705079) (lf 666609712141336588) (lf 8120705079) (lf 8120705079)) (node (lf 123710025162911) (lf 1071950177185169450) (lf 123710025162911) (lf 123710025162911)) (lf 3490139)) (node (node (lf 33537319477275) (lf 138002265882646) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289283) (lf 8781559983183671934988) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1044953867785797712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 7822338305145354944536)) (node (node (lf 11611185315) (lf 1130525564072607792) (lf 11611185315) (lf 11611185315)) (node (lf 990904631520952460) (lf 127550328406038) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023651) (lf 123157382692916))) (node (node (node (lf 918820095555379332) (lf 105565330604086) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132504104607919) (lf 8781388844198808289288) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 972886377069330464) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 1130493675550572552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532541) (lf 76967961608204) (lf 532541) (lf 532541)) (node (lf 123710025212121) (lf 8781695110963702595632) (lf 123710025212121) (lf 123710025212121)) (lf 3482023)) (node (node (lf 120956816359564) (lf 1130522264061280282) (lf 120956816359564) (lf 120956816359564)) (node (lf 126457663250626) (lf 7010456383720266088468) (lf 126457663250626) (lf 126457663250626)) (lf 925805) (lf 9150666008041444212760)) (node (node (lf 127005875364007) (lf 1130525565549002822) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1071953475719790614) (lf 14966972619) (lf 14966972619)) (lf 8121147447) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 6124949611188743929864) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 738675003700281370) (lf 14430134419) (lf 14430134419)) (lf 2056429)) (node (node (lf 2214731789) (lf 131954281152576) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 7969849198544423469064) (lf 1482805) (lf 1482805)) (node (lf 136903762026649) (lf 999889283538616356) (lf 136903762026649) (lf 136903762026649)) (lf 3309887)) (node (node (lf 48929945346057) (lf 1130500272888872972) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015575691422) (lf 891789696731185164) (lf 105015575691422) (lf 105015575691422)) (node (lf 129757943185604) (lf 909834882237677636) (lf 129757943185604) (lf 129757943185604)) (lf 6346382606463792283672)) (node (node (lf 53330676293657) (lf 1130514568150859812) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047159889) (lf 792714903646765076) (lf 7047159889) (lf 7047159889)) (lf 132507192058031) (lf 8855256896282189807644))) (node (node (node (lf 10000375941) (lf 7822284272944942678060) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 882780298318888968) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 8191327230915257237530) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260681)) (node (node (lf 10403094675) (lf 9150593983432754987092) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 7969903241739952013320) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 7969786166841337839658) (lf 15101305037) (lf 15101305037)) (lf 3391829)) (node (node (lf 1269787) (lf 137998642053140) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 792710505600253964) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 8191327255104513048646) (lf 135805324288199) (lf 135805324288199)) (lf 7822194189957278826520)) (node (node (lf 15235063971) (lf 1130512369530224682) (lf 15235063971) (lf 15235063971)) (node (lf 13826089154) (lf 84664543035414) (lf 13826089154) (lf 13826089154)) (lf 132507192107185) (lf 112161729380396))) (node (node (node (lf 9887652997286160605188) (lf 100067638165556) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452263) (lf 891787497707929608) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 882809985133166624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293463)) (node (node (lf 117108525670547) (lf 136354475212896) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606745) (lf 6124985642184786214924) (lf 8120606745) (lf 8120606745)) (node (lf 1008928926440472734) (lf 7969849220534656024624) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440993)) (node (node (lf 18143888187405) (lf 138004279394326) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 8781623033578455236620) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121098345) (lf 1071984262045827152) (lf 8121098345) (lf 8121098345)) (lf 112160387203096)) (node (node (lf 11611185285) (lf 1130512370872401982) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 1071946878649925654) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 1474612))) (node (node (node (lf 253969) (lf 117659958689846) (lf 253969) (lf 253969)) (node (lf 132504104607889) (lf 7453232278088559411208) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 1044946171204288544) (lf 66526426882073) (lf 66526426882073)) (lf 3457325)) (node (node (lf 7822230220957683957892) (lf 1130507969201946632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575925) (lf 909804095509020684) (lf 4362575925) (lf 4362575925)) (node (lf 15101313240) (lf 8781532989073698357310) (lf 15101313240) (lf 15101313240)) (lf 3375481)) (node (node (lf 4228128799) (lf 137999715434528) (lf 4228128799) (lf 4228128799)) (node (lf 5436399685) (lf 7969687075554907602964) (lf 5436399685) (lf 5436399685)) (lf 7584194605) (lf 100066027552796)) (node (node (lf 126456052433063) (lf 1130525565817438282) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040845519) (lf 891820483057057814) (lf 16040845519) (lf 16040845519)) (lf 16712130791) (lf 136352327729216)))) (node (node (node (node (lf 1089541) (lf 136354475212896) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 7453115184498247565320) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974708232082422267924) (lf 891797393312579610) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3187075)) (node (node (lf 3288473609) (lf 116561923440716) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 7453367386077380771848) (lf 99517816152213) (lf 99517816152213)) (node (lf 9150593986187843240088) (lf 7305793449980110340134) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3227975)) (node (node (lf 1677893641) (lf 137998105182220) (lf 1677893641) (lf 1677893641)) (node (lf 4362592289) (lf 1044912086343483404) (lf 4362592289) (lf 4362592289)) (node (lf 129757942939812) (lf 1044942872669454404) (lf 129757942939812) (lf 129757942939812)) (lf 85772107743256)) (node (node (lf 87046201075363972919820304) (lf 1130500274633703462) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101532535098593296452) (lf 7453367392674450538516) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 131957436039342) (lf 9150503880653881835548))) (node (node (node (lf 13221666949) (lf 9150503889449974857772) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 972852292208476168) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 855775192826560544) (lf 52232775720983) (lf 52232775720983)) (lf 3244301)) (node (node (lf 14161240211) (lf 9150666041026793046100) (lf 14161240211) (lf 14161240211)) (node (lf 135252682399922) (lf 1044909887320621064) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832738461) (lf 8560172049193664806954) (lf 14832738461) (lf 14832738461)) (lf 3539285)) (node (node (lf 221203) (lf 16844587030) (lf 221203) (lf 221203)) (node (lf 14161600707) (lf 7969849200743446724620) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 8781650087062056714310) (lf 127008828350631) (lf 127008828350631)) (lf 9150395792063801491480)) (node (node (lf 12013887651) (lf 1130525563669954602) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 93461307195414) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919587504) (lf 131952938975276))) (node (node (node (lf 95118293082253) (lf 112162266251316) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 999873890375434248) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621101254) (lf 999903577189629984) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3211553)) (node (node (lf 117108525703317) (lf 16845283350) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405189058061565976) (lf 7231790286609372577804) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 53332690018337) (lf 891809488611885104) (lf 53332690018337) (lf 53332690018337)) (lf 3457383)) (node (node (lf 86322065875085) (lf 1130494776270176282) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 882786895388655636) (lf 1630279) (lf 1630279)) (lf 16712081641) (lf 116558433779736)) (node (node (lf 56628540203047) (lf 1130525565012131902) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 1071947978161569814) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 117659958689846))) (node (node (node (lf 647199) (lf 136351656640566) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 7231889363602151653384) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426865689) (lf 130849266335776) (lf 66526426865689) (lf 66526426865689)) (lf 3309873)) (node (node (lf 10256777031044749778962) (lf 137997836746760) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4094074909) (lf 6051225687487578062860) (lf 4094074909) (lf 4094074909)) (node (lf 1892579) (lf 7969903271426765963326) (lf 1892579) (lf 1892579)) (lf 3473785)) (node (node (lf 6375596059) (lf 138001460477984) (lf 6375596059) (lf 6375596059)) (node (lf 5973352519) (lf 855765297221861396) (lf 5973352519) (lf 5973352519)) (lf 16175177901) (lf 126454307012636)) (node (node (lf 385067) (lf 138003608223824) (lf 385067) (lf 385067)) (node (lf 7583965261) (lf 1071964470836232214) (lf 7583965261) (lf 7583965261)) (lf 16577781943) (lf 123158993305676))))) (node (node (node (node (node (lf 286725) (lf 117661971955796) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1130531064717836382) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 118753162035222) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164312)) (node (node (lf 1695889) (lf 9150539929242110165056) (lf 1695889) (lf 1695889)) (node (lf 450611) (lf 8781415865796572561416) (lf 450611) (lf 450611)) (node (lf 136903762043093) (lf 747687703466000420) (lf 136903762043093) (lf 136903762043093)) (lf 3178809)) (node (node (lf 18143619768341) (lf 1130484879725854732) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 693631313797922828) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638225093) (lf 8560262132181328658494) (lf 15638225093) (lf 15638225093)) (lf 3391869)) (node (node (lf 14966579355) (lf 138003608223776) (lf 14966579355) (lf 14966579355)) (node (lf 7047012361) (lf 1044916484389994516) (lf 7047012361) (lf 7047012361)) (lf 7584211047) (lf 8855211860285916020764))) (node (node (node (lf 1409392645) (lf 136355548954736) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907620) (lf 666607513789169672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 747682205907861530) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 9731940489) (lf 9150666036628746534988) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8781532959386884407304) (lf 1499191) (lf 1499191)) (node (lf 6375956507) (lf 7969885243834116915238) (lf 6375956507) (lf 6375956507)) (lf 3457353)) (node (node (lf 119307280490633) (lf 1130493676355878932) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953567408) (lf 747674509326467084) (lf 12953567408) (lf 12953567408)) (node (lf 61029808365607) (lf 8781695121958818873412) (lf 61029808365607) (lf 61029808365607)) (lf 117657945423896)) (node (node (lf 2885984291) (lf 137999850012710) (lf 2885984291) (lf 2885984291)) (node (lf 647243) (lf 8781541973183208931348) (lf 647243) (lf 647243)) (lf 62129856913489) (lf 123155772080156))) (node (node (node (lf 83572548509828) (lf 9150593961442522431532) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879702695) (lf 6272586614173472079880) (lf 11879702695) (lf 11879702695)) (node (lf 122610110882003) (lf 1071950177184858144) (lf 122610110882003) (lf 122610110882003)) (lf 3244303)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421721) (lf 8560289124092278980616) (lf 3691421721) (lf 3691421721)) (node (lf 53332690001999) (lf 909820588586516522) (lf 53332690001999) (lf 53332690001999)) (lf 3391835)) (node (node (lf 1286173) (lf 138001460477974) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 7969885229540465754124) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1071967769371213898) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 7896071238244798824472)) (node (node (lf 1315075282931302404) (lf 1130514568956166192) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713566560397) (lf 5368971286) (lf 112713566560397) (lf 112713566560397)) (lf 974899) (lf 112162266251316))) (node (node (node (lf 112711552835717) (lf 123157382692916) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678096) (lf 7453223270889304653832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882133) (lf 972885277557686304) (lf 66526426882133) (lf 66526426882133)) (lf 3178789)) (node (node (lf 117108525670533) (lf 137997836271624) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228210715) (lf 8191020978444014092300) (lf 4228210715) (lf 4228210715)) (node (lf 1585320401457250336) (lf 1071953475720052784) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342703)) (node (node (lf 120956816408724) (lf 1130512368456482842) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023044291) (lf 6051225691885624573972) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545496207402) (lf 9150593950447406153752)) (node (node (lf 10847144912193109418018) (lf 1130534361507938372) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449731143) (lf 891809487940616214) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 1490998)))) (node (node (node (node (lf 1204357) (lf 136353669906516) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 630578716099051528) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1044953867785797654) (lf 14295916739) (lf 14295916739)) (lf 136905708339416)) (node (node (lf 113261375897744) (lf 9150593972437638709312) (lf 113261375897744) (lf 113261375897744)) (node (lf 12282388643) (lf 7231979435594699227144) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043033) (lf 891802891542118436) (lf 136903762043033) (lf 136903762043033)) (lf 3309881)) (node (node (lf 2214797335) (lf 1130493675819008012) (lf 2214797335) (lf 2214797335)) (node (lf 105565935550638) (lf 765688905285763084) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906709669) (lf 8191246189211708604484) (lf 15906709669) (lf 15906709669)) (lf 3506557)) (node (node (lf 35736342732825) (lf 1130500274499485732) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047159877) (lf 8781415872393642328084) (lf 7047159877) (lf 7047159877)) (lf 7449927759) (lf 9150395794262824747036))) (node (node (node (lf 10000343173) (lf 98967589650476) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 747672307484508168) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 8781541976481743814682) (lf 121510330671253) (lf 121510330671253)) (lf 3178761)) (node (node (lf 1204243) (lf 9150548947436481200212) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8560181037701221892104) (lf 34638307680295) (lf 34638307680295)) (node (lf 190221820444698) (lf 1071947978161913894) (lf 190221820444698) (lf 190221820444698)) (lf 3178833)) (node (node (lf 118757524668552) (lf 1130507970007253012) (lf 118757524668552) (lf 118757524668552)) (node (lf 1597507) (lf 7969759128750899150860) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 999907975236288582) (lf 128108608643239) (lf 128108608643239)) (lf 136349643374616)) (node (node (lf 11208532131) (lf 1130500274902138922) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 1071938082557263892) (lf 113263389532354) (lf 113263389532354)) (lf 62129454063665) (lf 98967589650476))) (node (node (node (lf 1155085) (lf 131952938975276) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 747672307484590088) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 96762392346656) (lf 135804250415303) (lf 135804250415303)) (lf 3162391)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120623129) (lf 5682263784414951669772) (lf 8120623129) (lf 8120623129)) (node (lf 123160269340878) (lf 8560262121186212380714) (lf 123160269340878) (lf 123160269340878)) (lf 3318163)) (node (node (lf 15944730714125) (lf 16844980246) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 1044912086343876620) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 1071975465952673872) (lf 1908841) (lf 1908841)) (lf 7896125281440327368728)) (node (node (lf 12148056227) (lf 1130531061630828592) (lf 12148056227) (lf 12148056227)) (node (lf 1062962225558880396) (lf 130849265942550) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023635) (lf 126455917625396))) (node (node (node (lf 918828891648401540) (lf 7896125297933001785398) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751766673) (lf 6272640657369000624136) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 999907975236206624) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 7822122132367603810436) (lf 1130494775062216712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499765) (lf 738667307118805004) (lf 499765) (lf 499765)) (node (lf 123709958095064) (lf 7305793463174249873470) (lf 123709958095064) (lf 123709958095064)) (lf 3506545)) (node (node (lf 1302559) (lf 1130525562596212762) (lf 1302559) (lf 1302559)) (node (lf 126458200121538) (lf 7231817312605183361044) (lf 126458200121538) (lf 126458200121538)) (lf 893005) (lf 136349643374616)) (node (node (lf 100067236438178) (lf 1130531063107223622) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040714443) (lf 882809985133166614) (lf 16040714443) (lf 16040714443)) (lf 7986798679) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 1753174) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 6272523563778688778248) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 747682203089240090) (lf 963886882651390098) (lf 963886882651390098)) (lf 2056413)) (node (node (lf 3288473613) (lf 136352327729216) (lf 3288473613) (lf 3288473613)) (node (lf 4094074901) (lf 8560145008904202862600) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930329) (lf 8781623046772594769956) (lf 136904298930329) (lf 136904298930329)) (lf 3350935)) (node (node (lf 5972893719) (lf 1130507969470382092) (lf 5972893719) (lf 5972893719)) (node (lf 1581121) (lf 909804095509102604) (lf 1581121) (lf 1581121)) (node (lf 129757943185572) (lf 8560199085085080240196) (lf 129757943185572) (lf 129757943185572)) (lf 6715317487938654404632)) (node (node (lf 87045020344130017658339344) (lf 1130525563267301412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352457) (lf 8560081965106489327636) (lf 5973352457) (lf 5973352457)) (lf 131957436235982) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 9150449846254446313516) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 891787497707847688) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 8781650062872800903194) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293449)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 8560199052099731406856) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 7969849217236121141290) (lf 15101304989) (lf 15101304989)) (lf 3424597)) (node (node (lf 1946378259) (lf 1130525562193559572) (lf 1946378259) (lf 1946378259)) (node (lf 14161584323) (lf 7969786150348663422988) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 8560262136579375169606) (lf 128108608413863) (lf 128108608413863)) (lf 8855211858086892765208)) (node (node (lf 11476983971) (lf 1130514568553513002) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 747682203089190934) (lf 1679437) (lf 1679437)) (lf 132507192074417) (lf 117659287601196))) (node (node (node (lf 9887797112474236461060) (lf 7822284277342989189172) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040583343) (lf 909801896485847048) (lf 16040583343) (lf 16040583343)) (node (lf 999917878962176198) (lf 891817184522125344) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326231)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705049) (lf 6272559594774731063308) (lf 8120705049) (lf 8120705049)) (node (lf 122609909481630) (lf 7305793455477668479024) (lf 122609909481630) (lf 122609909481630)) (lf 3473761)) (node (node (lf 33537319477269) (lf 138004682096662) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931077) (lf 8560289126291302236172) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 8560289168072744091736) (lf 16175145191) (lf 16175145191)) (lf 7896161310237346398232)) (node (node (lf 12148056197) (lf 1130514569895690302) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 765703198936973334) (lf 5436465227) (lf 5436465227)) (lf 2056371) (lf 105565330604086))) (node (node (node (lf 385041) (lf 9150593966940080570422) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 747672310303211528) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 118753162035232) (lf 6510288981) (lf 6510288981)) (lf 3178801)) (node (node (lf 7822230220957885309060) (lf 1130511267736879112) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575917) (lf 76971182833676) (lf 4362575917) (lf 4362575917)) (node (lf 15101296856) (lf 891817185193279550) (lf 15101296856) (lf 15101296856)) (lf 3408249)) (node (node (lf 6375612447) (lf 137999849668640) (lf 6375612447) (lf 6375612447)) (node (lf 5973270597) (lf 8559982885914686996500) (lf 5973270597) (lf 5973270597)) (lf 7315497005) (lf 105563585773596)) (node (node (lf 1035927981531652258) (lf 1130531063375659082) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 909834881834975254) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130775) (lf 1572928)))) (node (node (node (node (lf 872488965) (lf 1835104) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 630578719991365640) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 84667764310042) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195139)) (node (node (lf 5435957257) (lf 117661435084876) (lf 5435957257) (lf 5435957257)) (node (lf 12148162724) (lf 882780299124572168) (lf 12148162724) (lf 12148162724)) (node (lf 1117012018962530456) (lf 882796791798988838) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3260743)) (node (node (lf 5972893717) (lf 1130525561656688652) (lf 5972893717) (lf 5972893717)) (node (lf 35738356162593) (lf 6125057699778824273932) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1071964470836330564) (lf 1892455) (lf 1892455)) (lf 94568200896536)) (node (node (lf 87046201075363972919787536) (lf 1130507971215212582) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12101532535098593296392) (lf 882786896194338836) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 1080995317645164718) (lf 112160655638556))) (node (node (node (lf 13221798021) (lf 112161729380396) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 999873890375352328) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 882796790993436704) (lf 48934106488855) (lf 48934106488855)) (lf 3260685)) (node (node (lf 945853788618653843) (lf 131955623329876) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 135252212596902) (lf 1071931485487497224) (lf 135252212596902) (lf 135252212596902)) (node (lf 1008927826794610844) (lf 891806190077001770) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3359063)) (node (node (lf 86871888846994) (lf 137999715434518) (lf 86871888846994) (lf 86871888846994)) (node (lf 15235342531) (lf 7305793435686459179020) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 8781695123058330501190) (lf 135805726941383) (lf 135805726941383)) (lf 98966247473176)) (node (node (lf 15235113123) (lf 1130531061228175402) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 104457765650454) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990128) (lf 136350985551916))) (node (node (node (lf 112710479126669) (lf 9150539922645040398388) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695672337) (lf 1044909887320227848) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951430) (lf 1044939574134423584) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244321)) (node (node (lf 99516071190661) (lf 138002266234954) (lf 99516071190661) (lf 99516071190661)) (node (lf 1405189058732671000) (lf 7305577262904345001996) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 53332689952801) (lf 7969885249331675054128) (lf 53332689952801) (lf 53332689952801)) (lf 3359083)) (node (node (lf 121506572230805) (lf 1130496975293464602) (lf 121506572230805) (lf 121506572230805)) (node (lf 6912925767) (lf 891794094777614356) (lf 6912925767) (lf 6912925767)) (lf 136355549880550) (lf 8265105198911463276568)) (node (node (lf 1324087980348203042) (lf 1130531062570352702) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5302214727) (lf 792726996127137814) (lf 5302214727) (lf 5302214727)) (lf 1126035161941164210) (lf 123157516910646))) (node (node (node (lf 647215) (lf 8855355995265201438784) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 7305676339897124077576) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120967257) (lf 999917870841004064) (lf 8120967257) (lf 8120967257)) (lf 3326257)) (node (node (lf 10256777044238889312274) (lf 1130522262853320712) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4094009373) (lf 6125012663782550487052) (lf 4094009373) (lf 4094009373)) (node (lf 1859779) (lf 972881979022901310) (lf 1859779) (lf 1859779)) (lf 3506553)) (node (node (lf 4228112407) (lf 138001863180320) (lf 4228112407) (lf 4228112407)) (node (lf 7047094343) (lf 882786895388737556) (lf 7047094343) (lf 7047094343)) (lf 1941709) (lf 131951865233436)) (node (node (lf 95669055742114) (lf 138004279394384) (lf 95669055742114) (lf 95669055742114)) (node (lf 62128917192781) (lf 108857020432406) (lf 62128917192781) (lf 62128917192781)) (lf 16577650871) (lf 126457528238156))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1130534363252768862) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 127550328799254) (lf 696403) (lf 696403)) (lf 136905775456473)) (node (node (lf 1433759) (lf 116561118134336) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 7231916385199915925512) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764505) (lf 7969759141945038684196) (lf 119311441764505) (lf 119311441764505)) (lf 3211577)) (node (node (lf 13745439023113) (lf 137998104707084) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 7969687071156861091852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15638225061) (lf 8781623061066245931070) (lf 15638225061) (lf 15638225061)) (lf 3416479)) (node (node (lf 14966841503) (lf 138004279394336) (lf 14966841503) (lf 14966841503)) (node (lf 5973352517) (lf 6494019607249497178132) (lf 5973352517) (lf 5973352517)) (lf 7584211023) (lf 9150359765465805717532))) (node (node (node (lf 2483134469) (lf 1966192) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 7969660047360073564168) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237829) (lf 7969759136447480545306) (lf 121510599237829) (lf 121510599237829)) (lf 3350935)) (node (node (lf 11879456909) (lf 131955086458956) (lf 11879456909) (lf 11879456909)) (node (lf 4228309031) (lf 891787498379329544) (lf 4228309031) (lf 4228309031)) (node (lf 5570650139) (lf 8781559997477323096102) (lf 5570650139) (lf 5570650139)) (lf 3375437)) (node (node (lf 10268868744) (lf 1130494775867523092) (lf 10268868744) (lf 10268868744)) (node (lf 1581246) (lf 6494019602851450667020) (lf 1581246) (lf 1581246)) (node (lf 65428391780391) (lf 8560199086184591867974) (lf 65428391780391) (lf 65428391780391)) (lf 123155503644696)) (node (node (lf 2886000675) (lf 1130522264866586662) (lf 2886000675) (lf 2886000675)) (node (lf 614467) (lf 909808493958610964) (lf 614467) (lf 614467)) (lf 62129856913457) (lf 126454307012636))) (node (node (node (lf 9664798852) (lf 123156845821996) (lf 9664798852) (lf 9664798852)) (node (lf 12819243183) (lf 693629114774667272) (lf 12819243183) (lf 12819243183)) (node (lf 119311441748167) (lf 855780690384781344) (lf 119311441748167) (lf 119311441748167)) (lf 3260687)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (node (lf 8120623157) (lf 8781650052977196253192) (lf 8120623157) (lf 8120623157)) (node (lf 53332690001951) (lf 972870983906623530) (lf 53332690001951) (lf 53332690001951)) (lf 3440987)) (node (node (lf 18143888236565) (lf 138001863180310) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704884293) (lf 8781541968785162420236) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266394278) (lf 8560262138778398425162) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9150449835259330035736)) (node (node (lf 1315079680977813508) (lf 138000521101360) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793800333) (lf 118753161642006) (lf 121509793800333) (lf 121509793800333)) (lf 13651122103079349665842) (lf 116560312827956))) (node (node (node (lf 112711552966797) (lf 131953475846196) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 738665111048454152) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 999906875724562464) (lf 48934106603545) (lf 48934106603545)) (lf 3195173)) (node (node (lf 117110136348821) (lf 1130488177992351752) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371881738282) (lf 8559955859918876213260) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12986944728738332016672) (lf 8560262124484747264048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408241)) (node (node (lf 120956816408716) (lf 1130514567479771162) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023109831) (lf 6125012668180596998164) (lf 127008023109831) (lf 127008023109831)) (lf 1630362445313294378) (lf 123155503644696)) (node (node (lf 100617059360931) (lf 1130514570432561222) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 96762392346646) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 112163071557696)))) (node (node (node (node (lf 1335429) (lf 1736788) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 5682227753418909384712) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1071975465952673814) (lf 14295916691) (lf 14295916691)) (lf 16712007896)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7305766411889671651336) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 7969885242734605287460) (lf 136904298930389) (lf 136904298930389)) (lf 3359035)) (node (node (lf 48930482233367) (lf 1130494775330652172) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935550622) (lf 855760899175350284) (lf 105565935550622) (lf 105565935550622)) (node (lf 15637979301) (lf 8560181070686570725444) (lf 15637979301) (lf 15637979301)) (lf 3383707)) (node (node (lf 53328528777241) (lf 1130507971080994852) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973254153) (lf 7231916391796985692180) (lf 5973254153) (lf 5973254153)) (lf 13503521126143398363182) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 8855256905078282829868) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 765686706262425608) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 972862187813601306) (lf 990910679573217476) (lf 990910679573217476)) (lf 3211529)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8781541966586139164680) (lf 34638307581975) (lf 34638307581975)) (node (lf 190221015138330) (lf 8560262118987189125158) (lf 190221015138330) (lf 190221015138330)) (lf 3342673)) (node (node (lf 14496768136) (lf 1130512368053829652) (lf 14496768136) (lf 14496768136)) (node (lf 5033746499) (lf 8781415867995595816972) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 1044943972181082182) (lf 131407277777095) (lf 131407277777095)) (lf 1245208)) (node (node (lf 11476967587) (lf 1130507971483648042) (lf 11476967587) (lf 11476967587)) (node (lf 13826097355) (lf 8191327227616722354196) (lf 13826097355) (lf 13826097355)) (lf 13577312605488510992464) (lf 100067101294636))) (node (node (node (lf 42333143965709) (lf 136350985551916) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452267) (lf 855758700152094728) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 972874282441244704) (lf 122609976631495) (lf 122609976631495)) (lf 3227927)) (node (node (lf 117108257235091) (lf 9150666047623862812768) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362510361) (lf 666609712812425228) (lf 4362510361) (lf 4362510361)) (node (lf 123160269340830) (lf 8781623050071129653290) (lf 123160269340830) (lf 123160269340830)) (lf 3375457)) (node (node (lf 33537051025429) (lf 138003205521430) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295802051) (lf 1071933684510752780) (lf 14295802051) (lf 14295802051)) (node (lf 7584161895) (lf 1044957166320730192) (lf 7584161895) (lf 7584161895)) (lf 8265060162915189489688)) (node (node (lf 99517413499013) (lf 1130534360165761072) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097464460) (lf 765702099425329174) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023603) (lf 131953475846196))) (node (node (node (lf 918828892453732493) (lf 112162400469046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607917) (lf 7231871349203642138632) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 1044943972181000224) (lf 8120901719) (lf 8120901719)) (lf 3260711)) (node (node (lf 7822230220957885309074) (lf 1130496974085505032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499757) (lf 882782497342144524) (lf 499757) (lf 499757)) (node (lf 123709958095064) (lf 882809985938522174) (lf 123709958095064) (lf 123709958095064)) (lf 3359091)) (node (node (lf 2214846491) (lf 1130531060154433562) (lf 2214846491) (lf 2214846491)) (node (lf 126458200178887) (lf 7305604288900155785236) (lf 126458200178887) (lf 126458200178887)) (lf 892973) (lf 94568469331996)) (node (node (lf 126455515504802) (lf 1130534361642156102) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966972615) (lf 104458973855766) (lf 14966972615) (lf 14966972615)) (lf 7986798647) (lf 126456722931776)))) (node (node (node (node (lf 1597603) (lf 126458870415456) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 7231754255613330292744) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308436063486623812) (lf 855768595756744730) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1941725)) (node (node (lf 5435957261) (lf 8855392030659290234956) (lf 5435957261) (lf 5435957261)) (node (lf 3557072917) (lf 8781505937789120135176) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570708) (lf 7969759143044550311974) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3547567)) (node (node (lf 18143619751945) (lf 1130512367516958732) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356260913) (lf 76971182915596) (lf 35738356260913) (lf 35738356260913)) (node (lf 127558517031076) (lf 972885277557784644) (lf 127558517031076) (lf 127558517031076)) (lf 7526974227183351070744)) (node (node (lf 87046200935750735069642768) (lf 1130534359360454692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094281) (lf 8781442893991406600212) (lf 7047094281) (lf 7047094281)) (lf 131957436235950) (lf 9150449837458353291292))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 909801896485765128) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 747687700647411744) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178765)) (node (node (lf 14161191059) (lf 9150621005030519259220) (lf 14161191059) (lf 14161191059)) (node (lf 104465887019174) (lf 972852292208951304) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832804045) (lf 7453367404769078444074) (lf 14832804045) (lf 14832804045)) (lf 3473749)) (node (node (lf 237595) (lf 1130534358286712852) (lf 237595) (lf 237595)) (node (lf 15235326147) (lf 8560081960708442816524) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 8781623065464292442182) (lf 131407143526599) (lf 131407143526599)) (lf 7527082313574408159256)) (node (node (lf 12013854883) (lf 138000118448170) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 855768595756695574) (lf 44535388921925) (lf 44535388921925)) (lf 132507057856689) (lf 123156845821996))) (node (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 74772159660040) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101266) (lf 104458973855776) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3490077)) (node (node (lf 86321931657349) (lf 136354877866086) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405158271735988248) (lf 6493920523659648335884) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1843297) (lf 882802289357127728) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 33537319477261) (lf 137999044313114) (lf 33537319477261) (lf 33537319477261)) (node (lf 14295801989) (lf 81366008119316) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 8781695132953935151192) (lf 16712016103) (lf 16712016103)) (lf 8265096191712208519192)) (node (node (lf 810742502000967812) (lf 138001460625470) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465223) (lf 909818389160312854) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 112162400469046))) (node (node (node (lf 647185) (lf 126456051843126) (lf 647185) (lf 647185)) (node (lf 1080969475564880044) (lf 7969741112153366380552) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120901717) (lf 122052099571744) (lf 8120901717) (lf 8120901717)) (lf 3244337)) (node (node (lf 47832447000599) (lf 1130512367248523272) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 1044912086343401484) (lf 4362575901) (lf 4362575901)) (node (lf 1859683) (lf 7969885257028256448574) (lf 1859683) (lf 1859683)) (lf 3424633)) (node (node (lf 2080595991) (lf 138000118136864) (lf 2080595991) (lf 2080595991)) (node (lf 7047012421) (lf 738671705165398036) (lf 7047012421) (lf 7047012421)) (lf 1974509) (lf 117658213859356)) (node (node (lf 3154485291) (lf 1130534361910591562) (lf 3154485291) (lf 3154485291)) (node (lf 6510223439) (lf 107757508788246) (lf 6510223439) (lf 6510223439)) (lf 16712130743) (lf 116561923440716)))) (node (node (node (node (lf 1409359877) (lf 131956831289446) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 8781280757807751200776) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 972862187813208090) (lf 119311307530437) (lf 119311307530437)) (lf 3219847)) (node (node (lf 3288604689) (lf 9150593979034708475980) (lf 3288604689) (lf 3288604689)) (node (lf 12148162708) (lf 7969876220142187741192) (lf 12148162708) (lf 12148162708)) (node (lf 1117015867454570648) (lf 7969876236634862157862) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293511)) (node (node (lf 2214797321) (lf 1130534357749841932) (lf 2214797321) (lf 2214797321)) (node (lf 4362575921) (lf 6272631652368769122316) (lf 4362575921) (lf 4362575921)) (node (lf 61029942616135) (lf 8191327254005001420868) (lf 61029942616135) (lf 61029942616135)) (lf 98966247473176)) (node (node (lf 87046201075363972785569808) (lf 1130511269750145062) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1663051) (lf 8191237155624174780436) (lf 1663051) (lf 1663051)) (lf 131407076245678) (lf 8486457122796149047324))) (node (node (node (lf 1122313) (lf 9150539918246993887276) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1071931485487022088) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 91264834125856) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (node (lf 135252682399910) (lf 8191327221019652587528) (lf 135252682399910) (lf 135252682399910)) (node (lf 1826911) (lf 7969885246033140170794) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 10604478619) (lf 137999849668630) (lf 10604478619) (lf 10604478619)) (node (lf 14161633475) (lf 882782498147827724) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 972888576092667978) (lf 135805726941351) (lf 135805726941351)) (lf 7527091320773662916632)) (node (node (lf 8338730055520019054755) (lf 1130534359763107882) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 107756703186966) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507124957360) (lf 1409068))) (node (node (node (lf 112711552868493) (lf 116560312827956) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1071931485487104008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 1071961172301299744) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 117108257235077) (lf 138003608412254) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058732654616) (lf 7453151215494289850380) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332287299617) (lf 8781541988576371720240) (lf 53332287299617) (lf 53332287299617)) (lf 3457387)) (node (node (lf 121506572230797) (lf 1130500273828397082) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 81369229344788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7315677227) (lf 9150548914451132366872)) (node (node (lf 1324114368627269666) (lf 1130534361105285182) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6375989323) (lf 891806189405683734) (lf 6375989323) (lf 6375989323)) (lf 991349) (lf 126456051843126))) (node (node (node (lf 1216014783430770704) (lf 7896161332227578953792) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1466419) (lf 765686708812726280) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 1044953867785797664) (lf 6510288921) (lf 6510288921)) (lf 3391797)) (node (node (lf 10256777044239291973655) (lf 1130525561388253192) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1564735) (lf 7010456379322219577356) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 999903577189777470) (lf 1859747) (lf 1859747)) (lf 3187075)) (node (node (lf 6375596055) (lf 138001997414432) (lf 6375596055) (lf 6375596055)) (node (lf 5436399625) (lf 891794094777696276) (lf 5436399625) (lf 5436399625)) (lf 1941677) (lf 136349911810076)) (node (node (lf 11678351531) (lf 138004682096720) (lf 11678351531) (lf 11678351531)) (node (lf 7584096337) (lf 972886377069330454) (lf 7584096337) (lf 7584096337)) (lf 2039929) (lf 131955086458956))))) (node (node (node (node (node (lf 548883) (lf 126458065109076) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 1130534363923857512) (lf 26941055131661) (lf 26941055131661)) (node (lf 712787) (lf 130849266335766) (lf 712787) (lf 712787)) (lf 16712122600)) (node (node (lf 1695903) (lf 9150548936441364922432) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 7305703361494888349704) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 7969786163542802956324) (lf 136904298930391) (lf 136904298930391)) (lf 3227961)) (node (node (lf 1677910037) (lf 1130488178260787212) (lf 1677910037) (lf 1677910037)) (node (lf 106115691372719) (lf 738667307118886924) (lf 106115691372719) (lf 106115691372719)) (node (lf 15235326117) (lf 891820483728162884) (lf 15235326117) (lf 15235326117)) (lf 3441021)) (node (node (lf 122058542669978) (lf 138004682096672) (lf 122058542669978) (lf 122058542669978)) (node (lf 7047094341) (lf 7305676346494193844244) (lf 7047094341) (lf 7047094341)) (lf 7584210991) (lf 7084360458003596869660))) (node (node (node (lf 4630618117) (lf 2031736) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 693629111150755848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237781) (lf 7969849208440028119066) (lf 121510599237781) (lf 121510599237781)) (lf 3482023)) (node (node (lf 11879456905) (lf 136353133035596) (lf 11879456905) (lf 11879456905)) (node (lf 4228309015) (lf 7969885227341442498568) (lf 4228309015) (lf 4228309015)) (node (lf 190221820510282) (lf 972868784883367974) (lf 190221820510282) (lf 190221820510282)) (lf 3440973)) (node (node (lf 118757524668552) (lf 1130496974890811412) (lf 118757524668552) (lf 118757524668552)) (node (lf 12953567408) (lf 7231889365801174908940) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 8781560015069509140550) (lf 61029808136231) (lf 61029808136231)) (lf 126454038577176)) (node (node (lf 3422871587) (lf 1130525563401519142) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 972858889278717972) (lf 113813212455107) (lf 113813212455107)) (lf 62129856716849) (lf 131951865233436))) (node (node (node (lf 10201669764) (lf 126455380754476) (lf 10201669764) (lf 10201669764)) (node (lf 16040468655) (lf 7969687068957837836296) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881991) (lf 882802288551657504) (lf 122610110881991) (lf 122610110881991)) (lf 3293455)) (node (node (lf 46732801187861) (lf 136353804124246) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526745) (lf 8781695088973470040072) (lf 4362526745) (lf 4362526745)) (node (lf 123710025162959) (lf 1044928579018293290) (lf 123710025162959) (lf 123710025162959)) (lf 3473755)) (node (node (lf 18143888236557) (lf 138001997414422) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704818693) (lf 909804095912099852) (lf 5704818693) (lf 5704818693)) (node (lf 9076843046387410583718) (lf 999917870841004112) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 105563317338136)) (node (node (lf 1315079681447600132) (lf 1130522265537675312) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1062970472097464516) (lf 122052099178518) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2056439) (lf 117659824472116))) (node (node (node (lf 774704907479523460) (lf 136351522422836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030849709) (lf 7969732104954111623176) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 108857020432416) (lf 6510288983) (lf 6510288983)) (lf 3309861)) (node (node (lf 117110136283269) (lf 137997836353544) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414163271698956314) (lf 8781316788803793485836) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1585320401054597152) (lf 8781623053369664536624) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457393)) (node (node (lf 990878240020267148) (lf 137999044706330) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117661570228418) (lf 6493947549655459119124) (lf 117661570228418) (lf 117661570228418)) (lf 1941613) (lf 126454038577176)) (node (node (lf 127005875298467) (lf 138001997496390) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1044931877552914454) (lf 13893198023) (lf 13893198023)) (lf 8121147479) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 630578716770140168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1044957166320730134) (lf 14430134467) (lf 14430134467)) (lf 208914994790460)) (node (node (lf 1140957193) (lf 126456722931776) (lf 1140957193) (lf 1140957193)) (node (lf 819754100241744018) (lf 855758701360300040) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622493337) (lf 972867685371740196) (lf 123709622493337) (lf 123709622493337)) (lf 3506491)) (node (node (lf 1677910025) (lf 1130496974353940492) (lf 1677910025) (lf 1677910025)) (node (lf 105565935485086) (lf 882782497342226444) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906414757) (lf 8781541999571487998020) (lf 15906414757) (lf 15906414757)) (lf 85772107743256)) (node (node (lf 53330676293661) (lf 1130512369127571492) (lf 53330676293661) (lf 53330676293661)) (node (lf 7046995977) (lf 7305703368091958116372) (lf 7046995977) (lf 7046995977)) (lf 132507192058063) (lf 7527091322972686172188))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 855758700152012808) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 1044919782925271066) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227913)) (node (node (lf 1812127763) (lf 8486511196778003169364) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 909801896888844296) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305045) (lf 7305703380186586021930) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 118757524668552) (lf 1130514567077117972) (lf 118757524668552) (lf 118757524668552)) (node (lf 13356277955) (lf 7305703363693911605260) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 1071965570347958342) (lf 131407277777063) (lf 131407277777063)) (lf 6715389545532692463640)) (node (node (lf 12013838499) (lf 1130511270018580522) (lf 12013838499) (lf 12013838499)) (node (lf 13691871426) (lf 8560289130689348747284) (lf 13691871426) (lf 13691871426)) (lf 13577312604388730732592) (lf 105564659515436))) (node (node (node (lf 42334217805837) (lf 8855256909476329340980) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 882780298318970888) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 1071953475719790624) (lf 135804653068487) (lf 135804653068487)) (lf 3277079)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705077) (lf 6051198665889813790732) (lf 8120705077) (lf 8120705077)) (node (lf 123160269275294) (lf 855780691592855600) (lf 123160269275294) (lf 123160269275294)) (lf 3408225)) (node (node (lf 33537051025421) (lf 138003608223766) (lf 33537051025421) (lf 33537051025421)) (node (lf 14295867589) (lf 8560262104693537964044) (lf 14295867589) (lf 14295867589)) (node (lf 8121032807) (lf 1071978764487606352) (lf 8121032807) (lf 8121032807)) (lf 8855355973274968883224)) (node (node (lf 12148121765) (lf 1130511271360757822) (lf 12148121765) (lf 12148121765)) (node (lf 1062970472097415308) (lf 909817289648668694) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056419) (lf 136351522422836))) (node (node (node (lf 918828892453707908) (lf 116560447045686) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030833297) (lf 7305658325498614562824) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401625) (lf 1071965570347876384) (lf 5973401625) (lf 5973401625)) (lf 3309863)) (node (node (lf 7822230218758660702340) (lf 1130500272620437512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499741) (lf 891789696731103244) (lf 499741) (lf 499741)) (node (lf 15101313244) (lf 7969876249829001691198) (lf 15101313244) (lf 15101313244)) (lf 3252619)) (node (node (lf 2214846487) (lf 1130534358689366042) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575865442498) (lf 693635711844433940) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7584194637) (lf 98966515908636)) (node (node (lf 126456052375714) (lf 138002265931850) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040714439) (lf 972881979022753814) (lf 16040714439) (lf 16040714439)) (lf 7986667575) (lf 131954281152576)))) (node (node (node (node (lf 106663500726404) (lf 131956428636256) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 7305541231908302716936) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 882790193923620890) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16779149532)) (node (node (lf 2214731785) (lf 9150539935839179931724) (lf 2214731785) (lf 2214731785)) (node (lf 93091568025196665124454420) (lf 7305793433487435923464) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905638552) (lf 7969849215037097885734) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162439)) (node (node (lf 2214797333) (lf 1130514566540247052) (lf 2214797333) (lf 2214797333)) (node (lf 4362592305) (lf 972854491231813644) (lf 4362592305) (lf 4362592305)) (node (lf 129757540286628) (lf 999906875724660804) (lf 129757540286628) (lf 129757540286628)) (lf 9150287705672744402968)) (node (node (lf 87046201075363972919820312) (lf 1130496976098770982) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 7047159817) (lf 7305793440084505690132) (lf 7047159817) (lf 7047159817)) (lf 1080995317645164718) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 8855355984270085161004) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 74772159578120) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 765703198936973344) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 12013756563) (lf 126458065109076) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 999873890375827464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 882798990822244394) (lf 14832803997) (lf 14832803997)) (lf 3490133)) (node (node (lf 253979) (lf 137999044263958) (lf 253979) (lf 253979)) (node (lf 13624729795) (lf 8781442889593360089100) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 8560289158177139441734) (lf 131407143526567) (lf 131407143526567)) (lf 7822230218754297856024)) (node (node (lf 15235080355) (lf 1130522265135022122) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 91262015504406) (lf 44535388921869) (lf 44535388921869)) (lf 132507124990184) (lf 126455380754476))) (node (node (node (lf 9887797121271134814221) (lf 8855355988668131672116) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 62125695688749) (lf 972852292208558088) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108004270019068102) (lf 972881979022753824) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178785)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (node (lf 11511308769138041061400) (lf 7010429357724455305228) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 53332690018385) (lf 7969876242132420296752) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 10478020867438799962132) (lf 1130493676758532122) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 954875284410613892) (lf 855765297221779476) (lf 954875284410613892) (lf 954875284410613892)) (lf 136905372803303) (lf 9150539907251877609496)) (node (node (lf 1368103) (lf 1130522266477199422) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 972868784883023894) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 116560447045686))) (node (node (node (lf 385055) (lf 131953610063926) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 8781397851398063046664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973385241) (lf 127550328799264) (lf 5973385241) (lf 5973385241)) (lf 3260721)) (node (node (lf 10256632915856673923090) (lf 1130514566271811592) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4094074925) (lf 693631310576697356) (lf 4094074925) (lf 4094074925)) (node (lf 843875) (lf 8560181067388035842110) (lf 843875) (lf 843875)) (lf 3449251)) (node (node (lf 4228112411) (lf 138000520839200) (lf 4228112411) (lf 4228112411)) (node (lf 4765294601) (lf 747678904554356756) (lf 4765294601) (lf 4765294601)) (lf 16175177933) (lf 123155772080156)) (node (node (lf 368683) (lf 138003205521488) (lf 368683) (lf 368683)) (node (lf 6510223437) (lf 972885277557686294) (lf 6510223437) (lf 6510223437)) (lf 16577781975) (lf 117661435084876)))) (node (node (node (node (lf 2483101701) (lf 136354877866086) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 666607513118081032) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 7231871359099246788634) (lf 119311307530389) (lf 119311307530389)) (lf 3252619)) (node (node (lf 5436088337) (lf 123158993305676) (lf 5436088337) (lf 5436088337)) (node (lf 99517749035156) (lf 8191237149027105013768) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117015867454554264) (lf 7453376409769309945894) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3342663)) (node (node (lf 5972959257) (lf 137998641578004) (lf 5972959257) (lf 5972959257)) (node (lf 4362477601) (lf 7969732107153134878732) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616103) (lf 8560262135479863541828) (lf 61029942616103) (lf 61029942616103)) (lf 100065759117336)) (node (node (lf 1335331) (lf 1130512369261789222) (lf 1335331) (lf 1335331)) (node (lf 5167996995) (lf 891794095449096212) (lf 5167996995) (lf 5167996995)) (lf 1974385) (lf 9150539909450900865052))) (node (node (node (lf 1188963496839159812) (lf 116559775957036) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7449600047) (lf 693629111553441800) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 792726996127137824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 29139004497941) (lf 9150593984532266614870) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 8560262102494514708488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 8560181056392919564330) (lf 6510338135) (lf 6510338135)) (lf 3424599)) (node (node (lf 10470252690) (lf 138000118136854) (lf 10470252690) (lf 10470252690)) (node (lf 15235375299) (lf 8560172032700990390284) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 999910174259544138) (lf 131407143297191) (lf 131407143297191)) (lf 100065759117336)) (node (node (lf 1351717) (lf 1130507971886301232) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 108856349032470) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132506990739632) (lf 100067638165556))) (node (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 6272631650169745866760) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348821) (lf 891820483057057824) (lf 53332287348821) (lf 53332287348821)) (lf 3293473)) (node (node (lf 117110136316053) (lf 1130480481410842632) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228358171) (lf 666609716033650700) (lf 4228358171) (lf 4228358171)) (node (lf 1585320401457315920) (lf 972874282441506864) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3285391)) (node (node (lf 121506572181645) (lf 1130507970409906202) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393151171) (lf 1044916484389912596) (lf 118211393151171) (lf 118211393151171)) (lf 7449698347) (lf 117657945423896)) (node (node (lf 1324114369164140578) (lf 138001863278660) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7449731147) (lf 1071950177184858134) (lf 7449731147) (lf 7449731147)) (lf 958549) (lf 131953610063926))) (node (node (node (lf 1302673) (lf 8265096213702441074752) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 7969759126551875895304) (lf 3691421747) (lf 3691421747)) (node (lf 8120901657) (lf 1044957166320730144) (lf 8120901657) (lf 8120901657)) (lf 3424565)) (node (node (lf 10256777044239291965458) (lf 1130531058946473992) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 7231817308207136849932) (lf 4362592311) (lf 4362592311)) (node (lf 15504007363) (lf 1044939574134571070) (lf 15504007363) (lf 15504007363)) (lf 3219847)) (node (node (lf 6375858207) (lf 138002265882656) (lf 6375858207) (lf 6375858207)) (node (lf 7047159879) (lf 81369229426708) (lf 7047159879) (lf 7047159879)) (lf 15906480301) (lf 1277980)) (node (node (lf 11544125602) (lf 1130525566756962392) (lf 11544125602) (lf 11544125602)) (node (lf 101553901350691461298487312) (lf 1071965570347876374) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147497) (lf 136353133035596))))))
set_option maxRecDepth 524288 in
private def p30740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d271dc181030a05ac4d5895b127e26e44ba8233015e0f9404e807d0c86187c32683291c8a0c2a703c07f1bcd1876194830a83eb18440fa8e3b1c22093c30e82230c4306cc100461d9c22093c30e8311010e06140c081eb140a25bc00a83b11c7918764fe82a31c22254c4c38e070216393407b864d0c3e190c0fa861d042626f4127809f0c420c4c1878185140a37dc71f46219c22093c4c38e0712a6042c1518e4d01ee192c30c8657013e393c4b7861d1c76392c4f180350c9e188434d85d30536066c0c984d509ba136c0a181451402281449a8429030a133c26583ed07d203c41e8843713da27d4008832d03da394628d835c9c9f060409e830f02860c4c0c94e4d815602bc70e896e9c9718442e783430a2d38467088e07130d387e15183131c3d38ce6cd825c9c2338ec4ca89a90342187471981f51c9627341228213137a08d47088e4d06220a8c0ed866b0dde190c04583d100f939360fa861d042626f411a8185140a254c6fb807d0c86187c33582a91c09384670889869c9738ec4ca89a9034207d4101861104aa088c7258e47013a261a725c24b1c660f446fb808b030a2812723c22f00fa380c32183130c3e0c2c33582a303b538ee30e81f50406085c10d89bd139a08b471d816b030a28144c38df7013a01f4321861f0cd6391c4d48e031c0a392618982a30615391e71d816b0c3a07d410b89bd043627341168185140a37dc4a98987013a01f4321861f0c9a06044b780af010a06ac0f58e458546042c07b4e3b8c3a07d410d8e3b1c87093c6f34e3b9352261c71d8e229c8305d407b4e3b8c3a07d410d89cd042e26f40d2809d045a080c18f82a31c3f09746cd81da9b4b1bf4334461d923a07d471c89870122184471d89bd044e18740c28181140a254c4b781471c3e040408481031b49387e6fb8e071c3e38fe0fc807c8c3b07d471c8987048a24741018311061e0a8c1898e3f0c3a050c0a3813d12dd18760488e070326195c32c86190c3a192c31b8051000203dc4a94e3f8202045c08e8da5926a240401b8da49c7707d471c8245042208040068011002a38744b78e3b061e021c0c283b1140a38f625189f49c7738744ca81f50406174c189829b123a00944c380911c0e184c4b78165028e01443b78637052a187449a865901d204040c94e398c220894114824b1c6938de1148e35835a0802719c1f500fe0204187826b065137ee6d183c313da278c1b889fc9bbb1bf434b41f58f7a38244de89871c0e377403f8185030228144a9896f1bee042c6fd8e111c3e07d403e4e318c3238be32b81949c3f02bc70f4e2d861e022c18983d11c57064c714c07d1c4b37fc32b4ddd9c460a8c4c38e070ba6171c4a9810b0576093c18783130652377407b864b0c32195c7128e110325389e01480449c4b050c09e896f1bf6051c052891c9c470c2c188824506513886057807d1c3f18fc32186190c3e195c3268195097e03e270ec1810281386e08480f703b638663278e178dbe19b270ac0f7007e384e32586fd0c55384604f89fc9bbb02ac0578ddc9c1f188c3374e0d849e0aea705c66f00fa188c3234e09849607f2703c16f12a538160d281da9c070974700c07d0ce637fe37e863e9bfb028412e86730c3218fc03e83d307aa37d26fdc143028a051c49a891d1bf300c40334df787c20f746fac9ed1b4627d26f9c07f01020c426f8c24f1bdf06ac0f54ded849e1b9e0d581ec8c4f189c3734deb808a37a603f8081014e379e194830e9bcb00bc0224de38146010a6f0c00f002a07526efc37913f937760a0896e9bb7028c0224dd98ba2171c1b4836b07da1152186c5d30b8e0aea185c30d010a0c2a6ebc2530b3a021c1874dd588f60ff42a88db09ba712d42164dd1890618226e7c1b5036e176a314c6290df5373602d83ce82af04d40ab467d8e0a19f26e5c0d71b8d37262f5835b087d371e142829c9b83022426844e38c1e138c6e087029b8b17d43044d919b22005a368c4e10bbe100c36886b3082d370e2f9848b0c11370638286ce9b7f03640b14dbd8812121425b80d9085d1ace37b86b28aaf155c6ddc5f10c0d1a3e36486d70d1d1b0638686c09b731abc35dc70d0d7519fe37b867e9b6f09c4134808a9b6b12e402d81649b6709240fd4db18c06137c37a86f70da136be2888615085936b62ef8461080610526d5c00b00260d5a6d4c1ad1b4f092c0fd4da5814e01021d4c3370751368e1f38337076136866d08c6906f631ca6d0c39106fe319a6cfcd9f156a0dec5534d9f9b322ae41bf8aa49b3b097c6cdc6690dfa19ca6ccc39106f22aaa6cbc3690bee0d9a6cac69b1b271b7c3274d91835e06c42ed4d8f87ce0d9a6c6c8fd1b170fa41d84d898b6e16fc1238d8787e2022a6c2c0b50825360e25883cc9b0317242ea84549aff17c43054d7d87a60ffa6bdc01306660cd407882990bb535e625883ce9aef15fc30b4d75814e011222cc2470b350ea61f383a888a711642e584529ae7184c2794d7191ee128c47e44cd865e0da2265c4cd010e132a6b7c40f0822176414d8d6d83a6072c00b4d6b8972185a6b4c70d0e01359e25886169acb0e842564d638816103400b4d618ada1ee46afc1cf0f99161e2c2858700f9357625f8407094d356e6ad82c90fb611a43ec4d5b8fd211a43f54d5985921f7a301c5dd0c05355e1fc83fd1139) (ReplayFast.packedGroup 6 0x3cce0b5810901ee064c0558f369dd73ccc7754e2580fa38940cd4eeb8306253c79c8181128608ec49c809702d6021c03e863f0dfa18d479d890500363cf4775891f016204fc0a1805307660eb44a483b712953cf679d89050036060c4a78f390302250c11d8939012e05ac6ff4f3b8306253c79c8181128608ec49c809702d601f431f86fd0c563b2448f801d022a00fa79cc3dd07c225246d189469e67060404282ad1d9625e404b8109007e18ac31686fd0dfe18fc31b8f33045e08d44df89ad1d9a3c8c1008203122600440288f37828604fa79ac3dd00f93cce0c08979012e060c4ec816b00fa0f741eb83e11d22274a798c9bf055a2502796c235034a1914336807d03c6146c2c5859d1e593cbe0b7813d028202c43098169014a02ac0a18235034a03dc325864f0dfa1b7c32b86450cda065403e81e309aa0f442c5808b099e091c796cdf714093cae1228ece9c6b16cc2ca498b931638d44d54f29848e1672787c1ad1e1d3c9e17189bc9e4b1a4c34f4f23842607f2790c3d11d3e26a412385b30b313c7e73f807c9e3b00cc10b8f1b835a075278cc2470b6d3c5e04b89729e2b02b449e4f1382d604f47474f11814a09ca787c21103fd3bae0828eea9d473a8c0c94f0d806e3c2e0d581d49e1301fc1394f078c5e18e2782c0af01ed3c0e20384bf09513c060c08eff848a0c3a77ec58f0c2216da77dc613048609cc03f80a5027a3be60a080b102d13bde11482271deb09041004ef38ba6171c0928ebb05713bc604b816f032603dc777ce4d0cb53bb60a080b11d8e247c775c11512713ba62aa86069dcf093c1874ee5805635d2771c437099625aa741c0a504363a0a312c6250d593b860d9824904013b7e12181ea9dbb183c37987050e053b6e005802902d204fa314c6290d6d3b661218dee8d871c1436146f58dee1bd276bc64700f91ac638286b09dab035c14e4ed3840226b2768c9d307be2772767c18106213b360ff81fd002202140a04ecb80360074489892b1d9302c40ac813e9d8f042408289208e031c043074ec592b6157c4b24d719ae22392761c0af1d353b06116822f132d3afe19680089d7b00ac0234e9d87c20f7474e4e7d814639f275dc0b11c3937e603f8df89d7325fc0b789489d1f3a3c49b816d12713ade4ba816f127d3ad601680469d670f8c1ef83d91d22245c758c0291bb53abe4d98da31361391e0d281f71c8d3ab612581fd0402080c0cf8e469d5738140f0852713613aa6377866a9d4f24fc49388ed1d4b041407b4ea38cb618be377862e9d4323dc6d188f49d2b3a5407b80f9054610dc18583130336135426584bf134d3a7e1ef83e31d3b26846d1899e9d3701f472a80fe9d2b02ac0578e949d3310dc21e84d3134d3a5e050807c8d1b1c343464e959c3a2562749c08706213a466d189e69d1f05bc0ba89549d1b007401f4e8b9342149c4f24e898dfe18da743ce0104bd3a161518e049ad317143078d690dd91c1e383860e9d0700cc0334e539ca619aa6cec9a111ee39c404c8d9c9d0305b40a3807d00a639fe31f86fd0c6939f601480669cf7184c014802b02cd39e61ef83e313c9189603e86250c91187e30f8e778c8601f273ac6ef0d3139ce0cf82009ce306940ee4e6f865a0d72736c101008518762e985c705761872735c32d087a0d72734c0110401399612582009cb30f7c1f18e439386368c4e049239b4627a2310c6211c7238240fa8e431246243a72bc64d01ed248e4d580930466093c1948975061e05ac0c28181127e26e4491895a9c8707d43108e39049e184c11c8e4306520c2c18782a300fe05ac0c2818102ca39941038e5907ca024c1038e57127224dc18f8e689cb3260c4b58e591cd3051c3c04e57847201f4321861f0c9a395c07b8e69015e25aa72bc101020e042c4908e5d1cad39a607b80fd015e10f42af8e6792c6368c4b24e659212241448d8907013a042c1f28e63815e393a30cc099021e01f431f86430c32187c315864d1cc300fc00080f68cf319e403e4e5f805a011271ece3d07b223e2721c1f50c42390c4884e5d80560102721c239049e0ca44bb830f012205ac0c28181128227244ae892382160f940a38e208c43248c12781f51c0e390c0b5818503020ca418582a30c41396e72a807c9caf255447380af0132043c727ce4f00f93936377864c8c430ca431081ab006607b47268e570a6617442e3845b0fe6204c72c8e5b087a0c7c49c4e5b863e25f272cc31f1305395e19485cf0b8e150c6d187f3063e25d42af897e9cab1934729c6ef0c85393e3228d9301ed39364bb895d135625044e48239015e042c1f280f70c9a187c321807d012e392e02288ee9c7b08cc71d88f900fa169c33cc64704c30984311c6230cf138ee050809911f1248e12789231bcd25c637e864a924718441278621044607d403f816b030a060471d82391c7a262c49d895712e2264c04e83e51246042c7104923828605140338031124538f60fa824f0c4238ec11c8181030a05ac03f8611044638f44bb895d128227241f28e4511de00a403381430216388404f89c49c8b007c04b81091bff00fc03e8dff0c5538f60fa824f0c4238ec0c0818502d6184411182051c8a0ca418582a31c79391604e80a1130138f611c8e3d12aa24e44c180af07ca157c03e897f0c86368c30f897d0c9a10f407f4e3d863e)) (q (ReplayFast.packedGroup 6 0x75c0b58087010a025c08483010c76061434d8959134e3a7430e892105460c2c4a889a91312265c10080150762128c4d04989847201f431f86430dfa1bbc32b864d1d2925464d38087010a184c2cc826d03fa268c277899709b607dc3da4921860218ec34d8185134e075c4ac8109012e05ac782864b0dfa195c0cd84db1345187630e863a8d370aa4084809703ae05ac4c6898b02d626340848097015e3c14778864b0c9e051c37e86df0c5619143368ecb12a2042404b816b1242242c7878e51121d18ee790816b0d3618ec08480970476385231dc69b03ae0c040848097010a25644cd80af0c763bc44868143028a24946fc898905c6265a34dc2a90d3526261018f23042e26644c48231003e097401f862f0ce918ee0eb89590602042404b816b010a051c0c9865d05c61b7c4cb863b03fa080c00d805086030c4c18082a306163a7c1568f209da702140cf81a51da53c860eb818713aa0df41c98f2113a2111c4eb4f21810e0df41c489d1139e3c5e19783669e2b27441be89d49d83065421b84d509953a7e189830105460c2c34dc2a713350c06084809703ae05ac180869b12b23c14325864f0dfa1b7c31586451d3e01f476089891d97007c01f4ec1812e01fc01f80190036243474180671332085c76049e18036278274fc087010a173c2e38e9f1d3a26a44d3859d030a266c18d83a3133226847908da30a8d1a6e084809703ae05ac4c6869b131725744c589571e1e256c728c2351c29262e084809703ae05ac043808503423854730823d0d9625bc3378e508d3705ac4c6869b0212025c782864b0dfa18ac4c589111d93006c01f498d8212025c1178e14931704240b58f050c9e1b7c336864b0dfa18ac04b8087010a262c70a803f047a000c00f898d1ca3077c71fc51b0b3927860a38050931b26f47878994931704240b58f050c9e1b7c3368645012e021c04281a5046a01f40f1851b0b3a3cb42c582e3030a27724a8c16b010e02144c581a5046a01f40f18e590a3616744e643018602184c0eb81650d3704240b5869b1e0a192c37e862b0c9e1b7c33689218212025c0b58087010a385401f822f046a08f4001801f1316077c791851b0b3a26f234dc109012e075c0b580851c2a08bc11a895d1e46256a180c1d70212025c0b589591e0a193c36f8645060226846d1899f0c6f0df44d1430182d6128c4d3818513360c04181c3a300f9075e0b580850302060c0eb8951060618dc78b899b134e25cc6fb8e51132e3b341008203002204fc0a1869b0636266479b8f230dbe243431d80508d3704246fb8f1703263bc432e8f150dbe249431d8ec900a2243231bc087010a27844c689e11dc20c0c4a88183030205ac31b89ad12ea025c084892100fa190c34d86ef0002395a490cee112ea021c04286130b8e174411f89bd0b3a14fc27789b508b626c426d843d11811a6e4a88ee112ea042404b8181135a2784181816b00fe021431f86430dfa1bbc31a86570c9a03dc79980ab06260c6c09f89ab028609cc490820300a118de4a8810f1e9e0c0c4a8818102d618dc0008ecb01ee08dc72d46379e9e27841818951030205ac04380850c6e04fc008801301560ec407b864f0dbe191434d807d046e08e40f689d313ba146c29f8e6b13a118de01e8e3f1e7e060471f8f4d028627840b5807d124207dc31b4f4d846e08b44df4e3f93c205ac7a68f4f1c7e2486181895102d6190c32286ef0dbe193407b80ad1e6e242476489209e9f025c04d89809e9b050c0c0863704060c9477d4637811e27841818951030205ac04380510c7218dc37786ff0c9a190407e807d086e10f411b823913a227747a5c53f06d92786770830312a2060c0c0816b13b2260c4dc8097046e278403e863f0c861bf437786570c9a0c6479949e18306021c7a389f11b460ec44f4833106ee2782181c9510306060418182a713b13d1e043808507b60f7c4f48a050d2f14fc2ce430392a2075c0c0816b010a1a5c78b899b12e6042474e8df71ca2265c76682010406004409f814306061bfc31b8051121a3c8c4cc831b0462380a181c6410cb201f418181929ca3075c6fb8e9d12a225cc084818113363c5c0b582371bfd37de00d801d121a3b244924697810e021434b898d87ca0f5c1f08df70b3a14fc4f3469792a2060472886970dfa18ac4c6801f1e8e25e404b8109007d3d2611f89bc9e8f0a9c4a8498d92a206047a382a713193d1e15180851bdd3d1618d82629ca30a8c4a881811e8a0a9c043808513a6368c1d889d1002a0cac21e8e5103e53d16770895103023d142af82a713593d16151895103023d147a3851b1cd63d2429f82a713a13d2615389dc9e8f021c04281f30b3a06ac4ca4f459dc225440c0816b010e02147a3859d1dc2146c735853f13a225f47a289b09e8f27744c389bd1e8b08dc722495183ae24f4770893f1e8625242af895112a53d0e0438da30762251c4a2c33106ee2512182c3190609254604380850b3a14fc7a08947070625427a0c087010a14bc2ce4e73810a38140ed8e73127d3cfe04b8e3b12ed3cf60428e0503b639cc4ba4e159cc21b2c33781db000a000c70a4e618c6619447304eeb87ca37da0ebceeb0302174c2e381d7057e1f8a79dce5303c126164c285b3130d3ce64bf8da312f93cde32e864f02d6042407b80fd015612fc09f81430329) (ReplayFast.packedGroup 6 0x15e1d9820300fa18fc37e86350b8e173c2a4861100ae128479180650b7616863d385830f49128648c837d12290b867b78ec0855f26f40fe8201040600540d683af132a0ecc6fd801f00aa24720d4c07d0c8e1b2c37086430dde19ac2c381e10b1a06a415785a11ad10b7e09c84a309423bac0bc89ef01361a6c16f89b305c6274c12782451342391c4e142df9dd605e44f7809b045601f432386cb0dc227d446d824b1dc209044e989a11386169c2c68e8705c20b7c29285230ada35a234dc4a313de026c09c89f51dd605e40eb869b1ece26cc11c807d0c861bbc32682e313a60c44151863b1ea225fa7b3cee10402268400a819f047a161c28d83691d151a6e25189ef013604e44fa8eeb02f2075c1f983591ece26cc11c807d0c861bbc32682e31eae0c44151869b0c753d9e09c84a313ea3bac0bc81d71dc208044d0819f047a01f432186ef0cd6076c15183110c760ab44e94f6382da260a6cdc2631b3638127a0c3e10c3e19ac1bb8e711339278625189e09c37075c18882a30c2216fc4e1852f045a26840d28e1b12fd3afe4da837d1d5d25461c189ba827304dc09a813912a23d041298ebf13b13d064a781d71d7e2764188830f05460c4c778898292a325447a082531ebf27541be8f569e8318447a083eb075a184c1d88331079e075c2cc859d011602947aec5530b7d3d064a884a3027204d40eb863b13a6094c188830f05460c4c778897e9d7f0b8c4dc8ee1049a3d4c10089a713e2067c0d6823b1326007c4fc809b07a6161c03e851b0c82167437f83ef0c363afc4f44951894604dc17189511d823b841268201033e3d047a9c24d040200541f583b09e8327944f789a107de026c1eb823b0b3a3c1628d858692a30b8c251894507d60ec400a837d136a0934100494586fa27ba180ca05087a254a0ebcf4f0602075c0438085128a25444b18da30d2e3d9a710c3d91d211926324807c8c7718ec4a74951928a0c0404380851c4206147a389511e0a3d046d1869705c63b427a0c185128a0c047708f409e0b3b844d886971e093d1e7a382370472274434b89dc9e8f3b844d689b10d2e3d224a8c16b00fa388409a8f470c861bbc326863f0dfa195c0c2816b02720b8c4a84f478c861bbc326863f0dfa195c0c283011dc226b47b189749e8326c417189d09e0b3abc1ef89bc9c933d247824e21928a075c1808ee102d63b047a381871e8207d411c807d0c7e190c37e86ef0cae193409a8e21129e39244c14e21826a0c0477089451d82075c0c38f4103ea08e47a3816b09463d4c6d1897f1c4225227a9c94502d625f44a38e21821238827a3c087010a3d7477589e91e8e3d4a7aec69713d20f5c4f34f41928a0c0404380851e821a5c4f5839513cd3d5e4e889d91b46128c4e94ec19d5e3a7e25189b8928b3a7c09a8f731ebe3d741808ee102d604e44a2807d1d820614782c9ad04722772760c3011dc2075c043818703ea08e44dc84a313660ec41988f60928b3dcc0b5863f0c861bf437786570c9a25140c2895192a2250c0848ec11ed5251632186ef0c9a18fc37e86571ee6075c0b581871eae2514724c109032639247824945810e253c2518949128a0ec27acc3770662273a7abc16b1eae24e421e8f589ee73dcc74fcf5d03ae021c7b38e9f07613dce17183011ee33b847b7c37d13693db608280f89ed7042407c4f6983560ae40f54f6786023b840eb8f659d8a25ba7b1c1d706023b844ad816b127e042478282ff03253d2611b8f489ec30ddc4d74f5f9eba0f8c1ea89fc9ebb0c047a08f5b87060df44fd4f59821e03e27abc95113053d5615380f69ea7368c4f84e578dde395a778c1091de13d460848f049cf339e44f683db13e93d0e31f807c9e7f3d3411889ac9e7b01f431f86fd0ce63ce618f82629e6f256c799c1a50b0d399e1ee83e11ccd272e4e5852d13813cb60a384db0eed3c86790823d047e266a790c9a9047627724f1c37713c5248e49189f09d3f0cc4739c37712c137e6100819f03b927864d783771d5d248629389a28cd30df44e845879c160772180c3010b0e253c0eb89371e8618ee25189488c3b1b2c33781dc8b0f0c040c2894312720c64180893d0c3a075c49b8185128608ec49c809702d6021c042858703ba146c334859d1282254c29389471b4625241ef807d0c7e1bf431a863a8cd3187449c809702d6262c4a9858b1bf11876042819f034a080449f4587860206144a181d7126e24f449c80970c3a08ec0b58087010a19bc33486cb0dfa191c33989211e62098c2cf85870b32254a490c30103ae24dc0c289430cde1b2c31e863b8c760b8c49f463b83ae24dc49c8097010a07f4791820313c2241230ec23b02d6021c0428e730cde1b2c323807d05c624fc1008015076225241e9894a86030c0430e863b12413a5617189749ca30f7c1f18f389c2f021c042859d0b32146c2cf8989931207826fcc23d013201f431f86430dfa1bbc339866b04c6160c0ee498b845e021c042859d0b32146c2cf81dd1313366c1314921860225444c1861d03ae2554154892092a306144bc4921815e2484251897e924305ac04380851b460ec44be8015087a080407f89750c9e08d470b8e048d37043c782463b855a08ec34d897d130205ac04d83d50c751a6e0b58da312fe0e8c4c0809b0c7701f432186ef0cd63cf230ec9730603))) (q (q (ReplayFast.packedGroup 6 0x187c1f483d1133e08f4099807d1ca63aaa4c7c1a700ae0fc430f83ed0b9e171c1be89d5131e18844d185490a4e20824c7c1d70112069c02b837d13aa0c4415183f10c3e0f444c0816d023a263c77089b51296267611c8e62931f0df402b81a7130205b41f8861f07d20f444d1823d0a4e04cc2c381a513692546119823d1331242e1f689e6834f3d3c0d348d98486022a3d2c975041a2422157c5cf0b8e0aba34bc3b106620eb43088243011602946bc463784a21a5a292c39513d50aae0bb82aa8a470fb41f889ec894b3a2c799431584a216642ce852f0b7d0abe12385990b3a16cc2a341a785c6069a0d4c3f113f9069e0bb8057034e0e741f483b106620abc0d48f53062a38846fa43159b460f8c3d242af83ae0fa4269843707620cc419580151b460bf40d48ee11ea60804790824100fa190c37786990f4a0abc4c7899e855f26741ae41a9873a3afa0d3c05703ae148c0d389151cf1069e157823f02ee015c0eb807d0c861bbc32681a71dc23dc44d883ed127e134c0578437088e03e408889b6834f0abc11f817700fa190c377864d00ae075c4a881330c6e06a40d389e507da14944a441a780ae05dc11f807d0c861bbc32681a9094a069a0d4c1d7133e0fb449e84d3015e10dc22380f9022226920d3c23f00fa190c377866b0c9a18fc37e867305fa075c485808909a610dc4c784471372271c0ff820304ba097c18a85830b0e07840d382ad11b206a24e3c6430dde19ac00a819f03ba146c6ec49b99e62271c4a08991822203f24c7c6430dde19ac31f86fd0ce608fc4e0898f040607fc0cf81db055a251a4c7c23f04ba0c6c4be490b83ae184c0fe82010406067c0d6890b0c7e1bf4331898f003e070a31bc23f02ee01f432186ef0cd60d6431b89a11d16078415689488c6f18dc09cc32d00fa190c377869903ae149c1ae843709a60224100819f0b0d04ce03e805703ae0904787820d03fa0804101819f0266245409c89e4922b184c485c3ed05bf134c1cf84ce8273190437f861b0c7e1bf431a898f122a007c16f413380fa190437f861b0c7e1bf431a890b003e04e44d0890d065a04ca485c6410dfe186c31f86fd0c6a2644485832d003604ce099805092a308fc0bb81d7132e3dbc4d883ed0a4a24fa157c0570a4627d41d189bd1dc226a417e8f2102ee075c15789ed07da254c292c4d3015e0ab421b8e9a8a470fc42918ee104a21a5c2ce89b10a5e2542291c1d707e2134c0bb85230d36149446e84470f4e265c4db893f132b04444c9c2ad1c29237646e89e507a6279a46ec3db07aa27ba34dc23104762662292c1d70a460fc40bb807d0c861bbc34c866b0a4a23744d8869b049a38fa46ec3f109a610dc0bb87a7132e0aac49f47a78c2209342cc859d0a5a16fa34dc99f136209346fc452583ae0fc42698437128a0cb41ae851b06fa167412689b48a470fc4250c4d3099e184c2e785c7048e16642ce85b30a8e0e7e22384f2855702bc1568e9a8273149c2c3405780ae04e46d189e906fa27e209cc0570272025c4c1420d84823c8a09cc13900ae28144f883df041a276415581d71dc2092c4d38201062208f40cf82a303b619bc36586471ec601f2106c13900ae28141068ee10555083609c8057140a0834155c55f1371083602b89a7027228141ef8177047e01f4252839f139208342d389f8841b08fc03e86430dde19ac31f86fd0ce623741318e87062a080c0ff819f035a161c0ed89930a4a148c155820d1ad10e7e32086ff0c3618fc37e863500ae090479181fd0402246c101819f00360b7e34d8051073e04ce099800880af3d3c02b813909420b8c16f86211ebd0b7e09c8eeb00ae0b7c25082e30c3e075c1218179047201f431f86fd0cae04d43d389d5061e260418989dc8f4f090c03e863f0dfa195c6d189948943015c3d382e30942026404d89d5048a2712250c13905be015c3d382e30c3e02241d883310456368c7758179094209144e78f41133b149c1bb899c894312847ab47a79e9e1e9a4e7c9d1133e391c4e047a782723bac0bc80570f4e187c11c807d0c861bbc33582df1b46273c0bc823900fa04d44f049cf939e279a4f0c63f0dfa195c4cac1d706fa265426d897c93bb04740c949cf8472075c4d189d5034a149c18882a303c526564e8830f062606644be47a785c6015a2d0c331014a0f3a170c09b13f90abe1be89fc80af075c02b82af1dc226b41278311061e0a8c189893f12ea02bc09a8ef0855f015c16f82e1055e022412583b11eb23d5a250c377139d0abe170813900ae187c16f81310c260abc2508233047a26644d18f23121a13bc0b28f2d12e512861008015075e0ecc0fe82030b8e368c2e785491dd605e403e863f0dfa18d434d84a107863c8c2d0461f83ea2772170c05705be368c09c8eeb02f226f44cb89ad047a1e9c157861f05c11e9e16f808907620cc44f042e18cd608f40eb831105463aaa02bc2df00ae02241d8833105c23b847b08ec085c30b7c02b80890762005417082410f4e07fa46dc099013627123d3c1390b8e0b7c6d185cf0a920ec419883ad0f4a16863098611079e16ec03281350b411e964f189ec80af0abc02b8ee11ee23b02157c099011e026c4da89c51e46246202bc13905fa3c8416f8da31dd605e403e863f0dfa18d415782e103fa080400a83af026a015a34dc01b00a9) (ReplayFast.packedGroup 6 0x255c483817f0342023c2c3869d8b06209230ec52300ae075c4ee852303ae1b842698437074a3c8430e898504823d3c34e837d128a157c4da469d83ae3bb44a989bd1352261c1568f2e8c3b0d6473c805712de25644b287a50a4e0cb4787835d12ae1a740d0861c8dc3148c02b81d70dc227761d880130662050473946e18b8e0e942e783590a923c8429181d70ba6174473c837d13ba261415f845b0482191c180855f1d1627c437089488603075c0a080ab02fe254c18089a9055a0b8474d49858c2626123d2c0571ec9148e29187a513ba075c0a080110ba6171c6ec49ef927e3bc44ba49dd80ae259a3d2c0570a4627740bf8089074a075c79087a512ce050400880ab016208047488f4f1bf52776044805703ae06a41f4896713de05042af8011040226d23d2c5c7074a173c1ac85490a4617444fe89a313f2149c4a5845b0dc310f446146478b8e173c1ac854913121e92291c3d101120e940eb809b06fa148c0bf8de71dc23d246fc8141002202ac05886690c8e368c4a3892d020a01f476f86430546395a323c51b1dc23d240bf809b07a20fcc29989dd00fa191c36586e1140e157c4f985a30b19281e1ca8a069bcf0df4291817f074a3c8471045238112075c291891507d2379c2af89e49c43026c1e8808903ae37e40a08011015602c41008dfb1b46267c4a3892d055a04147274dfb87a237ec03e86430dde1934708855f134225244db892e9c23254c49a89b7135137ee1e8803d132e24fc156807d1caa3a9a6fcc09b07a2022402b896312de368c76289651e1e08340fe8957120e080c03e801f076e39fc02a4dd985723b7a501c17b12a625244e5c55f127d26de1568ea4931326f429389968f4b265c49f82ad10e919a62e985c7057207ca250c23b132d0e96123805703ae184c1d2895f13aa04f40a080b10f4a0fbc33443a59e9e091c02b81d70c260e942508967130b04f40a080b10f4b376404544a19e9e0e9402b81d70c260df4250863712c604f40a088d901623762250cf4f074a0abc6d1837d048e16642d987a5046e075c250817f131201f431f86fd0d5626141ca89f2930b16cc2cf8f4f0b020e846be83951406136c4c243a580ae0fc40bf83ef07a21e9411b81d700fa190c377864d074a26dc1be8967139605044a580ab016235a621e8f6d126126de02b81d712c605044a38011015602c4496810501ee0a8c76f43a58f4a08dc1f8817f07a201f432086ff0c360fbc1f583a506fa268c4db89ee874b015c0eb8963133e27940a081a5074a02ac0588009003a24b23d2c24700ae075c30987a51dc226d44ad813d028202c46b488d91bb302940b44d6987de0df46f349fb80ae075c4af89fb13591e9612381d70f4a0abc2ce85990a5a069c4ee89b48f4b1e9412383eb07e20fbc6ec8de71ad205fc11d89b787a2091c03e86430dde1a641be89b71395379e02b81d712c627ec4d84dd980ae075c4ac89fb132d35a602b81d712ca26cc4fdce69028105fe0bd817f129d1e9604780970f4927ae72c89cc93d30f447a987a711b9278e21b84d293c307fc1018e8693bf05dc0ba894293bb0e544dd49cf939210f44a049519e4225447084697939e0f441ed83e113f227bc34b84ce939f0f441ea83d907a626246fa84cf0c6e1a5c4f249cb87e227e24e3ceef0335270679d807c937308d470249b7936e39ac4a549b78a3614842ca85b313f52676120808a93130f5c1e989228cf70a940f1439f814a022a0d3c1fd026709bc04540579e9e069c33d805703ae04cc26784d30c260e7c4f3469f8c3e149612981d71bcd069e33d8133034e1a7c292861f07b2267431089bf046626224cec1a70266015c0eb84d3099e19ec34f85250c3e0f6477084370c26090c4ce8311054626dc27984471362251c11c8ec2933b069c099867b0d3e149430f83d91e8e2622292c2510c6e167429785248d3f19ec02b81d70266133c26981a70c261a7c30f83d9137226941cf8611133926e67908988934b174c2e38245131f0aec18849898cf6015c0eb813309a610dc0d389d1088e250c4eb80af02ea0444485c07d1caa03e234fc67b0266015c308869f121608ac2cc859d0b7e152c29689cb045e267a485c05702661a7c33d890b1243075c3088253061e0c442cc859d06260a8c2cf85bf0a36152c29689cb1312267a485c67b00ae075c09984d3034e2744223839313ad1a7e0eb84a08cf704cc0d3892106fa19ec18a862113a90c5630883148cf70df44908133034e015c33d861f07c6242c4a886990dde190c09b807c8cf70df449081330d3e19ec1ed8377128a0ec419889de8d3f268c11789c48cf70df4490805703ae04cc2698437034e2754129830f0b321674189859f0a36263c4e2835d0d3e098c349867a931f0cac19683b113dd248602b81d70266133c0d389210d2e0df44c7861f134a157c4f749b782623a3a4d2cee11369263e12185990b660e0c4fd492186b204cc0d38057055e187c1f1837d1242242c34c86ef0c8601f40b689809217242c195832d07622512490c23d1345242e1f181d709a610dc490835c8267069c02b861107da0fc430f898f121604cc4cec9c10b76169c412413383ae02240d3805707da263c4e8831105460fc430f83d112fa05b408e81331dc226c44ce89468267015c1f6898f034e27444be816d0112075c18882a307e2)) (q (ReplayFast.packedGroup 6 0x15c0eb80fb0012257c4a1814111b6004400980ab016204144e98da30762274404483d107d60fa41008e4913b205f4181410580ae00244a1895f03ae0504058892b020a02ac00880fb11b6097c4cd8ee1135a20bc2af861f04a2186c25285a100f9186e1e883db0c6e27422d0c6430dde193437080f684bf00244a1825f094b05bc4bc425f81f600244df80571286257c0eb8141016224ac08288db1d1a18ac37e864b0c7e08bc055807d01f20f441ee843709a62762004c0fb0012097c770882f0602186c6d1839d00ae075c2e386110ba212946fa8e4312c602640a0801307620ebc1e883e9076601f44f385bb1246116c31f85a70dfa231435584bf07fd12960eb86690282236c00980ab01620ec41e883e9060701f432186ef0c9a0df44a58d6913f10c061f5831484bf186c07d869b0012368c1ce805703ae097c7218963133e02640a080b10c81097e0048da303ae174c2e385d10cd2050415f801307620df41f4894b134627e422d82ad02ff10f443841279b46015c0eb83eb0762004c198814112c20ddc4b1400982fe097c7708a0302fe097c77087a503ae050405880ab0026004407d88db02723d24004803d060237d44f28949125e0414181807d07a23bac4f884d3064e3944223831b024e1d1a181c6430dde193407c80f7086e0a8c252430182fe097c77087a503ae050405880ab0026004407d88db1e9200241818ee105c200f432186ef0c9a0c042af89b1124e3a9c08282a301f210dc252c1eb01120d9a180c63f0dfa18ac30e893484bf186c07d817f1e420c040eb81410162236c502817f1e4203ec004830111b6075c0a08011015602c432784a507463b340eb8141016202ac46d807d0c7e190c37e86ef0c56193470885a104be37dc49e8925020a00fa12fc07d0c861bbc335863f0dfa19cc31a820304be160c2c381e10742000c0d082ad00aa24ec10b89048b43250449489b7133112960eb8141016202ac009891513b90c0602b896f0f4a25744b2895907be21dc04c805700fa190c377866b126e0ab44e081db0b06067c4f0400982fe03ec0048ee111b604e450187a506b239e44a28f4900fa18fc37e865705c2075c0a080b1027a050c7b7855f1d8e261c18d819285c3272c4a94139938626ac2af89cc8013186c07d817f1e42168446d83591cf200241be894513fa268c09c8914801305fc79080fb0b42236c0eb8141002202ac058864f06b239e403e86430dde193448f817f01f63c842d081d7028202ac2e985c7057e236c1ac8e7900120b8476682030602380c29382ff13810b867988941139e3a6a004c5a111b6075c0a08011015602c432783591cf2002432384a505c1193e04482011bf516861ac8e7900ae25bc4ac88770a4e015c4ae8099054a27020bfc0fb0b420c5430d80fb0b4224c40bf81d711b6050405880ab0d3624cc26984370cde24f449289a1020a03e432787a78dbe1914181466f8b42075c07d893102fe236c0a080b100261a6c33783690c8119be2d081d71266134c21b80fb126205fc46d8141016224b412680ab0d36146c3d38e71034a19bc78286cb0ca20e8c4a48947855a03fa499c0fb0b4224c40bf81d711b60504058869b126637dc49e8925134e041474e8dfe926703ec2d0893102fe075c46d8141016224b412680130d361e9c320836913f6069428d8f051ce20f74337894f12661b2c15681051cc124b634d86110b3a16642df852d133e186c320c9470c8224b23d3c9270c8224fa0bfc69b00ae075c4ae896312b202640bf84d3088e24dc4b4817b132905fe02b89630f4e256c0d2895d013205fc4b58e671e0a164c2cf81f71d0d24c62d080fb062a1684334861b01f6236c0eb814101621a6c498824d001228164d089fb929224bc320c2ad020a385230dc17b02e224e2004c32d07b61a6c0eb8141016202ac03e863f0c82190c37e86ff0dde18ac30d864d0cd627cc004891f927a249474c8f6c8013075c0a080b101560694004801d123e0ab470249f383ae050405889270c3a24fa498c3590b9e171c2ce85990aa6151a43bc17112a919a602b837d12cd168607d81d701120f441f883ef1e9e05fc2d08141002202c4100882f0cd2251c496810500fa18fc37e862b1d191b8615181ea8cd302240eb85a10282004437086690a5e3d6a417cf4d1e7e26aa370c1d701f616840a080b107e205fc7a783d10d3601f431f86fd0c560df47a7894b126218760828e8c8b43015c291c3ef074b259c1be896281f70e9407d861f0a46157c4e98da31e29148e07d89fb048226b207dc3a503ae184c308852301f63b8412189850f4a0eb41d885a111b103ee291805703ae187407d8da30762258c009814081f718741d28f210a46075c2e985c70dc205044c282bf002602ac0588241105e134c21b89dd13e6157c4d089e5129224bc0d282ad020a21dc07d49f3936624fc0bd891493bb254c4de89a913da05ec15681a51c2221de32786df0cda078c28d8368905f09040eb8141016202ac0bf82e1122a3abc4d08949125e0694156810501ee07dc327882f0dbe099c33688770b06078a48ac1d7028202c405583df0abe265c493893f020a0ab407b864f0dbe191403e809712e90b860bf81d7028202c40558a051c223bac32786df0c8a0b8403e46e180ae075c4b1896f12b225943d283df1e1e083412081a7122a) (ReplayFast.packedGroup 6 0x27a47014525824e010c1268201033e0034292807f0c8e011400488eb11ce38ec18d898a8c8f00340048e4a8a4b184412681fd040206b4114819f04061a6c0bb800913d214941f8808b0146192c47745258c8e149425189a68a4b05dc34d85250c861bbc335863f0dfa19cc33d851b0b2a167c2518983013a3d12325c00911ce38ec18d8e028c8f128c4e44043824e010c171869b1356265c4ba893f063602741568e168087010c320c2e3136506660cc87a70cb91876322807c82ff0f4c74b404382fe184c0d380a30052186c1f884cf09a613cc24480428c370b8c74f452584be27144c089f9013a3cd212fc3d300fa028404f8976834f174c2e382bf034d049e093808502d6097c4af896512b208ec2928f6512de3c3c10681fd07be255c4838203004a186c16f809112a9186e1db89668a4b256411d896502d6021c042859d12ce146c1e98525041a0804483819f0c8114964b2896707a60214043859d0a36256400488e502d6149404a864b120d149611d8f3684bf049c042800904be23c4292861d1359149612f852504be0024478812700fe021430d80fb04be049c04280870b3a146c4ea899b13a6002447886471226192e014858a8c8f0f4c769816b0c8302542c3425f824e0214004825f11ee0b8c4d9861d8b0a080212fc25f1e42049c042861d1e1e083410085850012240447388e911be0f7c012809107423a0230ec17f0c3a00a46ba461d8ba6171c15f861302ca0b8c4cb890f127e25d415681470f25162e03f804484bf174c2e3825f13420afc4a482ad0fc5097e0938087010a166430985d30b8e0afc2c5820d03fa09b40b2861d04be0ab449c8905028e0bfc3b9461d826a1e4a2c5c5d30b8e0afc09381a705c601fc0048e2711d9069e3098611079a059417189b512ea265c487893f076e051c156878e82ff002417188ec824f00240938241040200340bf8d7511c905fe093824104020034004817f1aea23c20bfc17f024e090410081fd040608347878177034e161605385a0834f002447b800912020f7c2c2417f824e083430985d30b8e18442e883cd034e0fc41f7817f12d6258c4af896512b2259c48383b7057e24dc22d82ad087a21aa0bfc127034e0fbc1f8817f0941069e12081a70b3105fe0bf8127048207f4101820d1e1e23742c582af0106090430dc2010b430034022458b801223dc2c2c00911d623e447488df047600941db809505bf3c7c02a417f93be21dc4af412782fe049c16f852593a612962af861e85bf049c0bf82e31ec9097e153893c82ff049c7b285d30b8e0afc07d800911da26b44d98997127e26f405382ad07be05fc1ac8ec107da134c21b82ab12ea0244713890e82ff173c2e389b10a92262443a41278ba6171c15f8009048e097c4af88e5014e0c044ac8937055a171c2e8812712c6116c0bf896a84bf184c12f84a507de0b7c12383030a47029c04544a5824e0b8c250c9d3074b128c4ec4303801235c212fc247001223b44d980a704be0c061f7808a84bf049c74f41d793aa027c4bc41058012239c04f88f881f703ec11b8235133503ee25089ac80af27544e8837b13b500260eb8009020a015c127830f06220c4c15180fb04be3a3c18183e91309097e07d80570602002207dc00900ae075c127830f065203ec004805703ae093c18882a3061e0c4c7708985094a0c0c1f881f481f73a3c08240578012075c07d80570282004c1d8808907d20c3c188831305460c0a02bc05701f6368c1d240fb8012075c12f81410022399400480fb03ea12960828eb70abe3ae207dc00901f61492181c1d7028202ac09e8143020a0c0c778817d13050c0e49c8173129d097e07d810500e201dc004805703ae25644ae825f1c12092c1008203061e0c440cf8e1e84bf015c082807100ee00240eb87a512b6094c187831106260a8c6cd859f0a461662093c3f1055d041600481051e9e049c12f83018602188212fc009020a3d3c09381d7049e0c44151830f06263b8412f813d028212944c2814301560fac4f7823903e9097e0828da300ae0e92093c10503ae03ec093814100260ec404483d107d6254412f4127820a03ec6d1800900ae25644b1895d045e049c0fa83e30a4e3ab479b41059e9e0024082824f1dc20c0c2c281d7028202ac09e814300120c44151830f062607e44f7458580ae07e44ad4303801204140eb824f061e0c0c19484a583ae05040558011027a050c004824f130a3bb404183d11c5a01f42d0893886070024082824f00ae259449b810f03ae002418882a3061e0c4c02b895512ce0f4c03e863f0c861bf437786570c9a066c07e84d509b63b8a082c0090ba6171c082830311b60f6e15d8f2a8607025c02b8954820b00240eb85d30b8e0414115898e820b00240eb810502820044732830301f6002401e83db03ea04e41f183df0b16161475781f71b390f6e18183d1020a075c0a080ab027a050c00480fb04a616742cc830f06220c4c15189ef12420f6c70d8948860703ec004810504be092c129813903ea01f431f86fd0c5627cc2af8e471341097e0eb8141015604f40a18009061e0c4418982a31dda01f431f86430dfa1bbc32b864d032603dc49c410581f6002417e805712ba25944ac810507be1a7a082c0570012075c03e8ead0c861e944ad86ef04a619ac742831081f700240eb89a48013)))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc34346958dfa3d0a340c6950d011b5636b86d48d931b5c36446b78dae1ada32ac6d70ca91b2e37486dc8d5b1ba436c46a98dd21aa2351c6e90d45171638685c48d571c3436d46938d261b8a34fc6930d591a2e365868a8ccf1b2c33346898dbe1a2232ec6df0cb9199637f86648c1f1c2c307469b8e06183a34cc7090c1d171637685c4857f025c15f4691815e390233dc4b71b7d19c62f98dd080970e74025466f80123a82335c3371b1d19a600489008c9b002447e464b801223ea323c00911f1191600488f68c87002447a4641801223ca31fc00911dd18ee00488ec8c6f0024475461f801223a230dc00911cd162e00488e28b0b002447045258012237a252c00911c90f6e00488f0874b002447f430d8af6185a15fcea3007d0836374867083af15fc11141a78462027418d825c834b3bbc0c9417f8052378a093c6cb0d21015e1548e148097010c2e985c707b6010c1868df3048a0c440258ef5001a061402283028097010c1868245062205ac02b804b005237cc022404b808609141868311030a05ac043812712b225544b5895b1eca241c11a8e670b3a02440254127861a184c0b28043048a0c440c286130c220e8431d84a31306269c48d82a9028e0f343c740578012238c47582a9001223ac47682350abe015c480407d9c0a07dc719404380fa049c02185250b16010c2928613027a05040588ddb02d1049e2e985c705720c8c00488f111de238c18b84a4820702740bf84dd1c6218fa07dc0ad020603da03ec07d1dc2010c2e985c70c220c9415c8efb1db23b7c11380fb001a029402240fb80fa3b8400488f711da03ec2af890081f7049c15581a680fb010c0d289d3001223c429280a712f2266c4a185d30b8e0afc30985d1008201f41068241040200440a0813f030605a44ec83250246275c30484ed08aa0aa46ad84d910e501f600488f10a4a029c020810112f2250c0b7899b01f626b42af861f048e27540eb83d300fa190c377864d0cd60aa41d280f6834b010c0d28d750a4b00ac3098eda894300b46ba43a5815600140a081e3010e38fa0d2c00911d623dc47388e3047605c4156805712020f7c2af88ed1d9a3c3c106820311d2237c048802507420b7a02bc009048e23e408283d300fa190c377866b00ae078c0cf81a5040223b202bc2470012146c2ca859d0b660fbc47f852111e9010e0218ee100ae3d941d284a0894b0a9c3e944a192be25544ae831b064e09442e985c71ed22574770895b0c22255c11182050f5d0e9602b80431dc23d9409389630556259c1bd896c87470a543e742ab848614bc71a413987e2236202bc13913a6010c77089ad00ae129418a83f1074904e60218ee1027219020ccc3d307be27f209cc04300ae0c9c770813905c618442dd89ab137a25d44da831b0c9504e602180571dc20c541f8861a80af04e44e980431dc226b402b84a4827304e40218ee10c8104e6021805702720b8c77082430c2226d415589b1033216dc2c282e18a6607b2155c0a71dc20dc41554199814e090c192827882733b8429240578332010c12183f1024e16642d980570086090c0cc83f10b3216cc09382e31dc204e44da42ab9bca26ba12fc25f13020254484425f813e024448c41a98b423b7a0d3c00911f223d41bd88fe833312840218ee10c82010c770861a827326c41bd89ba824f0fbc31b4043824e010c4ae895512be0c6c19389590ba6171c15b82a510d1012e28d8f368087010c4cd8127137e08bc4e9897902da0274025861f1da201f431f86fd0ce60c7c13185a713a9012e4df897902da266c117831f094627644ea89bf12f2027412f863f0c861bf437786730d32012c1314093849a1672025c3d307e2167c2d585990b26276c042851b0a5a134c4e884371cdd010e09385d30b8e0c9c02189a1138625fc18d82bf05562522021c04b00fe021409383270086174c2e382bf012607f4100813912e625dc49c82ad062e21a209cc2030d3605dc323831b013a0e8c70140938ba6171c15f832702723a5418d82e11e4e157c15589968097049c19380430d3605dc004809311ee270c4fa897f06360274320819913e2069c0258669099e06a432e86df0c8a3acc03e466987a21a7a0d3c97f0c26245c0b2866e8333002447b897f02ee184c775807d0c7e04d437e87970cae39ec0b28193014639b2049c127064e010c0d386690cf6024c0cc831712e6174c2e382bf12720aae156886883331a6c18d8199135218442dd864b1345066604e831b02ee06641ef807d0c7e1bf432b82ab0d3e06a4267469f811207f41018e02855705dc04e83df0636002434f84d3086e0aac471469f801202240fe82031c79066604e831b02ee00244808199099e134c21b81a90cb61bbc3268953015e251a0d4c4d5014600a4736819a833302240d481fd040637f2049c69b0c9e022426784d309aa10dc0cc8973130e39444848093055624e20ccc1770636027434f890d028e066234fc1770332051c48e83df0556241233dc1270cf63ac4181467b864e184c0b2867b0946260a33dc31b0946246c337c1470f2d19a634d800911de26644bb89eb0946272475889110122193c04484d3086e0aac4a0464f8c2238dc0fe41a78086149475881a68c97169c4484525801224042af88ec8087010c12681fd0406049c34d81770a4a270c4bf831b013a) (ReplayFast.packedGroup 6 0x10242194e49949e29541b88a509c8f0dc451b4e2d86f638b2312c4f90a211066358841887ff18941ff4e458bb2173422d4e4386fe0e2c54b4e419c8234241cb8d0c9c830e341c78d329c7f0ddc1c183811a3d38f61c0837d070635224e9c5fb13a538ee5558373154138de086816f033538d602586449c672abc1dc8a1a9c63317c1be8c609c5f38bc1c983951a6538be69483971a5938b61ba8a9a9c5713e42894e278baa172422b4e218ab613e428b4c1982de304a580cb011832052c5884b0182a205145804959881212d44ac4e1f8afe01941e74a2382ea2732510ce1f144628240a38a209c3f387c507814b147d387e0a881451419386e2ba85109c2f100c6e44ac386fa0dec5614e158be6181a708c4030829381e0898a289c0b042c50f4b559452041c5114119823a04640878b549c0717d43034dfd8afa073c6fdc965053537e62be85189bef13e42a34df58806372426f86bb0d9937ce00681ea8b0f08bc2c34057821e015a6f3c1a11bc708f40ee4ddb805e011a6ecc00f002a358c2184dd18a661b9a6dfc083010216726cfc171063238aa6cec6570325366e6e781ea9b330c5c1314d9582f602b40838f549b1f02cc006828701d1361e1988039002d1cbe1aa80370a2d1c4e0b2891701620502363c6cb0d8d013e397804f0e2535ee2048d718bf6176a6b4c4b309dd356e17d8d5a92d3144c288803b12d1356e2b9804f07831a6435483c0983f17ec2284bd78512034c14f4b49806a01ba5a3c4910c112c5e2ec829a93eb03044fa4b1396262bcc1da8aec96270edc1dc8bf4961b0fec3764afd84ee0ca2529c48712c1281e2eb829a940b12bc240894894072dd40a38ace93fb17743d249fb8742129a4fcc405082d27d62018465082d1ae66dc84168d031a0435c49f38ab2182a4f0c6990c4e16b23d2c2ed0f49277e4f089df16f2052c58649e193c23052345c68b0c6527c615089ef89420ca24f5cc2718ae051c59c49e98c2a0592314c629082d279e0a8814516051ace359870693cb258c20a49e196d2054457e49df828a051c56b49dd82962c5a4edc249036607b24ecc2430dcd275601a806a93a71024216845508ae0fb426647a58ada07dc3d241b9837206ec2ed49d1845a3b5a4e7c33308120d5a4e6c0af1215272e1ee8694939330841dc8c1e838306840e049c587de0db24e1c211125926fe00989ab1ac603aa4dec3b7076a2b62088cae102222b22477c8ef169a0f7c5a349bb87260e245fb48ef87a623ba4dbc03701dd01467838050936b1b5430749b38496022a4d8c0ad015e2b2a05bc0b7028126be51e855f146926b601d8016935713fc4d4c5f90bb5269e135857f00ba08924d2c5170af615f403749a38112020c2d081ec9343169c131499f888e266e1f6836c92eb0f9c4ba499982de396c07e4997843e09ee052806a84eb09ec040827492b712e44ad4995848a0c424c7cf2b02c52636249860c931712bc27946d1896625ca22fc45f0da126261538bd6930f100c22f8416930b173414e4983895e185a4bfc4af085924de2fa893681e702c409d40ed81e6002c0764979839e0a6a4bbc5d50a2125d619b836892e715f430b496f8aea16fa4b6c6990c4e16ba4b5c035078625a6198835692cf156430649658bae145a4b1c6b70c1d25862f9860892bf1ac420a495d839e0a7a4adc06502d125661a7843292af17ec22d4955850a25124a9c4090861254628985cf0c2d159634c86cb0ac9253e2ea85130a2200ec1998356929310242174947869e145a4a2c5fb0571250e36784de928317ec2428454927f13f400b46b38d66105a49ec24b061d243627e890c8d571aac380413384ce04ca49dc5750c2d24e61368328926f1564303493584da0c9a499cedd0c0524c613685ba925f0a04173492d835a07ea495ce751ced24a61ef8694924f002c0ea49259b6a022a491c19311220142490c03500d1247e1d683b1066235e248ec09b011e026459846e1887a1b846ca80fe9237008c048891901f703ec4b88634923305440284917896605a248ac91514a6023c5894915812e024450c4913810602042cc4911816e04ea487c0a71bc9243627d80169213025401383bb00a9241e0538048920b004c05980b506de14d629a853b0bb524062be822691ff12dc30b433b86760ce42ed48fd89620f1a47dc33506ad23e625b816491ef091413948f58b92181a479c3ef06d123c6142829a861b12e418648ef87b22d22476c3d70d2923ae015804491d3091c13948e7848e16cc13b48e5811e3b22471c4b50c2d23862bb8d6a90ef061443b48df81d603cc059829a91bb15dc30b48db80760d5a448ce890cb11e963d282e48e0b0fc4382487784a6361a439c2a90d2221ae70c81e08dff1bfc4dc482f85521a423d3c4b5085d065626e81948f4b1a343804793865e1c3622383668e170cbc1ab47098d2a38ba382c2530b351c0e1f784cc8dff19b434482d48dfb0aa44dc8e190d211bde4b88690857f05b40a2801d057d0cd619a83330bb51bbe01f8e130d211bb630786d509bd0af60168040856b0ad42e682bc8dd300e46bd46e382de3912370c3dd1cd51b7e2a58d9e81f705bc07d46dd82de3daa36dc16f13191b660408e068daf0e4c6cc42978bc20a5a20cc5df0831106e2ef841a882f177c20b44158bbe105235fc6f70d7d1a6e382869a8d0f)) (q (ReplayFast.packedGroup 6 0x3fbe230875c94632fd4518837d17e13fb62f388c49dbb12cc30b48679dba219a7f5c5cd0c113fa6197836a9fcf17e42a24fe58bce24ca7f1c0831e4d3f8604184d29fbf124c3044fdd880a101c4554fdb896e10ba363c6c71ac93f662fb85db1d2313fc7484f519ea2005a7ebc34908653f562fb8e949fa71f9c16487d69f131f44428c2c50fc51eae7c4885085e30bc43d54f8b9f16219a7e8c5fb05753f3e2bb83ce9f9b1b042544fcb8142169c1198e869f9317bc4604e7985861d92030c0611cf13e967d288ce9f8f12fc21f4fc581b212442174fc38d8e15827e0c45508ae0fb42674fbf82c6059401880ee9f7b09446cd4f999f32144279fc56d1e7d3ed62ef860f0d6e24cc2e08fb49f77103c6b646eb8dd6137a7dccf591ab93ede1f483ac9173103c2ed48b5916a154c45c4fb59f5a105a7d9c3bd10b11d6e23084770eb53ec6233847d0ea53ebe07081d3053d3eb605e829c9f57181c30685f3092d1bae36a86ea9f530fe43fc4fa787f225b27d2c58311953e8e03580a506513e861f483aa9f3f13e428a4f9d8aea3c1a7cdc5750a313e6601d81d4877b10141d08473068a0fdc20a83bd0d521ad2254c40509513e5e006801506ad26a627c89a8900f153c4034f95868a227a7c9c34b0a2d3e4623b8f8288a3368c2284f8f88f622ca43fc47b10fd3e3620288b09f171f8416087f09f130b3c16287d28227044c50f4f838ec611cc3ab4f819f0611cc23d8f809f0f15443944f859a9231f426d8d5288d73e0c239847b0eae11ac4554f839f0a11d47c14f85915211b44584f8388c222fa7c0c46711553dfe2f485e510e93df625b80d9092210bc2e58b468ac713dc2c185628957137c36684aa9ef717a449947c1897e217a3d5c7c105e61eaa7bcc2411eef029413b4f758aa21f3267ec47f08da1d6a26bc4d719fa137462c44d789b2135c62a4d0198ae33ec26d8d0092870e844a14f73848207ea7b8c7010d8235927b7c4910c193db62b5856d1075212e2b685691095250e25f89431ab93dae168875085e30bc417b8834906f15ac2b68569106d21262b6856910913da62aa8d7e9ecf15543054f6581b205a27b1c1e71ec3151c2a28f5f87de0d9a7adc331075d3d6635f86c49eaf17944994d179a2e34ac1bb8ab69eab090c2dc4f518bf214042ed4f4f80620294033485190a22152499c5dd12653d361c8838b06fe341a7a4c48f13153d1e2ba84f90aa614427a2c5e511413d0e2fb85da9cdb15d47364eb99d7207ea19fc575067d24c62bc89309b9b12e46e64eb989fa3ae227ac4f50a211cee42a82d30e753d0620289e49e7f0bcc3074f3b81821cea77dcf191df50cfe1d683af07d624c419f4f37887a2b8a79ac58715a13cc67368f191b76167249fc5190a260d4c49f4f199e3216fa794cf290b7d3cbe2fc82ba9e5b122c2f9860a9c2b156470a49f38be627ca4f2c5df13c93c9e6db83289cdb15642db433f802a003c19f83311cd93c8e1ab85169e4300cc0344f1f859e1f9a78ac2cf10313c2e3b9877d059e1dba783c4f90aa6144a4b1c96308353c162fb85429df70fac2ce4ef184a616ea777c4a507b6186c29281a50b153b4604080831da13bb604183b09dd717dc2a4468f810e0ec2173c68f05cd250e36189429dc70b3c3f94edd91260b343b54edb881e005a769c5c70c2d06ee0dd81ad0a253b46100801507613b3636a84e69d930fac2cc46258aaa1892763c3fd13693b162aa8dba9d870b043f14ec1818e030c38c4ebf89b60ffa36fc4110bb51b5e36f86d69a632354463835b097e34c2366c6c10d9924be175892e916f160c45b4eb9835a145a4c3c0c7130d3ade1a98eb383a2145a757c5dd0bbe216a3c3c2e905de1e1a720c2d10e3d38fe040807f0402004409d485185922142389c4b30e251ae62f386b89b3308c46cc49a1814226824e9c48513a51b860be86e0920b0fbc482415785de055a716c3831c59246671f8e408383007c0e042bf8046246208ac115057d395e0c1813a9c3f008c72b4d8d8972387a36cc0a50db100260048d8c9d5b04fc009813d010e0ec40c080429d17060c7454e818a563a0265bccbb196e0ddc53e479387da1e4a755c24303e13a9e0d581ee9d4b0aa474f4ea38bb20aea750c02d1e15069e10281a69d3f06840ed4c1d87e22c160c284ce944b00dc07846b98806289423186b8944b118c201844093bb2c144ee8c1c943f046451c8107144917ae257842e823717ac2f388d482270464089811b143d3a762fd85f906d53a661be8e589c5f17e427c85428dbf38bc36f4e3d814e09e236bce2f15721b5c55f4e2f9c7a38ba028c01b00a1386670c80fc834b042c05781470122069274bc09507b20b7a74ac5db066a3a4628080169d1b14b44794db3836636ca028c08f00a200fa745c0b902813a1608e8097007d06960b78319034a3d522cac3e9099d164e2c980890b293a062e485cf0baa373c12181ec9cff00d4033446b88ca11ac23888b09cf7003c1b34de38a4e378a73cc4b902d139d625a84329ce70dc455b495f880a257a2c3c1a10b0d26d64da84e69ce305bc04e890a9cdb075428b4e6b82a2248e04889229ccf104c2ed4b0582a205145824e5b82fa10f407c4e4b893a12dc7254e599cb20e241c78d2c9cb3341c1ca8d0c9caf054404880529cab12dc4a44e538a2239462ea84329c97) (ReplayFast.packedGroup 6 0x54791415f8aea16da08ac26d0451024e2ba8093022a06640af8edd0ba63b546b48d73093613242638f26833315d425b80e50c2e17442e984331f5e0a7c286834f039e40c4035415f822a024c758815f0396073c01985750332185c2e981ff1daa18ec24f864b03ee1cc20ccc4b900d601fc7f1415f822a057c2ba86170ba60a6a0afc15f0541057641f8479107504560498575022a12dc30b85cf02ba251c19f80930aea12dc30b80430b9e145c01a8947171105760498575022a12dc30b8eb1064a1b6478e863b0066167c30d89390652075403580150356414c1d986371c6a129411a83b1001205b4323810507a23afa08ac09306263ac40cc84b30972057c0ae893906520294035800d03fe29fc81b8f8f139a213408a49cd9eda206c347896b9f662172347c2d10e5906662ba868f1e0e024c758859f0c2e173c28b8513006a25ac02186450db2273426a8939065201ac70482690b6638d43238105076618ec334819903da08e48298e8f07fd27364b580430b8e174475889cd0c963e041948e351d560c247e049cd92d619140218495093e40bc21b81011c3a186c49c8329094a38242d9816d020a18ec33481990b1608e44e6468f812600cc34784b912723e8a347c03301263ac42ba86170d1e24e419481d5002a06ac6b48d8b1c691a3e04985750c2e00cc347833f00862e2636c893900d51a3e04985750c2e00cc758806503aa004400a81ab20a61a3c0968fbe8d1f174c24a8fd1064a0ca4711868f1c6929fe092849e822b309453f8c41022a2e22829c0150022050470e8087067b0ec40214159867a0eaa049c09302b212dc7fd80e520a310cc827c5d905393eee3eb90231f7505660498f471d6215d40ac8edd0c8e190482783850c95413e32086471ad2267c826c3710c85412e25984f29fc301fc7f04eaf8bc23aba823c0d7025505660ac80930aea3fec6fd80331dd941060f6824f05713ff67e889451eaf093c0f64ee7893e192a6b8c2530b39222e1f683688db731f455f8ce518161b6c656484d83ee213243fc43d144521e617f8878906b11742298f808faf0a146b84159802a41040078575012613ec28b81d50a223d1c75881ff106a3e04207904702b20c2c6e582850bf61cc42ed81f70c75056643f81590fae222c7fe47d7859211d43eb41599f023ac41428dc70bf605642ed863b07b60b8c2524835802a003c0ea8835208d222e76a85d31ad520d62a588352086222c1428ee7099520d641a8893111e15b41768f56911712e48218dcb093e0f1c4ba833d183e222c824c2d30e59411e0359045814a4072821c82719ab0b243f14a89951233541bb8cd8a083024c6fe8ffaa07f0dd4553503d882202ea81dc1cf1ff5222e265888aa0730ef43ff503782be04ba788c81907ee1ffa049c57501263c1c2a98f110aea40da776cd6d1fe63bb281bc21b0b7d40d62fc9033a02e176a788c5bf1e323c42818c0a50b7d40be24f80c9024940b61978ff2a0571f8c17f87f2a0530a043d24cfd88f633f2780cf010fd13c7e78f87c4a04f3344644820519654096040807f061d3bb6067829c81273ac404980351dda029403583c304e6090c71a88e0a04717ec36f4a07940e144a810c5130bae13ec27e829f203f033c00b4eed8126407c19883c31dda27527f9c2870512005a420c8411fe5407e2ba901f097240842dd4ee78bf6251415d81851dcd405e1459016a043375c30b501f812615d44ea901d9b7e16ea398c7311f05210642284bf10813fce42288411076211c1fb8ff28127024c10d850d12dd406e24a9019865e1b5a80bc28d002d405612881ec9baf375c0214f9182b204ba049c0651eb6024a780c2cf0f8d024e01a8f0101260d3439d80e52021099e325861681273c0401a806501263ac42ba8357002a3e442dd826703da403671a86169f23057c150873a9f073e447c1847d11613c062ba900d0446405425b80d90c2e010c7808162a02b15d4806822304ce00d40328eb106ae00540f68e350c2e3ac4809c15f024940465eb829f050e005a807c3a1113d4036109803500ca024c78ac5750b7511c678a87c8877b15ac1de40938aea024c11185b30a26173c27d8470812715d412680930402021c1f58015127a010c238c8ff06ad11962388464a01717ec208828d0bb5402625b8d63002e03442175005a00a401e2a787eca00b0b3c2a787ca9f1f4014698c4751f1d222e69888d090cf035c15048558bb20ada39dc8550e76219a42ac74711260b4442a473b859e1cea441c957092921fe43f888308e6222a43fc47510fd401645e847311a1313618b83191899400e39682cd0fa13ec62398fb0a00312fc3af4fff80720d5c077828506693ff63f887e1058e1caa434c86905961cb2434c86905a61cfa7fdc8271dc73b8c3e840b3816602d42ed4ff9859e15443f74ff7901611844084ec38fa23b0c3f94ff5816205923e0c7c10f913c5678a87ea9fe70d6c695447987ee11e27f7c30f05693e2e04580590e2522ae264845a90fb17944614743848e09e23a0c7ab1f1511e61a284731a2911de23c847708c21d7a23cc8ad08de1d62232c465110511c6238846308e211e43a1447190fa11c43a04887915611dc7f747459fe6360a232c88708ca1d127f9c91f074e362a398c47508fe1cc23a9c47508fe1d4a7f8c5f70a8922ae455846f0ead))) (q (q (ReplayFast.packedGroup 6 0xdc45504fc3870e34a27a1c4930916132a0abc18f02ad39662048f42982316647174b718806118c20b49dd93ba2dc2253c3a10ad63f0c2534b778b9a175c2a14b638a960e0c72c4a0394062d8a5bacb071822052c5ba4b0182962c2253bcb0116ed26be4d78a2c94d729ac2af8a76927f15ec49f50c78af61442862c0cd090a04aa728c4b5069e39444a34eb38afa0d5475950c3844e43060528068a17f13f40e48946a17b0bec34d50bb8c2a16da73ec2131cf91e7e26d817303351e2e75884a1044916e63cf80c30f1516462c885b8a00340043b24e01814238026cdc5491b360ac42ed50b983d606d414d50b7888e19aa6cdc24f1b35322e0598016841f0bb41074a6594ca0e0464550b5850e0a6a859c57d039e38aa858c57d0a2542be25a834f0859408e8118016a15b026404e80a114a942ae0ba816d145142a620490a78bf6115a6d8c5e7097e36c2852c4b30275428e30a8224814712dc83b40298052028a850c33d0662010a4a0c4091281427e50284af090200e421649fb880e27ea693c3f114711cde2ef85e10e6d32962bd8518993f12dc2194afb82a2051457d41e18476078242ac5cb10a92e0612781ea961f2c3c64f851d19492c3e290851f1a4d2bfe57f814b028a2c3a57fcaff02a2305a5bbcb7715b52d965b28ad096e32b845b88147170142765b5814716f52dde5be814716d92d965b2814716ed387e04881511c3e2246448819c9473094c2cc46778cba19da08fc10b023a047c51c509b830a134a84cc1b30a5e07b25dac1711769425e75684a49c0b045c08c8e04a12b00ec1a68016a1270f641f18b409c0308cc70089a0851f0054009828ea123029c194428f851e0cd24e3c16f138d423e0b7810b138f271c07b508d845a098a680c02d03aa22362be8510832b027c0ca44d789ae34023d1c1b3049207aa3cbc3e7066e0dba0c8c285006e0a720c5c18b111a1d1c0c68796831706443d1818b0ec906460c8818f0e31422e74089d90a2d42261f283d909bd421e25f84e0a10b420480b8fd08d7b079c0ea44198d7a0d0c20c50839fe6005c065829ca10313fc1b185469d7f0a1475f8ffca0ff03946e3507d8bb2173422a507b860e0c8a83cc4b5079d41de6b1842ca0eb0c2419044519b161142839c03b108141c61ee83d707ca350a837c5690ad61ff2836c533099903ee07d8e1e8d431ac435048e38aee238a835c3771a3141a6063841a9883175c62046298c52180a833c57d1ca2145a830c3ad0aee247a7e2c53f2029268611989a09f4717cc8304eb7896e3f124f6c57f1d6d251e2bd8946857f024415f49bf8afa3e8a336c5f51fbd0f2e4f681f51b46010a0fcc015137d01f60fc807c87930f2c30a83c8800719b4318803f00060772832c26b04ca022a831c0391b5603aa830c4870c15417e0e78228a0bb00e41ab45eb891e17aa82dc48f09d93ca679485b6a0b308a411382650401415e39082d10f89415604280870b3140fe48c8a9d207e2afa821c45711161152811d01720453c161b2858f1e09028e051806aa07313ec1a68510989b3134668831f18ad40de1978510a063146428984fb06ad40be6b88326a053175c2e482b89fc706141874fd58bf2151a7c1cf8304493ed62fc8d6320653ece20681409f4713f40e485129f33213430b41bb837608027c1c59104013c8e0b48165016226da78ec03901dd224e146814090f321e44494f1b810e0eb4021419989fa0662784c40f06813c1e12685ba917317ec45c487d819202ea08dc11b10f93bb6023864a984b17e40f382ba8127024c41348e983a63bb2049c09305a63094474409381261fca77cc48909e53afe0d58fd0990f253c642c36308ad2cce14289aa841f07dc1074b2b88123f52422c63f108a149258fc34d081610ca36fc5f70dbd06662ba81988417082c6588b330412321a105cb1f040a082c5954b1f963e081c6424e8f8a9e20820fec24103f935ce77c8164822b022408a4d31850a3eea612cc25208532d62ba85810b7530966e5872c94ff00ec28849cd810a3c2247bd02511ed23a60498ffa905736fc4744115810609ca049c093022a12cc41541158126045425b882a908b38243de82070c7504560498115105506b60d681fe905705940b48ebb064906be2eb81af1f31045649c8f8f0229057619484a10259045625c8613022a024c4158845064a0ca413489cd053229fc36c81cb093e15d40ae894f135207b461285111883172415d4c2583a6011c24f8b89a0320d5a0aecf6d0a96143440d815d05da3ed44064a7f812620ac08a81d3108a011c25c849f1dda1b6427d85751eda206c53f854b0aa614347bf896b02b929fe80c8510939b05846e38ece908b3b5406b8289139920ae25c81151d5e249c53f89b701aa075478d8015075e0d5c19282fd105622cc422900f1f2a07dc65a4a7f822a249c04989cd82c205040c08324924f00444934115812615d408a86170b9e145c426c16502d2414c0588ebb0072010c420c331002d20d66988f828d1f1a3c3e84115897215d404981151e0e21346fd829b11e20a841928329140e140c2ec85cd01c209a42a58f2306220cbc0c2845b106a3db436c88411efe25ae1768932917b0ebc27d83310a2d213625c85750126045419282fd1d5e206c415cf6d12d640a43de473185da0bac41546d9917a40e44684199801a) (ReplayFast.packedGroup 6 0x5ac1548e4e800b2b7c2cb843915b60444568808707260e241ca8ae115b22b942668f170f26146c296843715c62b9c56481a71cc208f40028a2315ae060456547b58632271a2d0c11115a22b7c2cb823b08722b6c00284371cf5165e04f8acc88732b7c867830586fa28220d3c3e115b60f941ee8ae715ba0cdc746413983720802093c3d715bd044656481a715ce049c2cb8110824f049c09c8adb040a0c1209ccae51be60a8c56681a715ce2b240b587b5220a2b5404e82330b4a042c09c831f01fa098c3118650860b049c6f982a3159a069c5738ac907c60c148828ad5013a08cc09c8998860b01fc2d04127824e433c56d4127810a1ed41704111959205ac0428a091cc22b3404b812715c204444c88d930c6200fc1cb8381003e2b9456d8dd1159d069e0d38e128493043c5044205a1d22b220d3c07f001a01145668a0915920424093830515c1049e5048097021209245738e13035606cc5678ad3003e00fc315863312e2188c1028ad7024e069c79b420582d6060410289b101f109265048109012e05ac37185970492000400f8e4f159e08cc11c8ad51e1e2b4a124ce6102d6025c2cb86ef1bfe2b2c11f818115ad04465048437010a2b84088843908762b8c56d8183216e3d2c5658acd15ca2b9c04b8dd10b2e1bbc00f8ace827310dc03f8e7b15b610f4571818515ae04e41244e7b810e01fc73d80449be701fc0428df2a19f01fc6f28ad906e22b7a709c08503da14bc7e28e1315b542de0c28ac9024e2b32709cae522122b9403f8de521d50c16504816b03562b3c00f830515ae06040c28acd159226c45718097087200fc70980f8860b2b340d98ad305fa28240d58acf003e025c01f86330c46069c56a830515ca049c5644f3795ca0c1456a4e61823a2b32371c3e307ca0f7c56d8ae3216e2b722cbc2a300fe02140f587a303562b4c56782390b2e1b8c2d08a088b2f0a9c56b4305810e02142d9852f0b2d049e56b82a7024e2b9c504809702d60c14567801f0dde00fc565862b030625c457190cf086e10f47a58ada860b049c5738a09221e0e0c56d412794123cdc56b82a715ae025c0b58e61024e0c12887c1ab1f89443610882769e6f021c042854b141201cc11c823f04662b4c56b8ad5036606040c28acd15922b2c4d88ae302123c3c567801f007e1bbc31582a312e207cc36e8e5b086e2b6c29c8f170a293a2e1ca8ade8dc7061456686e315c50dbe0228a08840b06cc56981ab159e0dbc29f82051e6e2b6a1b7c1b315a610dc00a836f15b610f457188771d1602a21b7c3ef06dd442e11c8ae7045a2b541028e8aa2130e0c5045105814e090c0f68045005a00bc7cf479f813604743cf50f784a20fbc2cb50df921e43da09ccadf159a05bc08583d5013e437c56882a70632441409c8e4d046e441e7708ad282732b340b780fd01ee10f44d88ae30c3a060c118823f15aa2b9c0538138a20b2b3404f810b02de364c32e80fd01ee064c21e80ab1362050c72b8ae2a1bf0a9c0d0823b1c16076a435c2a71591092672f8ace83c721ac07e40a195ce0f64050851b045610dc564800515a2092486f8ad2800b05ec1568e771d363aa400281e2a2072b9c86ec3e307be437456d4e8787262822102c53f15b614bc572808d010601fc0408e3f1412148c56f8acd15aa0f542d5822d040a43847434e3f8a7e38fa880c1a3046a0772745c08d014e28245668e8b15a243fe040910115b643fc0f65101814e295e52b8a08a1ff005404183689d1705bc11a80569c7f2b6c297838315c9040e745818507da26cc046890302062b540538a091c7e43f602b8ad09c7f1e8c4ed85f9056214e42ed410387da06144d981031da22b72081c3ed030a26cc125810315c2111c1b380150401040e0868103028638fa87dc53313460da211bc2371ced43e678b8f3987122b624d6c33513593cd61e9809f06e20de487a8ad915c22b8c4878ad52132438434a86570ce63cd487983fd1e713cd61e98eb5159e3cd487c8ada9e6b267c28d85331e6943e66ed90f786e22b6287ac37b15ca0dc456c890f15aa4264566809f07aa05cc34a90f4a13308ac116822f04662b4c568909915cd43d656684db02e60dc456c890f15aa00bc04f8657008e43ce08090f1863e066a3dac1ab159e1684226c903001a00540db81b521e206cc0df8083014e2b5411081b315a608145708adf159a137400a890306ce113427887b4a1e3112c1b390ef8106011279bc8771e6d43b64838ad49be737cc02250eb86ea2b62874c10b1599439e1ea8adea1cb027456650e3959a43860b78ac8a1bf157c86ecda315b9436e57190d982e62b324c9cac90222264a86bc7a315a5381e131831f1599295e1be8ade911f15f4710405980b205a243ac875153a0df468a487586e20ddc55a47478536371c01b80ea889f223c17f88748897112c22285da889b11342278dce8e7f1cfc17f87468243048452b810f178904860908e068eb31e343ac50d5a02e2512869c5fb08a92e9608e810f17792e6e4de8b9a8773434c5d283b915bd434e1dd83b515b9434610589dd189a1e02867c10901f93d2e1f78f4aa19b003c1b450cb815a393a79dc03901e13b063f682cf0f953816063870e910b276c4ec82268dc70f94371478d9d823cec3c6486f90de0bfc4424b5590e20bfc4444119823238145aa50c986fa)) (q (ReplayFast.packedGroup 6 0x67c0eecadb02060c120cfc2430206282417f8ade8223373c0f640f981f2040e56f81e1033e040c572811115ce2b7c1f7824906d1067e0818ae502222b9c0f18ad515be000c28d853f15a208bc0ef86751d5207740cf81a1159e00b400b8249865e0e1c56c41df82222b9c0f18ad502062b9429f8ad1045e2b7c2d581de8223040c57281110a36147c28e8ad115b6092456786e7010207c2124c10315ca044428e8adb0a3e2b4428d8249010211340f6424982062b94088851b0a3a2b6c28f8ad103e301144d190cc82232b7c08881e195b6040c21c41118b0204440818ae515be168c0f08ad5159a0fb45718adf09b6040c0f8881d102a42ec27741f18106040c2508de51f3d078608883e715ba2b341f68ae302e62b7c26d810315ca168c2cb83d1010608cc1ff8de513790446002811115a2078456a80a711b107865668adf21c20f6418f8e008223438c0818ae50222078456a90e50b4a077c00186750ce63aa449481dd1bce2b740cf8acf066e00b400b41e1800a029c4ce852315a6091456b8003000a0b8c07b41dfa1ca381a081cadf0b2e2b34564816f03c22b5484c810315ce07c456d852d1d1a25d400781df15ba011c57189cb09b6195c87941f1959a2b2408581f115be165c1ea8ac9159a05bc0f08ad521321a5432b843d15c610dc0818ae71e6a2b741f5800506e22b646ed90f309aa13420f8cacd15922b7c2cb81e115aa42641ea816f125639c44cc8371000e0a8c56c835d1bca146c04081f10491040e081858715b5040e56f81e115aa2b34564816f02160c7c0818ae309b6168432f8623134107865668adf0b2e2b240b780a703c22b9c1ec84a1008a2b3c007858715b643ec56882a9047a382c74f45878b0e2b7a0f0cadf159a00140f181e115b63cd456e45a1a1ca43c20f0c3eb03c1161e1ac90df15aa2b6c566823307aa165c2c38623159205bc76b4587959a0c7c4d042ff85fe14e61ca8ae485ff06d41704205933e1ed20dbcac902f6264a086c10d06ee2b6a086c24305c22b9488280f99d16282207bc1411595000e0018adb21ce14e4564823b159203dc56882a9021a2b2207bcacd01ee03e457181b704862b548728ac9049e2b5c0bd8e771c9a0224055800b000a278c48586dd0202011c50440f795be03dc56580b900062b6c009800b0022240c0f581ed206a14ac21c40f9959a14e4564817d00062b6c21e81b70156042c48540f780062b6c87380f715ae187400285a101f22b54872820481f30bfc57380f915a22b240ba81b7000a091c29c85870a46015c504458785fe2b9c00185868c3b0bfc5738253049a2b5c1718ad285ff14e456480f915a20aa40018adb07c62b240ba81b701f22b4429389c081f304c40018adb0022001407c824f0a7207ac151828d0176104410283d107c2022c7f08ae2840b2b240ba810d836e02ac8748e4e81f32b5c07bc00315b6439c29c8ac902ea06dc055861d1b2621ac07b4003821a2b2412480030f3e04341518ac9002214fc2998edf0f4607ac5738ae515aa2b4c12785a521ca2b5c0bd89d105fe188c8464003840a000c504810300eb2b7c1eb8ae280072b24087807500f20f443cf851b159206dc055801306ce10dc07c8d9300062b4429f853315ce2b9437186508f3f004c1b4810d05462b24008808903e609261548ad0821b04341f68ae315920f440be8adf0b2e02ac0db8e4f0202020c00580410491043656f801306ce2b243cf8ae3088e2b847438103021a2b324c8cae3088e1ed61c98ae08f3f165c0098367086e2b240db80ab02fa0f5c74d470d80160112328c39715c1168615183108a73165c56f436f8a7215042ed40f7a1d203da0dbc1b706de2b9c11c910686df0dbc1f7858787e22b7c56d8ae306fa43d4504443986f62b921b7c1b704560044002820115a608b456a8523141238fc0f641b795a208d4569822b1cd106d621c8903036a06dc2258ae1002a00341b4808307260dba21cc01506d508ee0b78acc846f05ec3178597046e2b4c3158695047608c45688ad5087228244ed853f07e910e60d989db0a5e44121fac37d15b50af60bd85970002007c07b8acf1c9a27641be8adb0a7e2b9c1ec823f1ced078e1f7800503c3091c29141a78626165c56681731c521e7a081c103034e2b940efc00f1aea2b5419b8add065e2b6456f83d303be0e1457041dfa1322b3404e899f21c214b457385a71e79069e081832f15b20e1c56f410387da222c1b3844715c2040c568853315ca0e4456f4111800a08ac11981108207069c56f83ed159a0014081822b045e04462918ad48207222c28d83ed06ce10dc564816f02222b5c2cb8f3314462b4c0818aca834f2b341f68367159205bc21b888b0a3601ec15481e282230ab470c81e0800b05ac0888ad115be165c56681a715c606140c18ac915ae26c411d82ad000a393c1fa87b4800b069c5718ac9000a2824566843915b6021c03f8101021a0104570800f0e19069e0028a0915be165c21c8adb02222b440b5808700fe0f5c0d38101057a0104567800f06d2146c2c390ec834f2b2456f83d7000a2824566859708722b6c0888ad1010e069c0c08ad704760ab42d0851b06da10dc4cc41a782222b440028a09034e08bc56a84a1159e0684565843915b60aa441786511c1e077c28d897509462b720d3c9b115be0f5c2cb811115a2) (ReplayFast.packedGroup 6 0x15e675f88f08acb01e42a2456383ee24ba29ec5b10c2d14e623384bf0dd913d617682e90f0108161f4820489cb177c4b144cd95360edc54c44c196262fca255c33b06cd1136006801101d510e60088015127e3e5a1fac3b10791082661a8b09041230da0b3c0370066059a086c1f702190f9e05a8eda877f0a145998f50833f24340e78108831b073c8084155806201a2026c04d104e12d40268155077e15ac3bf8427095e117424884830ebe23040c683f707ce371c0cf885e87cf1d7c43883e70586217a1f3c2a11d6a04621dfc8a70906226a0aac4b502aa20020cfc5e105f226d20aac45d095e1dfc0aa804d033e0efc25f881a87af0cec1b543bf880e27ec36286c30d7e1b3c6e488cb07ee0634272419f88ba067c1df849111aa0e8425f84071f7237221dfc43720021d9c20389fb1eb237220aac04d084a12bc30a845d02aa067c1fb8942833f2344248876482ab10dc0808625093901363bf804d096a0e8430a84af084e109480781550ea20b2c16883bf10d9055622e84850996226c2f384bf080e05546d886030de61bc437d86c30d761b54781843f210e05141b88b9c809b1dfc2128427096a12bc30a845d009a227c0cf85691eda22940a78f4702aa21647a286030de61b0c6ae889b090a3daa0cfc425084e11740cf43bf9b8e21620cfc4b50bba18540aa819f0c1e24cc36485c1026a12b20cfc4b505f20bec42c814f107505562a5854f0a2213e4450404d809a12bc40d414f839e067a026c4250c2a11741fb814f0a9613d41fb814f0a9e15442b585dd009a0efc35482ef0d3101362b5804d05de26d434c85650312051c36584ab0ac2130411c858d0d2619220a7c56b0bba0f5c1df814f0b82180c49986fb02aa3b320a7c56b029e26d40a38f70829f05540a784e70d9a35921ebc56b0bba1a9c35286a90dea1b0436986990c06139c0a485c11ac9067e30a819f12ca0a7a1e9c5c71aed0f0e4868514860b15dc6b343018af209b42df42ff9fe60a7a15ec5150bae0a7a131c3511ce906460c888f0849b103c642423f89fe0d8c2a1423b850a3f4211bc28509f23eec7ce422f8afe08a2102c3310761078e009800f01d1077e25f88c483bb07745e3810f14b1077608e810b147506de2e585d9057106d643a8389154d048669381f4823f047c09041b3881242ba0d3c4851291067e1a6835508564042086c5690ac504262be8516820703244ad40f783ee332a054c18509a102860e680e7053d01e62eb85c9056d01d61e18f5a80af027c476400584863b640d589d904ee3d1c01d8dc703a9000e00182a300f22b44564805700ea028476c8acf2216435a001c10300ea02a403c8ad100ae2b2403a81031412000c48190ff01ee2b5c0028ad3221608e45678ae71db206ac29e82b10219001607b8ad700f22b44564810314122b340848075011a000c00281b302822b2c377801f159e08446d340f780ea2b7c03c8ad11592040c5048acd0212015c03d808d047e0af45738237007d01e6001800501ee2b24154807515be040c5048acd021202343778021003e2b64567850d0a71015e02b8079159201d4046810314122b7c87e90e715b6040c50483d707b22b8c573853f0409043607c810d15b1015e56481031412043c564823b00ae2b445648075011a040c5048dff0002007c7278acf0546067a02bcac900ea02340818a09159a05bc02b419f835601d4093c08103d503e60d589ac814301d408180a880eb069c56d807501420fb486d40a181422b7c0d38adb020643e450440a180ea2b7c0d38adb02062824564817d132101d656f810314123ce40d38adb065e01d45698adf034e2b6c07c8005024e0da44d9808b06ce2b5c12680a0824f03e4872819f15a208bc0d38adb07ce2b741f68ae3139619cc56f83ef15ce169c131831300ea2b4c0028127127a2b5a093c0f9033e2b4411790e5034e2b6c1f38add07da2b8c4e5867315be0fbc57385a71b3101d656f8075034e2b6c07c819f15a208bc0818a0921ca3ccc28d838915b20cbc4ba88f315ba157c5734075a206049c57180f9033e2b4411790e50206282403a81b710ee2b5a03ac075034e2b6c3c981e2833f040c5048adf07ea2b7c0cf8089020628240da906d1e7106d656f81030a7228220cfcadf0206282429c81dd01f2040c5048533040a2b8c1eb819f15ce06d411981f30546436430c8ac8833f001418040f98206282456a80f915ca077c56f819f15a2090c29982fe833f067c5678adf01f22b940818a090a1a3ce20cfcadf15aa077c0cf8005060a18ac6d291011bce2b4c57383ef13390c160818a090b2e3984765427384824432124c55313b1077e56d81a78206295a0cfcadf01f22b940d381df15ce067c568852715b6146c4ba8add07be08f40818a09000a165c1248241133a09cc1f6821115c62b3c00f90d91cc237fa124c0f915ca069c0ef8ae7033e2b442938adb0a3625d456e855f15a5077e2d98742834f067c56880f915ca077c2d9826915ce2b7c11e852715b6001486e81031412022c1f681a715c5077e0cf8ad10a3603e457281df11ce09dc57380890a4e2b6c26681e395b22b7c08183891411077e0cf8ad104ca146c0ef8adb0a4e164c57341e18cce18ca0efc51b033e2b4456f800512ea022c1f681df07de2b9a0efcae315ba0f4c0818a09047a069a0cfcadf0a36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc07e8ce3172208661f190ca81fb3ad408081ab005a049c1518045011a020c03f8eb104320f8c07e8203040e36cc664421982de266434a8e4f086e10f432b80ad04322ea2130c1010246337c4fb8d4b18e602cc1f1831f02de1a5473189990cae30b421e81931366351a0b8c1ab005a049c75a84a1008a023404086e700ee05640b883d51c5e14ac2fc81010546020c03f837104c2048c196897b16f602b4727817b02fa31446328d9b08863f82196c3d502de266434a8e4f086e10f432b80ad04322e72130c3d502020a8c4f18c6302de266434a843d0cae347410cc4d109aa0c7c364417182e2048c1b88cd682e3040415183d506e2311c5c6816f21950566016804501021b9c0d581271c5e128410c815917ca14341b88be082b300b402280810dce06ac0938e2f043214340ac8c0706e22fe20acc02d008a02043738eb50356049c7178077043205c4091850b0aaa143429585f9020202340418eb107c609844a58bc315e62d740a8831f1b3e2fb41588d9b1172358c24a84d51af2387c0ac84c084c308641f1802d008a02043738eb50356049c717807702e2048c2868101011a3ac41308371177a2bb45f5892f16b109860168dea82e300b402280810dce14ac0d581270bf2023475a894d181a300c5e283e30b4e04a446a831f02e20ac419a837117ed05c64da8bef03aa05c41018678843312845f18eb10432080c6d98aef040e2f7210cc077005a01140468eb51d622ff45ff8bbf15de2fec09185a716b60afc18f82610c7901ee66d8c49165e048c4cf4077894201dc52c8db3043201ea195cd631f0208ce7f084f080ef00b40d5804501021b9c09380771d4208b66f489b481fb352c63c8b4d0246246c5d5407b9d6226c203bcee1040600b475a81ab024e0a8c2508eb100ee01ec07e8239046630fc5928cb11236048c5c240fd81fa08b46668b2d1886048c48d8b8a81fb339c59b8c4f0246246c5ca407b894201ea03bc02d008a020437381ab024e146c75a81010106128403b807b80f62f7c1168be880f7128411c823317b501de03d8077054610ec07e86531e4a0d74195832d06f20ec46a182391985296652c8cdd047232ba52cc22d0466330252bc16f02f63152513ca2306f234841dd8b509447343c1dd8b4494130b243d649fb863e423a4f9c027028e248a4f1c5fb08ae389c2e885d91171274669485a719b5272e6b18432917322e481143cb9bbe0f2a4e0c7d90fd20b2440849bd91aa04a24dac5f9050a0ae24d9c1431cad26c6770822493471dc43be82c90ee5268627c8d0089832c4c2608af1077630024cfc91b171d26762d5899390461fbc1678d5e93230de466e496392c610ec18d8cd892cb06dc328496397da10ec679425990461eec12c87f092872f9448d8b30927b02bc4e3492f82a2367a090c121008524ae2118d84894f13dc2c184a69253289479d8516921717d45a34903878a24820b6c90302da05d45db490398322eca47ed0ab147e05bc513417782ee05d40b7817b182905de47e816d02ee2eea47ecbb5176123b66d98e09056d07c687d8533002a07c404081ec91cf060448848d79a4632e42af8d128cef19dc6c04127824e011246ac02b191516966a585a519bd22ae70e8160915312c42df83cd014a229e1e68e7f078d1386203813509c11a862308dad0d420e6244ac28d0175221e1fd85ae834f10240d384850eaa2114197842c90ff15ac44a487b8992434a43acb6916ce0c6c5b04871861e091477847a184a60c3a3acc78d017f1d643d080bf10b91ce6009800f01e119de4458e26849f06dc12786c484bb405c39c409d82e2027412e86770335068e0d181a1192921b66d58f3a8e7317ec70690d4846333ec1188cde8b7310244bf40c18e7216e406080bf10b51ce63ab8717018e1ce2429c5df0bc2214a435c5df0bc21f1242fc56911291f963f282cf0f85215e42b88a3059e21ea340c681052d04e62e685d30bb204e2422c0cd01ba005a026c4b7009920ee1bd90c8841f15b410746a7895e1a9a1e9c4b107a520561098f78847f17dc11f47b58a7e43da0d4c0a703511e7e0918e5c8f0312d47eb47659c7221123adc57711f91d5624290a88ea717dc840411b8bfa046a3a8c409213d1d0e2e385cf0b26151c1f78da31472010a37dc14101623ab43098013067a05a4122839e8de336ac7ff43e187c221fa371c28d05751b761ec8fca8dab17ec45546258c4a221a366c0371b211b260b7810b03351b1e25884f28d8b172c75141b5836a21d41c0837906e62a6a0dac1b50d8a0e341c28aa48d8b341c1c98a96836b06d468443d78b92175c2e783d68d8707b44ec84fd0a251b064b78f29010e2652359c4f91bee150c12886a4837b079c0de46a98bbe1aca353c48d085d1a961f885988d2713e44a34487890e27ca33acdb9088119ce2fe80928ccf12bc82d465f896213ba0dac1b51a5118ae2aa8e0283b323542c188d6800f023c00d803f0c5625c46ee817d07c2396c21e8dff000e03f40ec835c8ca317dc22b4649a106036c6e346338ae642f2312c46d0ea5188e7d8875b0eaa11bc454461d924e2892077c039085236ac07746198ab2165a2d0c28105d60a5a088c2b90576093c08845978aea144a2c6c24f03e5161e7f5829a8ac3123430644e187421b1c2b04029805204920a9c6c90d86183c367815309c1) (ReplayFast.packedGroup 6 0x1b32093c4fd0356144a056c0ad140503f607e814b028e2dfa07ec003028a2c5207dc2950f8102be2d185ab19cd02b65ba8151028a2be204ecc0f18fe2d4c48d8bae80f71884021407787b20f941ef8d3e80a70cbc0f8800100a606a46ed80771fd2222c1b48089010e07cc21c8409090a115418885f300f6037c190874080f7121409440779bb6014c0d4802f03e20004877832f00ae150429f83670812121403b80cd00f6373c00b407b8c42428203bc05712921854715405786ae15ec7154053805e01141978e9d005e405c6f482b8800300b40d58045024e020404186e7000207c4029832f06ce37a486a4053845a2682000c1ab005a049c02280810dce00044f7805280ab0dd47e14053805a011481289b4804f347c69983711a9100060168045004e0204373852f0356049c7018000804741a4063868080031284194802d0356049c02280810dce009c29b84a101060c5429789a100020d347da400183563ac4250802d008a0204373802703aa14bc4d0850f1f06049c29b8083062a0d0c10180530546000401180551696301448d8c7680ab080c151805512860c7c07d40559896264c07d85a90aa20c747a0880a804700b428781d504063ad41518045011a01fc04084a11d62015c03b8bc91632008c03d80550c7239346ca830f18b501ee1d983b712d231c202bceb5017a04a401681d504063ad408082a3008a02342508eb100ae01de1bd899d00f62f8a02bc2a300ae13541fe83f7092a22e480b834b10ad015e02b80ad123627ec59a405797ce2bd418f815111220afa000c1ab1d621284016804501021b9c01381d50a5e26842878f83024e3ad402982a3011a00040988077013a03f4091849500ae13545c18b5f172602bc4fd40fd805a06ac0938eb5008a020437385f9004e14dc2508083062a14bc4d081d500a63ac409480fd11aa302c63e8b4f066a06941588d02813b00b4022808d09423ad404e812319be31cc18f8d4901f7264c2a887f0813b04040948b5d16fe2e4424a80af063e13544e3407783563ac4250802d008a0204373802703aa14bc4d0850f024e14dc0418315117204e4112405782c20dec53b8f0a800306ac250802d008a020437380270a5e26840938eb50bf214dc041831500a601fc02b85d9056200044b28489099e255a02bc335135a176c46a80b900ed000675884a1005a07544d0850f1f060a340168045204a3ad408082a3011a020c03f84a11d62015c07d8129144a050c00084d509a23e1444980fd1859000610180011b4203f41188cdf013a33ea07ec37b133a336a000cc0b1a0631f45a789c702f6000207dc123092a245c488807796da2dcc1bd8b6e80af3134091849510ea245c48840018002248a029c02d0356049c022845d1d6a020437385f9004e14dc2508083062a14bc02989a113c6143c0ea807f00ae0cd44de405788ba405c1468d7f025240e45128f8b1f01014e22e85f9050a22e42ed8d7f0655009e0d5802d024e011404086e71d6a38bc03b850d01fa009c1bc805306e63182029c10105460234029843b00ae0f8c4cc405786e6346a029c37317e9009e01681ab024e011407e845d13c6020c03f802718ce014c26a84d909a234aa029c02d008a009c69781ab024e03f422e89e3010601fc02983e509a634aa029c02d008a3ad40d5812701fa009c5fd8c6702de01dc08082a3011a12844cc86951c9e398c32b80ab185238dc70e8962804f00b402280810dce06ac0938e2f01fa3ac42868027070a2cea013c02d008a020437381ab024e38bc07e850d004e0e145f8402781fa00b40d58127008a02043738e2f0a1a009c1c28c5e804f03f422e802d1d6206ac0938eb50942011404086e70bf238bc295850d00ee0404151808d02de137407d8159144e264468783cb1746009c059831f13f638dc05786590cae30ac744805700a626cc69c41599d6200b4022808d0356049c1518eb5020201dc04086e71c5e143407d80fd09ba05bc1ec8e4f0d2a02ac31a8657032a38dc0a18159070a2e5a0acc02d0356049c250804501021b9c717850d02b236cc1018909063e334a0acc0fd08ba00b475881ab024e128402280810dce38bc286815903aa2894851907682b300b402280810dce06ac116812681fb01dc01680451d6a02342508eb102b203f40b8817d02462d0c66d8c691a6a05bc18f89d107b219e410182071b6632f20bec0fd02b200b475881ab024e3ad4022807702020a8c046817d16222d14001816f2126432a0bec17101fa056403b802d008a02043738eb50356049c717852b02020a8c046821916fa31bc4be80ad07b2393c0bd817d18a60cb4635421982e203f40ac802d1d6206ac0938eb50942011404086e71c5e143403b8101054602340b780fb17462e5c5c783d90776009c16f8203040e36cc5c340fb82de02b407d8e4f07b2288a0b8c0fd02b200b475a81ab024e0a8c2508eb119b22d046948c6702462e7c48d8203040e36cc65d40fd805a011404086e71d6a06ac0938e2f1d62128404682a30bf214ac03b850d02b205c41308101043203f44c0835c84332c545a6800302de08621aec02d008a02043738eb50356049c71784a1011a0a8c2fc852b00ee14340ac817104c2040407e8b7f18f202b41f18e4f02fa295c63a832d856222e47f040fd9d6a04040d5802d024e0a8c022808d0942)) (q (ReplayFast.packedGroup 6 0x144b188e30cb216f42ba854b207226c408989a10e5e386c80b89f68b7b152c2fe80930b7a258c32c8575136217f441a864b045919664b180050bfa127c24e85fb0aea152c49c865913320a140d749638bfa024c00285bd12c6271a4fcc6010c95271e49c85750a96271c0be89a11c36144c09481af13ef10ac76986589343175c4d049c78a9615d449c89c7050a19642e3822c938f271c28c903110da00bc09549c78c3a04a24b1c54b0aea001449c89630bfa271c24a49d18a96146428983551219271e0be8575133206bc32c85c70b9226f670d899f884a185a4ccc5190a2610742e785d71331258e2bc89490bae258a41dc54b133d16f62de8005107626ce47182d3200d26c675a8ddb0a31238e2a787269077152c2ba88e312ee20ea4d6cfe90dad25de1a78977215d20ee00285bd1076238c2fe80930aea152c4d68191050a1d1c023865900263a7436b49ad927215d42a589ad1fd2376c36b49ad994a14440d789a18b9219624cfc017121a0d2c70d49939ada13ec6984963835e144a471c5bd0bfa15d42a5849f069e14442e788e28b7b264c1a58353000a20ec2fe857512c612542de499d8bfa125409745bd8aea405c4ce854b025a01142508dbf0b7926762a585130baa173c4ccc5c9022119260e586488cb30aec32c82b8932700142a58575132314444c0c5c912fb175c2e785d5022125ee01b812e92cb276419149638a9640e41a7814b0a2213f4422494d890a06ca33bc4fb0ced20ee41d834b06a6405c00285750a9625224a5d017002e22e4208894292933ff40938fd09077152c2ba85110bae32940d880051ff919660938f56800b17f404985750a9617e47a38f9d09f200ec41d8659125e127467e800520723d840f380010c963ed2002c83b0bfa15d40498f471f3a19644978cfd093a001401d854b129e36ac023864b077e1cea497c03b09f217e42a5892f20723d8480b81e71f6a005c6b1884512873ab405d492f807617e42a58357092a3e041978df70002192c374812a8cb320ec2fe80051e8e3e7401d84f90bf2024c2a5834f069612547c08f61202e000432584cb135224bc32c818b18f524be7a38f9d00760d2c2fc854b09f220ec7b081e7002e17f41a78f81092a220e00088718c9602cc095483b8bfa00147a38f9d007613e42fc85750a9620ec43888830a7e40e420483ab206a428481285bf00823bfc71a85b7030a255c0f38fc49107152c2fc8f471f3a00ec2ba8883207210242428941202e3f040c28944910717f4438854b000a3d1c7ce803b012615d41ab894f0ea60d8c0f480010ca2220c7f18955124721b409248719e8e3e7401d834b202e13e42a585f9107600144a283b1201603e484243b18aea184c1d8887112de0f3410d89cc8dc313e42fc854b2016112c07c8df6800b3d1c7ce803b09f217e428d85750546152c0028923125e40e47b081e700023ed400b84cb1eb63bf432280ab0c9a0d9c32186e10b1524be4918f471f3a00ec2fc85750a960d5c4a78dab092a3e041978df70002192c4d483bf056224d40d749239e8e3e7401d84f90bf2152c1a7834b092a3e047b081e70002005c32580b31b8e0c040ea40059e8e3e7401d84f90bf2024c2ba854b1076248c002853f2072102481a90a1061236dc2df453f86ae253c24f87530a7e08fa002cf471f3a00ec2fc85750a9642140f38001000a40e48628016800b3e742fc8f470076152c842800109f220ec2ba8357129e0d8c4ab896f06023c9c1388e83000a0c240c18eef0dd1248e2a585f909f220ec7a38f9d00760d2c80b894512370c247934909868a15cc4f240c785f2031c35444f585de13d246ac74317592246204845a90eb0c241924857824a3794219483b8b1e0d942a147838a9636dc2c8808a8e87400416887c08d0301fc04184ce885f176c309842e8cf338d43b246599b0a287c80041f9801e07e22a0c0e70a810d2625a8659085e10b41a488448cb312d42058d63108a0d4421a463d8bf23d847ea840b065e25fa31cc00b00be22aa31ac5770b6d14fe29f86508b731b3421945ab8e860c522d4c0b1027d159622689e28a83034c00b4537860e07a419084e38bf20914123856489bb086c38944d98806031c340841689a3103c7ec44cd8aee16fa256c4810b7112ae1948325095326540c28d6888bf019425c816485cf0a0c0fb82e6880f06e40ff402981b200a2173c3a1080e04d417384ac8887037c6e3443b896e05a21dac4c1021e0b7e16f8e33076a0eec50c4439897e138a1f1d01705750f7e1118227014a09e21ecc0e5209d05fe0bf891682c706040b143d5889a0a7a1e5c0a500d90ede03680a50b75054e11c8694829b0a142554149897e05344fc845f0d5e05247e6414d829a054c25443758afe0194113435d8af635e2196c5771af10cae1a48dd2863b038480f431583ce3f9a16fc4cd14290afe1bb8c9a84c3100c354424b839e15f4503419d8af6359a0cbc995064901c60ce8071032d08c61bb8c66845f0d6c2c18aac845b12ec30b421981ca05120f8c065045d06a6072904f193d06960858a4e832b1e0c17c882882a3054455c906b1a5905f606f82a102f70ca40b8c4a1024905662eb85cd0ba617642a38fbd16ed04e6125813882a33a6441d8aaa805300a40b4414b8af60d3c25a8e5280470be40114145896e10d2098c0b30846) (ReplayFast.packedGroup 6 0x152c02b857d02c626c432584f92162074485989bf0bf20a8c00b9035016602e4265811311aa40046188c09157a351c00e809b0ddd058e2fe80f9092a015c2a584f9216215f428885f902c60cbc6fb8183800204b20b1c5fd01f212547c0854b09f2015c85881d1137e17e40c140f980ae152c27c90b103a215f428885f9000a03e42049039069e40d41d7804302c627dc86941638a9613e485881d10afa40e420490350a220d3c1d78043137e005c30990170bf210a4093894b0176255c0b183650df628e4310854481f3015c2a584f9216207442be8511137e17f407c89b1093e20d429f864b0696408a07cc60100ae152c27c90b103a226fc2fc80f913c60d8c0c1c017202e220a07cc0570a9613e485881d10afa14442fc8005210a03e42e885d30c262514093895706ca368c3da862104360d8c1e68300824f1e4c35940f98a9613e402b90b10bf207442be8511000a26fc80586e1002e176427040578bfa015c07c849d19fa049c142818302ce3ad40e581d30c96358c4d4418381f2049c2a585fd00ae23c41428cfd093a3ad432589a9000a05342a58dc71b0a0d8436b416789f217e42a585131f3e18441aa834d1ec63ed2093c0570d1d03e602b84f90bfa152c07c8285024e396430890390cb1049e27c849f106a23c475a864b1a6103e627c85f9000a152c0c189271bc203e420481670a1e00ec84a9035024e16aa0b3c54b0a22184430a85b881f3015c0c18eb50bfa127c41a864b1bc2249c27c85f90a96059c287803b035e40d407c86c482cf1cc40c18de109f2152c00285110c2a159c02b8eb50bfa127c41a864b124e26dc7ba85f90bba1c1c33f826f080217640db82bb022638740f3905703aa031c0b3870e84df18544db81bf09f240d44d4803304fa05a414b905705a238120c1c4f90a96144c7cf861103060d3472c828b0c69060e02b854b1f3e376c2fe849f0dae0d9427c854b0a26184402b8f9f0bf217f441a83430ace00140c18a390a8a0ac44d4840120ae1cc44f241838a963e7c27c85130af60d8c1ab803506ca184402b85f90de217f441a849f1f2e185400281ff036e26a40c18ff10b32415412380b702d20c8c868418383d20d9486984cf02d201fc0c1827720ea434202bc5f9000a17f42a5826f0c22015c28785bd029a020c72f84f7050a072c0e9864916660cec6b18f81092a40fa27bc0570a96001413786110b7a05340418e5f0a1e18542b384f90bf237847b08f0d09ee10cc21a845d0e6238b420085dd0e0e1afc2ff88131f8e206a27bc0570a96001413786110b7a05340418e5f0bf213e46f08f611e1a26720a6c5f906ce37840a684f68b7b09bc02b861109f217e42a58d310b7a020c1b28e5f1bee3c3409245bd800a13e42a585bd1fe228e415a45bd80ae09bc27c86111a623c3439740578bfa152c7cf85bd0106379402b85eb069a406a2f5c26f0c22152c7cf85f900ae13e47b081e70c6a16f40418de50bd518d627c83551f6917ae2bd905d133916f62a58f9f0bf2001402b8367065e13de7178df703d2166202bc54b1f3e17e400280570666138619783ef8d66255a1b3c4f90bf23d841b381e91821015e137854b1f3e184427c900b07de015c80b8b2a87df152c7cf8039005e0492137c4f90bf200142a58e2b0a2200ec1378089010609dc72f83b103aa0a146e58649066a019c198876500850ec627c85f9024e0c541f78df684df152c71584f90a2200ec2fc80050bfa09bc270892f1b9607546f083b089c3152c1808de1047e28e44aa43018076405c1ab8945160a2502137c54b1c5613e4288803b0bf217f41a7834b202e09bc7c08f61092a079c441801684df152c71584f90a2200ec1a5901704de249c2088dcb01962522137c54b09f21444715803b0696405c2fc8017024e0aea0c6c1d5024e3f447b0418790022084409877f09ee1382002c0050aea17f42a58187095e40e41df826f137e358c1f5818d06021cea0c6c54103190fae42285ea84df152c2ba8187207219640028187095e17f413784f3091e1cea137c54b0aea3c642db85bf095e3d2413889b104de1b0c2de83eb201916f62a585751e510efe0058355067b0cf44e8426f8aea152c81c85f91e8e3e7427c858f0f0600ec13781d50763049c7b0433d8a9640e428885d50b9e17242dc426f8812120443d41878bfa024c00285750a960efc4df833d030e27ec49c8f191e52021c7f741878aea152c4a78f4709f236ac2de896912de152c7a3832f1c5e163c7ce85f91bee00041378133030e0ac443b89ab0c2613ba0c3c04312e604fc36b84e9030d0cf62ba8635099a0cf477d826d1bae0c1219ec4cd04da18d47a38f9d0b1e0d2c18283b10679246e2ee854f0f6e1de46ad87fa877f17f404980051d1e152c2fc8f471f3a00ec501801306960ccc19783311bc22d246fb8e2f077e00042c780430eca246c47b4a039f3a13e42ba854b0b7a18d426688a90b1e3a0c83049fb83da40547aa49f7830a3f024d9c309056925264a190349107220c15d48db8bf6410a2dec5751c36236c28940058b7a00144d98949088616f40029004938f3c841124949800a16f44d985fd000a16f42ba854b12922684289812d133312842df4949812615d42a584951292268414682850a2624a44b1c72f056a409472f81248e5f0004092465991e2371c0698d6c8b7b))) (q (q (ReplayFast.packedGroup 6 0x91413747dd8a563d5a3d0c3450aff0d6c3504469921a405c6bd42ff8bce11a4499429fa0ce07444e5419f839e0a7c06d80cb033e0d2c3d0429f839e15fc14f82ff0bae3e4a17fc1cf053e0bfc2eb89ec8877244421d47b9839e1ee23dfc56b12651ee62bd829b0f6f175c14482870a2e0d2c1a980168f6b3ac44878228829f42fc1a440a1829e073c050895d163e0d547f947ad876235b43bd47ab8af63884652426384c60a723d0cff305351e4671085188f13127c22b41a983520d34397478781c6034448647838fce2dc43f447818afa144c2eb8faf204113864a384e11ca102865eb819f0212175c050467789f219da271c24309c51dee1d8893e86670ccc4954779803e3a123b6c61310990ec627d83b08e8f17ec842473d850a1d1a399cf47111d1cbe47484528e3b00e446f470181ca3952377c4f91cb11b8617482ed10610f6607283d91fb51b0e2fb85d70d863fca2b3c5d70b9a17641a08ec90a91140628085668d8b1e842a446c386c6152235fc46d08ea22b233fcda3040a116a131c5d90f020a1c2a082631fe519ce2d68d410abe331a2d2c40b0a8102be05785a48cb312cc7fa89168c930bac17688288c7b072c1644635830a2652300c7df05961ca22ffc31504f7086c13d45eb8af625da2d5c2eb0f0d15ce5b28afb1602304a17cc57305f20bdc3b6457385de1dba2b1c8e7030210ee079829c828b05144ea843a8aa3027c1ff454f864a061422d44eb8bb2115a229c29b054203847f9440d830a114a18ecff3063a0a721eaccd50fe5013e027873c85930a1c1ea4127881a13ac1648673024d0b262a5824a824f15442a784eb024e00143ee82c905961fb40be88e28aa315442a78127100e1edc3fd85630b560d142b98f408b571edc17d87788aa315442bb84eb024e152c16588e3140e074c0e5883b0026420a2a8c54f024e15422b1c3910716246a2a8c0050fb9110e4e3822287d73f84277420d89f20532093c5ab0aa200142a5812721660faa093c1270b5615440028442824f049c2d58551000a1f7c1658f86826b0d341438540824f08340be85ab0a96083427c814d0aa200140938029896e00a2093c8370bba049c380868d026a0b144324135905a213c3c881350ac50dfe1bf8a8c8b7b2d8c7168a97070e2a922dcc765064d136626c82c505961c722d5c20d1e8e0d542a5857520723e7427581cb0b233fcc2b3c541053913ae0028f8889b339043df44439ab21fba106c20d081b15444124195a0aa0c42093c195024e0bec3c443eb8fbe0b147ba420d800a152c10683eb21661eaa1f5c20d07d600147e943eb8c0208342fe8093000a268c1f582fb05ea1eba1f5c005041a17f47a3834307d62704201854513c90fae0028f9d081a3d1c01d834307d6159c275856d0f59103610680050f55083640689390419083e17c84d8841b11d42d58f9d037e3d1c1a18575000a152c20681cb088606bc2e6896f04aa0a7405e841b0d6a083410787bc88873b642c881ea881b00147a38343088610322d5c9391e8e0d0c002840d0acf3e747a3803b068617f4049800508860fac29b84eb0a8b15b43de453785de0bb43b644eb9f5a1392221c2c50fa110363d6856d05da3d021f5c54b02b20efe1b18ff282cf13e42a590390a223d840f3816687630d2c863416393b6058a1b3c0b301d50ce642f856f10fd0c56019803702d106be27c8df7065e3d820c6c41111b5059e1a68634829b0d3c863412785220bdc0ca40b989f6102c6d740578ada1cca002c0050172001402b8127029a06340d78611062a0a144d4840b081a35b40b34315800a049c02b814d031a16f20d7c4f90bf2152c71590390a2226c47b081e70c6a06bc85985bc831b110c247818d0afa13e4257854b02ce18f42878f0d08690636257854b20720efc1b383b11ac60faa0a6c4af081212045028751017242bc4bf84f9069a40d47ad8043029a3af44fc414d8a96069c4a08d270629049e00280b9024e015c00285fd031a0ce430886150a9642cc27c85f911e234c424d814d09d60fb435943398bf2049c2a58e2b050a13e4288818d216600142fe89b1035e26a469883351b0a126c0898f86835f06b431d855103ee1ee20c6c5f9024e0a1402b80050a9623c40e581d3031a184430a89a921060ce42a2418d8aa2152c27c85110686049c4788dcb21660a4400287b90ef6202417d84050b5635844f24127800a02e40028f750b72159c093857d1bc218540028f7500ae152c7fc83290a6e09dc0418ef906cd049e2b3854b09f2144401d85f9031a26fc0938357065e37dc000800500ae04947ba886d1ff212cc30b832904362132093c60100760d2c80b85f9002e13e402b80050a96220c25885f9024d063627c8511007617e46f081af0319159e2b385ea824f049c27745eb800a16f67ba85b985a23e1a2d5c55108ea20222b3c54b09f242c402b80051eea159c7fc8537065209dc05381248acf38ac2bd86151f3e17e482e832f0a8b1acc277453f891204b202bc00500ae02e227bc57d20bd138627d84fd0a810c064c090c6852f0214137c07f04ed058e0f68243044503e62f28846817315442a7881c80af13e42fc854b00ae15f44df90b32162144407c80b920723d8431a8001099619343a18845024902e607c854b09f2015c2be85110bfa12540b189b1203217f407c84951f02) (ReplayFast.packedGroup 6 0x389211ac235047a2a0a00dc25300361bfc04780971615138e2ac8018854b138c15482a517dd138e4c48c96880f23ac15042bf93de168a129c2bf04a50b5e0e7826e855b15547ab42418bae42c2104c5d70211067676c8df1064500660ce85a7033a00642fe862509360824120871d0a2a3e7c1eb903e8483067431e80190412073c16b8507080e17f4312849b024e09042718cca84831e8c0fd8da9195a302c1208d03055a1b6a271c6d70cd635142af832f1ebe3552203c209003217f40ce849b0c4a192c42f89ac85af00642fe819d0c4a049c24d82091a3e2afc1c48d4884170dac81f4209803206743ef85fd0ab613e42fe849b0c4a192c42f826e838f27bc104419d833a071c104c2a101b6082a0e3c9ef0339071615080db05360a1c16b419f85aa1bfc3418a2d0dee290a00fc01f135627e40d089af05520b5437f8683150629ec6d28de2803f067c16a81c70552082400f81a1038a199431688d484132f445e6855f179d071e4fd801f038e23947428b08838f18b431886650cba071c2a18208833f1a1c344865b0c62150c45f419d833e067409641a3957a351c1c48d1c833b073c1948325048a09dc0ce807f062106760e78019064a04940658329048a09dc0d187ad106e074c22e81cb024e067408d81cf080d068e19281cf0652091413b807f0346388a203c5371265006e00d82d48347073c00c85fd092a0ca47418325048a09dc285850d1af220dc2ad81d3024a032c4868d6d01060a6405e845d0bf20aec299891f0682100429b86a91019006e4a486870cb61a0c4b886c90d2238c41c48c1a8033006c271829b0542175c00c88df0072145200cc4e305420a6c2eb801b0032036c1258515140e40b430a857b1692068c09184f30db1068e14d85cd0ba61764203832905360a1c47881591dbe068a2a1c19b0b7a024448a8a1d0abe284a271c01909c6126c2d3811f0e55138e00c89ef024a02f4096845d1046202c40888470ef90676841890d0bf2067448985430c2240da0cec24b0bf2138c0ce8277122638ba0d1c3130522040416e86890c621a1c32d86850cca068c26a83250ac620bc4d188e5003e2be458d8b1d0dfa2baa0d1cf81092a07642c98c931582068c00f81c482930a14797401b803605242d1c2a10a6300ac105d091008905264f7801b8032152c00d829b054217642e985cd0a62237c24d87df007221242038dfb0f56185427982a111be00c401c86250936082c24d8255023e18943b487170eba1d5c0a487628417082c41e884308f220e2298c01b033d0b5e3d5834b2105006e00d832884e714c4046419d850a023619d8016803700640e9850d0036126c2ad84f9011a044c3b5408d8936189432580eb016614c40da401b8032006c0e7855b024a0a64797826e8037040474181d30a16072c0e7850d0ab613e418982910a66090c76c82770546371c03f8083011a0b5c05e843b21061a0c3438fe112e2196c00d84d51af2247c278834108ba10040ce84c10d921a4457b8c1b0776305a0cec849112e20ec3cc401b892a06d200cc19d0032006c70181ef8fbe09ba00dc313033a006430385cd05360a746dd85930202032c19283291d06091400d81ef1fd208bc4e188e311d20dec55685a3104908be0e5907283df0544335836d010609cc47188e9070e260200dc5930522073c6d481ef1fd224bc00d88830396361a0f7c91b0d160b720cec5a713de240a00cc9e50aaa164c189829b050e23c40f785870ba60a84148819f092e237c0ce800f003200e40188dfb0c2a0dac2778fa114060b7c3fd87fd045e1fda501c9a3174a043c49f419f853623c42e98329033e09ba4fcca6314d2157c52f425393f229ca0cac253032927ee640837d190527962aa89e493f329b41b88a6e93ef1a442c549e5839e0c94280c50104dd274650e8a3d14922aec5568ac5012a0f8215fc2bf07120df464c42bf857e32824e5cb2307122c8200ec01d0036000a4e3ca1514360dc450b49c1950a0dc454349ab94d629c22dec097033505462de815093470b7434186891b4a18c4742803f11ca01cc5838ae91d4a2c224cec9af02160aa4525498194f22a8c2af8a9892ef043c4a4c93f146106960d28a3081370b743448631007e239404d8b4106ee2cf249fc38906ee2fea497c2dd0d1218c446ace85117f239446a482f91fa0b743418971117e20bc048819a925700e401d82a09237239448d8389072a2cfa48dcb4b071e2cf2481c58702460a82417ca0b142220bc50648e995762abc2af8a7c9107220c1ca83831681220e441837d1695238e5598a810abe2b1a46acb1506fa2c4245fca29149620bc51f46eb87fa1baa451c9191c75223e1be8d50910734ec692855f197d21fe323904d0c8111be237847d08ce1d72237c76308de22fa2d3cebd1d6a0a82057c0af1aaa33942d38d4890f702240418afc90cb3b6476f829b1b1e0a82373c5831185077e0ef88ce8a0323c414285f5060e1b9c15d44ff8bae13fc280485f9b8e1cf42fc80b2909f03d440843a187421ffa426c54d103d05261fe85df12da177c0a44847880615a441dc2ef0d51067e6fe857d039e067c135897312063e5c82c483187ee228a416c5491b363b6458b482981123a4a375c6eb0b5d20766938d9a900f3d5c15d40a19bfa10a405047df9bfa073c38ec71d054109be1948325132a)) (q (ReplayFast.packedGroup 6 0xb9e049801885bf035c09242bd8ab2024a157c72b109e1f8211ac57509fa145a105c2bd01ce0f0a03eca8d06e22a3a00cc01902fa169c03e41fb92560cc42c841c7899604e48008d468273071c3b083f90e99013e05c8253003e0aa402789c681372674087811d17822ee42af8bca80fb006404d807d053612bc2e9893b0272082c03ec019046a01f404d801903f6078425782af06461d9449d40b9946224fc05c42af833a12bc49d86410c8e012c1b8866e84930abc38f41fb8032371c06981fb00320a1403e809b095e24ec7a385c705ba0aea048c977012101f600c823500f907ee1a68d6c80fb006404d84af20a2034c03e897f081635b203ec01903f6092404d84af20a2107c246845d0272078414c8313033a072c1ae81ff05be0544335836d138a0224041827700fa0b86093884d104501f646b88e3071201f460282a919510b7e09c81ff0272026c00c84f90a2218442ed85e306ba20dc0be81510cd614d416f81270ffe0ed439542df904e235c47186030c020e2437c86270ce507ee1248019013612bc828841f091a04e40f0829906260a8c0e5835d05aa164c16e815106da19ac044808303f609dc03e82df11c6049c3ff407d923a01f4093838f072a0e84688407d91ae0e246708ca900fa331a16ecded12c90b5627c89a90c221442159c24504ed092600c809b091a04e4257826f0a16156c30b81490c82191c1b885330c85078674183288137006404d829b054204d404d829b003209242eb85d903c20692157c3b50fa9078600c829b0bae05f430c849c834b10b430a8516811f047c04781e0834739240d181a48493026c09c820b91e209ba0d1c10b0173391c519409b803208d40d1801902fa02e424e809a834702e428681a283c3291c55884a31579068e00c817d093a0704265811f2002068a05cc1e112ce078400c80b90c0e17342e4829d0852386a05cc55903c1007e1298977003d026e04d80e7039602e42c841e18032072c0e9820b03c2006409c887b06da05440e981cb10f6142c28283291d0616446b1834120f20eb20f0c3290032078411ac03b0396082e1a6859083c3006427f81e10136082c07381cb1ac636ba105c1e10032026c07381cb0532034c10581b50cd638d4139420b8396090c17081b483c300640be8ec5093904e600c81cf0afa0a6c143905903c2088c09c832083c30a6c15080e70bae251c86041c787ee0ff43a741c199fa11ba04dd04f0861007e16e86890c62024404d88e5003d061e0c38a73071a326a0c3c393070a29b204fc1e10381025654f8e731551007e01082a915d9006600c8095003e027a0b5cd1f1a2a0e5454e415f9dbe2e0419340f794ce323c1be8c8c803f025400f801906521c742da8dfa812b007c75a8095003e006449c811906520c9414e8e830272239c2e6815f0c0e126c31289dd0e2e1c4409380f682bf025414e85cd04fa371c00c832511ce0bf41948e83003e046449c815f02d618d4278416b8ab2126a0afc4970c4618244ee871713fa1c4204ac019003e00dc194832501d609c40098575012a057c0b581870c1a1b1c31290631e8e082a0c3c49b1b761b020b5c3251c060c2424d8d8909e1057e00c801f006e03ac0098095092e188c32585750b6e241436b40958a1a15642a9849b06d606d200fc1c7003e006404a809f8536175c2cb4095824a04b400c832912720254065815f0b62027c4e28581003e054411788a91eda061a0afc019003e057a04fc019003e032c49c8329064a025404f829902be05ac3358f5f0a7638d419d416b80320ca41928939012a032c00f809f02be163c0a882af0a0e0c147ea85370fc61dfc40987bd05ce200204fc271053200dc76c89d905660c242ba8f47045e22a447d8efd11b1025624a8019003e36ec7018325105235c4736401f838e007a047c091055226ec6014077812a29d200fc329025a023c150829b051223c42e980190b6a185c06d827104da019c0fe82871dbe09a42d99083017a175c2ec84e30b3e0c4c1488495064a135404f8311105205ac830810100ee0cbc00f407786820d6403b408f811e0ca20cfc2a9033d023e047817082db176c27d86cc811f006406585b509c6023c04fc325025a158c24a408f89c600642d9824904da14342d185b50cd638d430b808f1d060d6405e8269125a167c189829100ed025664e8389194d01de1e48101025a125426a84e902da0b5447e823505be027c5078a5d14aa01dc04a83fe813f08d447e809f055228d451b8a3b07ba154204fc09f0f1e23bc03b9071028e30ca16ac3c901220aa426087ff0fea1ae43fb416d82da26ac4e5863d0b7a196c31788e4811f3a0c14c801904da09a4496859f052226cc21d82a30cd6040418982bb0bf20db409683d1092a13540478091013f23f411a809f0a8628a451f8a55012a398a04fc8fd141e28345058a1b013e398a048c6ff05aa1a2431888e5164e0e24594408f811e292c5088a2b1482024449e408f82da272c047863d98760e2461e408f811e16f432d86611c9a1a7c31e869117a62f642af8bd48c7b308461189c91af9168e00c850d0196092474185b30b6a138c0808291036a1254192801b0ac73ab40c090a50c2d006e12984d504da09a44968313003623f44e382351c92150c1e88db7030a158c4e8401b84a6006c15489488ac7247c03b45438122) (ReplayFast.packedGroup 6 0x15dc13680a1006e3a0c755826906260a440e5908306963ae42d4808e82b3006424f8325081a265209ac2991ade05b42ed80cb093e19da050c019053617642e6845b064a153c05040d3809e156c003813501a60a7209ac01f009e156c00387ad0196127c36b40d385121eb2050c829099d024669d888f158d013e00c85f7003e0244050829d053600dc0ce804f002206c40b885470b660ca2050c0190bee05642eb8329064a16cc41640918032007c003809101420a7401b81cb009d0286003801f012200642ec85d70512074c6b680a1003217dc0698d9b0641034e0ca8320814305642868ed902e2091c2b34091803217dc14d85d9038a1e22027c5f705320f9c7ec80cb0f11007e0038263000e007c25a88dd0ab6034c3d6401f803213841dc8958800f006400388f11b8e064414285fb003e370c3388e0306ce0aec29582dc803f006400388f11d7e00640038dc70322007c027828504760dbc222853302d5013e1428d7b01a6243200fc00711e2006475f8019000e17ec14281911b8e007c0be88fb02a2001c00c819111e2371c00f817d009d007e0cb82850ddd001e00c80070be619c4303801f009e00642f986070ce2370c15088df001e08dc2aa8368803f001c00f80190be6181c338804f8a1608b200fc0070032370c338871d1bfa0a8416481ff02be0a443388dc311be00c42fe8313009e007c0d1408f82020242003c329011e04d400382a1053a3c3c14480a1039e0d6422c89750415028678781cf06b2028411784590417156c10c82e1198e35042af8d508143156c0a84007865204d4047855b0142006410580370532001c14380cb121a112c0b5428781d61f7c009835906d1001e7418299006e3aac14380cb121a35bc2ed81010ab61b5c224855b04320b840034287893e418c0da420b9d56156c00c829b0bb217342eb8289050e14544959063205a210409f821902020c9422d8705070e35446548d2d185e301411e852710e504d605080190bee04d4150829d0bb20a241438125076904d600c84f9026a00dc14c81cb064504d60508019053604d47cf83a920b904d600c85f706520a6c050808f026a036c1df8019011e082a157c56f0dd5082e14d85d909f2071e1578324826b0a1c24f883511be1f7c275800f06b23dcc74683ab0432352c662855f1a79028604780a10ab604d4150829d05120e8209ac08f0142156c00c80e701a624340e38299026a082a0e3c55b08120a6c6b6834d1b5e112c1c740a1865205f443280a1053a0a8400c81d3038e0c92050c3290032023c05083b985321bba050c29b050e006405083630a81028614d85d7003217dc0be88650812115c2a480a1048e0d642cc43b58032127c22b836303a6005a003cca915722d2c6028d2d000e35320e3c1c71fe50ea61b18158874335b481c8615163d0e3e2ad8d6d069a0542047c08f0493385400c423790520c920cfcdb706d2153a047c019011e08dc2bc4197893e15920c3c2a1053a0a246b641718bee3a442a440b985420a74192818502e2127c83e408f811e0e3a048c25301720aa4048819e811f0ca40478087032d023e194817d00321024138826d079609a4045808f053a17342eb854f0752026c4a9845d1c363d1c2a583b4813724ac816408f864a0ca4136826904e2022c0be8865003210241e58313030a06041d681871c12023c1ba84270a7a092404d872c811f0a4422a8d97065e01dc070808e830f00641d0840c80ef061c03b43b5849214dc1dc83b50ad63dec39543b98ff61ec43ff85ed0ada24ca1d0c42712750e3e25d893a82df05bc2c5438b8e0220d43254387824e207c1d08b0e848325740e7824086eb10a4831435d865e1c0c1b485b706b302240418276867713242638db684e731dc1be8c6c82d71b5c385827302d60e5c1c5839115350cc681f89191c86228a03ec33100fa0ddc1c48cf2866333b4545837d19d50c9e0e584f906450b7e53b8a2106ee2bfc00182df028e2daa191c6df09a2005a188c38906fa334a173c3b917362e6216fcb7b06ee2df2157c5f7103a116a139c16b04e60e341c28ab884e72a841c98d18843308641fb83fd0ff908667d48816838f17343618363183a2242070c0e10e5611ec39240e188fe11f440c4019803227c4070401981c2006406b8ebc81cb23c418840e18032038425c8329064a03946e3898e81cb006407280e1064a0b9c06781c7039e1eb42aa8500838f0c94194824511e2114c00a8e6506ea3cac6da827681c3006417381c709660ca4192824501c2073c13940e1855e03844788218855f0ca425982a10bfe245a139c3eb04ed086619283290536174c76e89971e5627a20e3c01905be071c0d4849681cb071c00c821909660ca419282df0936039483f898e843312540be849c838f0b9c00c90470432182482585c70b9a0a740728623061a047c0e3421980320864139834b0e5d09ce10c801907b209cc4958b8884e7086400c82730a1a0d2c2294273843224ac00c82e707b20d5c19790470a1a23c482581c1023e04e46018d29055e1c7c39487250e4617a421e8dd4843309cc00c8219208e18940b542738032086482386250c960b9c19188f11b8e064414281cb019e156c13981b4864737f4173826e82d705ac191838707122afa191cab5071e3522173c01905be0b9c2ba85590352181c7d585c71db9)))) (q (q (q (ReplayFast.packedGroup 6 0x218a0ffc57d09663b744a8876d1dea01d40fec63b0c8a38d4155855f0cd104262fe80f9012620dc194824703c21cc411a40f98652091c07c84f903fa09ac08489211bca07fc0dcc57d044e13e408485f920b23b8445e8e35051206e20ffc1fd0afa03e427c8109065209ac490822704ca3e5c10041fd848e03e427c832903fa06f40f082f91f3a20dc12a81270bba09a40ff86991266189c15f81a70d1d0afe2f38fed1136221c46041a789f21d542048485034e0d8c0d2861306aa40d2134c24701f2078417c8f9d106e0ca411ac68f024e24cc2e185c10bba0d6419282fd060e0c242918125017a1aa43d2883e83ff078407c82f90d1e3e7441b8329024e09542ee81991266179c7f68fa71135066615f84891dca04b207cc3290bfa03e42be826d04d609943c8855b124207fa07cc0f9028b078434740f983c2091c19481451e9209540938199106e0be407c89331282179425e88cb0dd6234a0ccc1e1048e0ca40a28f49024e15d40cc85170a3208d42eb8e810b663ff44d983d7067e132c1f98f26833309c46f28199084a10ac097419993a606620a2c3290bfa05142be826d04ca0ba42ad81ff8376089a0ccc11b05f23db44994145865205140cc8247064a0c1c18485fd03fe156c1ac84fb0a460da40a84199828a0ca41238575033209a428b81ed188105161a18145106e078417c812705e505160f0886d065209c46f281e1024a1a3a051c14501c6028a179c5dd0c1e24cc35b85c1082a20320dec28b03790bbe20484850bf63f02176ca05081212040f188da85d3156c3c88035206103e608d896b0a6e03e449942e19342144a16bcee11cca0ada164c4890ced0afe2448128855b024c2ad429988da2302144c4210c2d0a1e22e8286825721b40954287825a20d213dc47520ad098e25b81090f0e419a124c57d09fa243402f9058848f21440f087d0847b1ecc3fb86330ee9037625780a700923794022848f01ba10d211bc23d1d2d07964ed81e507bd08c6072815501020802117c06d1b7e0eda105c71b0e4e043439441e191e207820ffc5150a2e15d42ad41f7a0921fca0f9c72116e21c8a02bc56900ad06462bd819083df032c06d801683c3001c1ea41c5806609ea0d8c2ef0eed06b639184630e41068e50487ae833f065c18f817c833b12346e2419795120c444e041918322145a001caff213a000a0cac34d0a81064619a8e66830f0cb40abd04500cd02e62ee860f1266195435b85c10bca105c3ce888102ae22ba02ac0b9106602e402a417d9c9238c41c4823082e302240f9415f87e2134a08bc2ed02bd041e083811702162d5a083cb79020e2eea073c0e720ed05b65dd82a91871057e174883282b30204041859a828f22dc45d4135826a0de41c98aac826b2aec1c08d2e803f007c465405585ea1e12013c0271e9a04d468c83791a19009e01380551a2a0dec6844135870a0dcc696410f952633fc1be8cf681d7124c2c340e5a186088a05cc2fb05e61e5204dc4af09dd023e67c8cb30abe3412027c04f023a042c517404f9776043c526404b880a1aa200fc4bf1185006e1d383408033234425f88c6800f0afc00c80070036007c2598329064a0c241838d73014a022c2638d68803f006400d800720fe372c025801f126e006c4788019000e372c83f804b003e380c6e383290bf60a140e7855506b20b7415b8e3506120c1c75d89250759012e003801b1b8e033c00c899311e1007e24f838a8037001c00c801b039e37f46b7829b08a60cbc2e6804a8037001c00c826f1c2a024a003c01b0ba60a6c0e7801f0036001c00c8a53009d007e00d85d30536171c2e8801903c2007c6d1804b864a153c711401b8652006c0038019009614fc2fd82850322371c4788367057613e44ec401b8652001c00c853f000e023c04d81d300320c9418280b9064e265414e81d30032001c136804b01d602c400990630aea0c941e58291010e0da46b88ed9064a006c069c977034502e614c80a182321cb204dc019000e023c025832504d20a8414d80e5105217642e684c920fa122446f800f1f3a067a047c2d70652001c137829b00320994192804b0fbe37f4244809b081a0392025c4811315001e00c80070b8e174c14e804b011e370c3388607089a251415682ba811f012c00385d30536073c027c5d3053606b431d81e10a4a425c30d8147009e14341d2800503ee1e12027c525212e051c30986110c82191c1e783bb0f35012e00385d30536006402581e10b8e174400f8da308b60fa404785b88097001c2e982d70535007e02186450eca3b6402540078032001c6e185f30ce2181c00f8dc703220a14226836720521f7415d401f800e092400380191b8619c40f740078032001c4788ebf000e0a140c888f1064e0062003c329009e001c00f897501420a8414e8e8301360f22050c01f014209b40038577009e3d3c05c8975079214341ae40b98142013c00385770536175c04d8516803f0284027801f00320d946db80b9014209b402780190bee007c0038f4f026a00641b183650536026c1fa40a1809e001c05080d312ea05641978369039e21ea0acc1e10791034e2ad829b0bae026c86340a1809e00641b18187009e007c0038019014217dc09a40a18536026c3d5404f8652034c00c804f053a17642e68237011f153c6db404f803e034c003804f02b2) (ReplayFast.packedGroup 6 0xbde2be84fd0392145a168c5d51d66358a0a5c57d0ab626fc81c884502510276026802d0996059c2be820308ba156c4df903902960774422809d00321f040ef800502360bac2b48932813b164c2ad82a3013a00140ec83011a9d02766a68d3715863ac404e4167809a00b42be84cb04c60b442fc849d038227fc0b38d5305ee1a4c014831085ef13e4759850d03923ed40f18dd885a3013413182d10996156c0e085eb1aa6001418840f981f22062168c04d0939098e3a18018809b013440d425b8ad225b2026c02d0c560ca42c98dc50bea2d1c483857d0996096c026864d0cd21b9c0ef404d805a15f40268dc484b70134127c4cb097e19320dbc24f036d06ce2fd86e283330d3c131402d85ee0c8401681990366096c014802d0bfa0d6419080931e9218740bd425b805a0d6412d81b30bfa024c168865f0aea055c00783531b161d6a1acc02d076a0e3c016832103663d2435f884b03660be4002832d9fca204a190c68f03650bfe7ce857b0f5638ac1a983bb1fa2079c29989e2836706cc17bc02d070e19b47fd4115939a045426942f3898e0e7c38942f18c3a0492063c7cf0efa031c40542d18cbe15d41968d830696362a167c28d207906ce413802d126e0e840d9802d0cda06746e2845d126e20dc17c880d0f1a012c40641b3805a24dc19484b114a60a5c1ac84d309dd053624081b2824f0fe4350410d8612049a016c02d103503e63e482d10e4902a63f782cf0f9900b6054847b000a00b4086868f0e6203e42a2893305e617941a18f47104104360868824805b00b40a6809304b602a423d80050bba046c30186f305f2151434d414d81520014086847b1fda192442589328297052c27e814c84b717e47a385531f3a06bc01d86bc84af24a409440c1818203b419040f985ea3e7407c414b876221140a5410d903600b47fd859f109602a4086825705e200a417a868e84af0014189873108f617741fe896d0d36278476386ed12661a3c3e887bd101a095c12d86cf211205cc2e081010d2a031c6ce42f1929a1a3a086c3bf015200143e887bd10260bdc17f40a9904e00b60168937104900b640d80a91b860434016862b07560bc41dfc5710f790eae239846710050bc61d583fd05e221ac34c8ec70dda189c18f801f0a9a16ba1d5c85307fa0bc429c888883bb0f5c7f48510821b242c054c387005b18ac49b80a9021a380c28689271bc217d45a38dc3064a37b4183802d06520d6413b80a507ea0eac71a81dd1156082e20986cc805b00b41f1410d8152380c6e28eb51bc2249c285850d06520c9416e829706b20c1c04580a507ea0eac71a804d136e0282026c04d0c2d02a649b80a910ea082c1928329060e09dc05283bd10d620dc398810c877b12e46b9420b815221d425b8329064a0c1c13b80a502d205940688140815302a42fa8b4703bb0be4425886b021b1a64365810c81530ca448380a901da046439b82f9041504e607680d38eb21612054c87b064a371424180a906da0ca448383130bea17f4151897d128e04e408c81dd0852034a09cd001027104363de810d1049082e02b86ab04150eee1a58353202d0ee62fa8355083a0d3481943b78b26076467443b5852e41d2138c32504e221da1d0c875071f0c941948713060e3dda1c5c2eb09c90b363e38723059a1fa21c3d0030fe50dbe265864c86cf21d40328d7286bb0aec6f682b886a31c943e482cd0fd50d0640382b8866b17d400881ed0dc50cae80e8048864f168442d432180322eb209cc2db02721a2463a8c91156e18c43bc40d381a64002188c4cb00320c040e0849d1a8d0bb62e78e351b463b2477542018902412c17640e3840240241a880e308690c16175885a8603355c41888cc85fb0a2c17dc1e71fa10bd64a0875507da1214582818305690ba63718016828b017c0a242c58bf20a1439e80b51e5e0ae40f4852f0a6614ac6cd8621057f409413c42ab8116419483d42998bce204a144c72905a21f3202cc4b701b2016213dc085010e16720dbc30f036d09a603284b912b609a40b2410d821a2082134c0b11e39092678e83ce80c30354030403180623bda123c7c3058a1f5211ac30921a906660cc8328831b004c0c642338aaa1cca118c1cf0f010806205832a83ff0d3c18041e58ade2c320f0c4f9134106f63f287fe837708cc49041b9a14e255c2448680824f17ec2088fc0821307940b14031806208c207cc485021103864be8516805307840148ee280f3145c0b18078805300a407c81270bfa03820d2c355069a11a2084c40912821d544458677069a069207cc2470052042409380f910ea0bba093c109095e00a422e84f2821300a40f0827b005217f47c780290652066435f40f988f60a62014c0f90652091c2fe80930212049c014857d04d61e446f28355069a07fc0dc8213202e06ec0089009093a06f437786470b1604e4085861a837b156c17041bb8492005c85881bd0ab506e62be879104d6379413282270372156c0dd41ff81b20492014c5fd01f2049c08483290052091a0a2c4b701c605a2051c4b71ec900a60148145014a2754035800d01c6392c051414581260a5c1ac88f91f66224c37d8141135200440058013022240242fd849c824f04247a48144821317f407c80930652078409381090afa09ac3c88de506863e5c0ff906f05e60bac42e8859077a)) (q (ReplayFast.packedGroup 6 0xbd40d340538bf23d9c27c857d05fe0d244f6812913c61ce449482570366014c096410d803202bc01a848b1ff503f623c8f1f101502be00c80270bf202bc7b38ffa815f02bc013862b092902be01a801912163fea039c57d0a2213ec08640699d82207a013c035003200b42be8069004e17ec7fe897d0bb2174c14689290b5601cc238855b1d5e02a4170851102520ff40e8809508ba04440de832f0ade255c25e86ec80e7122c0944027805a006401a806900e63e0424a80a90ab615f40ee80fd0dae38f40138de502b202ba054c0a9104503f604080271bca1b5a001c00314ee0dc4070c0fd01c2306a0a7c3fd1be9038607e89e716dd00fe10c803f01c20c7c18c8cce81c3312c18b8c54807f1fb43f3857f0fd10076510801d007d02b62be8ef680e7006401a85f500e600b4034857d12fa145c0e880e080e7053c2fa802d006a01a42be886d038e182c2868232807f28842b980ad0342070c33186651b4a18b40ed8073007d071e01a80190b5611740168069068620942b48f411019053e01a85f5012a00b400c80690afa25f44f6851701c302ac39c89628037006c68b40aba02e053a04ac34b07760d4c0a740698afa0b44485855b009a40e400b8845112a3ab40f08129133e144201ac387003300b449c802d0032025405580e1012a01a400c802d038e18ac2be80350f22076475880010942089473282b483b3076439c812483b307442be84f90a22005c12e81b32016374443f40358afa21b401a85fb06ae103c1b1895703b2143435941d98afa1ed409241c7803203b407084f90c56025403485fb005a15f424f81750f220744126894a82eb127c41a85fb005a15f46d5817503a21434643801681ff1a3c0ec40e1812a006401680ab012a01a400c802d0afa03fc0d980e11b860ad42ad8167206203c4732878b02490386034802d0afa025400c81c701c2011c09c822c81c317ec2be81d101c1071e6ed8253001e071c2ad849f02d5071e701850d038e0c92129c57d06ae00d60e8803520b105ee2ea85cf09f6044204ac069003200b404a862b02f60bf4080809504a6025427c89ed0c5615f43c88257081e0d8c39c81b9008a049212bc57d09f214444f6901721aa3f44191852f0c26188410d83ce84a713e44f6851b0bf610dc151834b0776005c86a832305ae1044184867f1bd619144d390970b160aac34883d106ca194c3218f251cdd05ee01684f913da20d424f80470c9605ec1458c2482f713e48058323002e17641b18650812b05ec6e180630ab626fc1d8809482f717ec2be8063008e05ec0e4828b05ee094c11488850575094e1e28235827235da0bdc0630afa058c4d981b3002e24341a5817b1e120d7c15a82ab1cca269a0bdc3a705563b444d340ab9f2e0bda034c0ab00d218ac27c85f900323e0424a80c102f61ce4094417b805a15f4094905d125202cc3c886e30002192a0bac02906022e9c1d18c8e815700b42be806909f200643158f81092a02ac12b84f90bf215f4371887100021ed43d540ab8c5602aa086c57d0a2214642e481d105d1031e3ff88230ade031a07fc9db03da0204132844280f30bdc2be807880d303fc00c802d021a13ec39c80690ab605ec85840698032043400a802d0afa380c0ba8163064a071c28689ef064a003c11a879706da020c25d80690cf2185a11ac4bb10fe185a0e3c00f002a15f473280e482c70b740b14175805a15f408684fb0696145c194814b04360e9c1e4410d803200b4086817482cf156c4df857d03a2059c3c841758ab612541b5857d05c227bc36b415d937e005c0e8877a821b0dac07f8101003200b42fe85f5021a057400681d1064a05d42be816306260a8c82c8e651d62086416d86831b4a32dc4dc825282eb15f400681d102cf00d477b415da02e0d5c0ae410d8bea00b4031810d01e20c940088f570dc5018e2be800d03a2018c82c410d8bea00b480b810d02bb0bdc0a7c01720821b8a086c4cb1c0615f428687b5021a03ee2c2864d01f6187a086ce030a0614342fa819105720c1c19a40ff8032125c6e280c18d1e209a055c46b0932132c34780c0803300b400c8671029e0134055875505de0d8c11a40ab8ce2053c02684f9081217ec07f9035202e02ac228842f0086043407440ff829e13e420481e306c62c7c30981c68157053c338804d008e13e420485fb086e15f41519035202e3ab484b815d085203a43c882f70a2202ac0d982d7128a09742c5852f0c42374431d830902ea03fc334821b0c861a5c726823904be39da0aec959059e005c32381c900520c020a7c671013904462fd9017022102762be855b137e40e40268095802e06cc12e81ec809b15f40e883550f21006e04a837d0712342a00cc167009a00b42be809d0032006c0ae87908037053c27c8eb30afa3d6c00d8d6308460724119c7b5025d006e27c8eb3069a405c2fc857d085e40d442281c903ce0ca43da8e34803300b404e84f91d6617e4265804d0afa006c00881c9051642fc17b80290f6a107474a80190c99006e0268167013a00b4265857d05a208cc214842702460334422833d00360ca412a825b0c9a185a12dc0190f82077c2ee82eb0432096a00dc4f902960d8400d423385a213e4759857d06420d3481c817b04650c8680b8fb51286005a0a5c32506520c24832409d809a00b40b3809d0295) (ReplayFast.packedGroup 6 0x14bc32280430abe07d200ec5d31dc20aea00dc5d30afa17e4349834f1e5e0f3c297821b0c420ae200cc00d005a15f400c8a530e76080400d89bf136224e40b18167136606cc0bd801702821444207832f003a12cc7df401d840217ec09c861708b613a422b401b94a6006a00cc02d0afa003400c89b103ba380c39d8939003a007c24d8331209603b44d88e030c4a126c6d581bb027e009e08989dd0e1d007e4c180ff0b2619a200ece030e7624e42be84b103fe185c312849b01fe164c5004019805a006439d801b9272156a00cc02d001a17d40ce80190da2173c2e983870afa0ca443a82650e2600d410d82bb0a2e3e5c0f64019870e00340ce80ed0bea182422e802d0afa006417b8163064a0c2409e801b003a06fc75a82bb04fa0464194821b003e1e5c013875905cd009e38a874b0e92083c39a401f81da0b7c38c401d8afa145c2eb82ba803706742588d7700c637ac09c40198afa06740768203054614346ed80191f2e36ac0b1813f02320ca41358921003a1c6200cc19d096208d2006c01b001a024c0298019005a009c2be801f03c2003485881d10e8e00044df85fb024a01a41f3836307dd014e00d8ffb0032007c0168027137e3ff42ec801b001a36f42be81e10a2217ec85881d101560cbc04a83431272164c4ab84bd214e11740df81b91cbe049405e80530ff2017c0028fa50121017e46488cd1f1a129a029c05307ee137c36786d30cfa1ac4313841b064e20240a38339000a16b2029c6d91e8a37544124027803600b42be80530aa6017c710801b005a003400c801f09f20bdc0e88ffb0bf601a41b18875004d01a680b80171fa222e4208887d00023bca02fc0530032003400f801b005a15f428687b50a1a0d0c2a9851b1b7a17ec0928287017a035402f89cf06ae00a41b1830108b612f4034889d119a22c4430856f071501a675784df0d9e1ac420d88b5060a079444b405f8afa019425c8f9880a7003400d82ac803f00b400f89bf00361cec49c80190bf615f400689b100a613e4288805f0432191c80581a50de205d202fc57d09f21444106826880a7007c016857d136226fc00d873b127200640b3809d093e063400b83b102d5007e016801b003215f400680930ab613e400f82f71c42074475a8d8d0432014c323849f2016005c1b181b480a700b4006857d0032006c049801f1c4207446c68eb505ee156c27c84b7053e034400b83631e1221fc1918fb71c89007e00d800d005a024c2ad84f9003214346ed801f00520c04323900b034a3c747cb8174803f15f425c8693093e20d4133401b803217ec30380191b860e1c016801b0aaa003400c801f0a0a006401682f70afa058c0d9800d003e074400b88750bf6009c1af814a804f103c784859508b5007e17b857d0a2e02b402f817a80370e1c006802d003637140778ddb0141006e25c8366803300647fd862b003200b4006801b137e00fc00f805300d2009c2be81dd06b6024c23881bd07ee02a42a68d2c80a715f425c8ed3012900fe2be8990803f380c00dc00d055a17d430489370036152c0398019005a15f4006845d0922007c01f8255048a09e46e68052807f00b400680730bea007c00d82f71eae1b8c01f8eb1024622aa01fc073005a003401f80a3005a0bdc03c40a38ba6404c4b940798bea201a01fc2f70afa3994112401f805a00340398491126e006c00c857d0a1a007c12282be803f07c41118f971cc9006e00682ad00e600b4006801f02020ad403c82f70bfa15f40a182a303da422c00080850112134c1b681970036067c0be90ad02e6064c32d868705b5007e49b85f500e60064016857d001a0d0c2868109056e0eec6e289370afa042442a8eb70a96117440d803f04aa007a039c019070d016617b80ac80330064016857d00b217e427c8073092a028c0578e2b0a22060c0d740af801a006401680930afa02bc194890f09423882057c01900e6125409680a3805a003400c80730146024c347831081473e0424a8063008e192c186407380b213e40068019005a024c25b804d00e60364051867b163e3ac47c88ef3206a3ed420e82f680e7003400c802d012603e40e0849d04c6132c03983111a8e0ff41444073896e42fc0714059801a006401680930afa156c4df8059092a02bc0b1832900e6243c049855b019a059c0b540cd8762040c0ae40af9f02125404981670ab615f44d8864b061a05aa02cc0930ab626fc0b3857d096e40e41689009002e1274066805910ad0066016857d001a18ac49b8e031b8a152c22e887500323df4194803504aa014e00f889f1182232c45988cf1f2a0d6c093401f803e014c45288d3118a0fdc3d0405380a602bc2b78887068a257c37240af897e226a029c2af1142053c44d401f915a226445d84bf055d00666e2849711fe05140238593003219a40ef8583003d00d603283bc80330dbc47f400d8032003449b8ffa804f3c04408400d804e0a2c01689bf0032003401a82fb0ab500d62fd828b137e07242be855502120aea006c02705163094013802d137e156c2fa8609005a009c4df855b05ee13f40068019006a3e5c48583b906a2011c12782cc806b00b401389bf05ee0a2c0e484fd0022003485f80f10ab617d424b857d0f6a3d0c07d8190804f009c2fc8035003200b4057810d1ece11c40298111037a03f443681288223))) (q (q (ReplayFast.packedGroup 6 0x368c758887e80c3018403c850d1b1901863dc84b900ca15f40cc895b08be02c403d8061121a145c3b68d7680f7256c22f80b100ca12e42be824880f30ec40ae895b0162117a039c1cf2062090401c8df88037024c27b81551242006a038c0050fa20b0c3f140698a2e18442ed40638f8e017e161872280af10a478e40418082015c1c1837b14a9015e633839514a1015618a81d480a70ea4191404d89663c8a025c0f714ca0e4c1bc8a60808309cc52d403f82023af40834035800a0f52016c8f30b6d007e29689c4803b0e541bd8a8c803725740e7820880331f4c07a87e8802f2884070837d14ed00363b3835b0ebd00160068285002e17ec00d801d0ba2173c309829d11e200b400f8ee90396001c01a803f000a3d1c2a98f050126418c85088f7099900160068017003a184c2e885fb050a173c14e801b005a23c40e58035007e00dc0038ee9003e006413a863f04b200141d282c50e5e0d8c36a80410d8a0ada020c00d050a005c2fd801d11e2174414e8037003600b400c8613039600d401f80071dd2007c13a863f04b200141d282c5019e1cbc1b186d502821294476863b03d20c3c17183da807f065424080e6806b003400b801b003a17442fd8285053a23c401b802d1dd2006401a88351dcd00d60068017003600742e885fb050a0a744788037005a001c00c907f0316186a016c00712aa08ec0f481e71fc607bc1b18956803b006c00b800d09f234c4478401b802e15e40064019808200046f482b6802f003400d80170032007c7a38553003a3bf485088f712dd007600d800d050a00647a389a906660a7200cc017001a007c13a801b0bf2006477488f10292000431f8259000a0e9413a852f0c4226d200cc01b0bf2003414280350032005c4d4802d01b6032c046801d1c5e41540db402d850a309200ec54b002e003400d85f9003200d406f8ee91b9602f400f801d0bba0a6435f86030dea00b200ec0551fee212400e40358036003400c8017003e09d475e862b007e00d41d2863f000a096201ac01b0bf213e4006828500323cbc0f3803f11e200dc01a8ebd135202cc0468333066100fe01a800d00360a1400c8f2f03ce18ac75e8017003e09d4297803f0ba2184c325807b0c4a07ec216403f801a0a1400d80191e5e152c01a81e70c56005c4d484010b4a189475e80bd003e047c02b803f05320cb431486e0807f045c00e4035802e003400d828500323cbc0f3862b1d7a007c13a845d093641fc2a08195083e07e416a863f0a96096414c8034803700fc006801b1b9623c4142835d0bea41fc00b804b08ca0b4c0d6404b91e2372c1428dc706ba00142f180bd20fe180c37986b103e60b4c3c1403f801a006c478828506ba17d4049800d11e20a141ae85f5002e007c01f401d8096202a00dc00d003e006c00c80bd009a00742ee800502361afc40686030de61ac45b8823c803b01340068007003e006c00e802780aa009a026c00d000e006400e80df008f07dc413403f8ab609d412c8823109a0eda01ac6030dea1774016c53710961c1a00dc57b0032003400d81d30396007400f8035007e032c0f787ad0696156c0c3800d0036072c00c801f003a00b401a8007000a02f47c084f50a8a02e201fc00703ed00d600e8826805b15ec14284b51da60d02013cff70ffe202c40887bb0806242200fc1cf11e1007600685f5050a0d040e588f0803723c400640199b8e003200bc007001b003400b866d1ff600b42be800d002e0c94184831302021354151801902861c4c76e8eb10c363bcc03884a50cb639344fb4019805a15f4006801706523d2400c84f90036007471585110942248a00ec02d001a005c2be801900360ca413589391e920c4c3368203003a38840e884a1043613e408081250e7224a405a9035212e186c32085251e2627ca00ec57d0a1a3e5c4908ef6803715f40a583d1065209ac49c831302021354258806312e60114277861b020a0fa4090874502de066c40a865702a618ea00cc32904d624e47a4866d0ab6059c01f89bf008a248c1e98094802f003401680190036294c39d857d003a38ac00f800d0036294c016857d0032007471581d10e7624e44d889bf09f2005c076894b081e0d8c3a9823f03d2011c3528c1e803b00b400d800d14a61cec2be80190aa600741948edd10ea099448382ed0ba20bcc2998956803b0064006801b14a6154c39d802d0afa13e400e80ed004e00d417b8e2103a23ad44a5840f06c6011c60f84c70295011e076857d01a6185c2748956806b1434018c029104d009e076873b0afa12c40318617008e034a00ec57d029a12b450287510a1a03a4008803080370064006802d0036380c39d857d1c56007400fc32910ea137200ec00d0036380c00c85f9005a15f427c8511035e38ac0e8873b1362005c312849b003a192c47d82b10649005e2be8e2b03a213e428889bf095e260c81c820d05a2174c756801701760dd4279401b8032003401685550e7615f400d904b06523b7443a87130936037401a861b0436162c08580290ed5006e00c85550e7600b4006857d0aa6006c312849b01da007400f8e2103a2154c7108eb50e760c941948309218204f4013401f8a1a00a47ee80c6803b15f425880631dda185a00dc57d0aa617e42578983009a17442e9804700360074072863b0a1a10cc0f18f2f075e) (ReplayFast.packedGroup 6 0x123c01788fb09f212241eb800302a100be01885750a3200dc01740318036002427d848f20ba00be00181248037006c00b800f09da12bc0018009005e3e6c82e812e805f006c001897a805729fc289401b801215d400b84ed095e12cc001801b0a221834095802b005b001c01a402b8aea002400b84ed095e000c259801b0a2204ac0038357065e0014097830b10f2019c000401b802e13b400484af0aea40c400184fb09f2141c01683308007005c00485750036000c01585131f36173c2eb85c9005e199c47d402b8aea2664001c5750aa6000c72f84a12039000e2ac801b002e13c409182a10006243c0314003802e006c2788123054212240048d690aa6156401485751d62145c1eb8ffb0652029c386813f00061ea200dc5750036154c483832a8037005c00485751332144c7cd84fb005e026c1ab40178076005c0048185005624d403f803100363fea018c03b0061005e00b80330aa6266c01d80690aea3f840af804900ba207c463805309d20d6c6978d3500ea0e146f28d0e80a7005c0af802b1262134c04480091f6e0c3c02189728067005c2ba8033007600ac2ba8087030a24d479490b31ff500ee2ac80170aea00cc762827b1cd900ae00b8575007600ac2ac81150b7d01260af85ba805700ac413403b8aea00ec19285bb007b001431a403b802e3f8443b8324805700ac01a8575007616fc13890ba8077002400b8fb70aea00ac0198185008624ea019cfe11b1100ae01a80070aa6002401485fd002e3f84049806d1cbe02340198f1504f6057a00bc0091f6e131c03c802b002e0cec8178f14802f121c00b803180ba209a00bc0090aea3edc03c802b203a005c72f8de500920b2428b40178012121c01884c700123edc03c802b0aea16ec6b884871e52024c11784c90a1a12b401d89271bc2289409d836902fa005c03e8197006a0c6c3ca403b8a0a3edc6eb803d07aa209a015c5f71e8e13e47ce8553099200242ba8d890b7e0294015803b140a40e4098403b807613e41ab894f1f2e37843eb805280f3131c2648575026601e47ae901c80f3121c26384c90266024c004857501163c1c22140698b0232d402e8e6d104d01760048fb7005201740e284a10049017600480290bfa01a40e7805c80d300cc01a403d9a62134a019c0090052001c2ba8edd0942001426c8f4905e1002632f80790126197c258857500663e7430b8ed30ba2173c2e9800900d2081401e40338cbe12c42ba86170e8a002474180330b7d023619f8024810300244b94075826a34d2035c007000a40aa033c067072e0e0467b406786fe2a4a031c3291ff501761368ffa806715dc28685531f9e00cc0ab40578ab23fea023c6071ff500f62bb83cd208a229a00ec6070b92171c00c8fab0c1a15d44de40198e5a00647d180c100323e8c0038046803300f400e8005003213643f04019800e006201ec01d00320b0c16580070f9d007601f801d0ac2006400386070bc6183422e8dbb05861dbc3e58063007a1f1200cc01d000a011c30685610c0e17c422e85e3007e0b1c3b987e90fda1f9c00c89f506b6100c33a403f800a1f8a01ec40313ea03d41ad8674803b00f401f801d008d00fe01e84b3064a0ca482582451ad206140458523014a05a432c909b000e111c02b8150807b020c024803d007e181c2f88fa302a2266c6b4403d807e181c01e83250b9a12cc2e38617070e143c14d403f800a12ac023403d800a20a200ec005003a0c2c2548328803b0c9401e86070c1a158403a8fa306da001401f873f003900fe7d185610c1a1174303807506da00f401f401d821e00746798383151d00fe19280051ad2046402784bd017a2d54227886f0806017420c8150807b3af40bf402b8aa63e7427c808d00490006815830b007a2a440008c57023a00ac06b82a50e3d00f6815830b00020a9401f871f01ae00ae18580012056325c0158a9100ce0a945f787710b52309c4f586fd1cfa32ca015c30b000200ac01e806b025a21a2035d02b06160a440008c9718ae01ac59c88e50c621a2415282d880d73a0c7a78c890406027c3bc406786160004015cc4d054a1f4a009c045009200ac09440018002004c2c38ec280270284000c7a30e82011c185902b014637bc0d5800104a22a4403381cd2106004c0479073066e33bc1bb8cf480cf1e8c3a0830b2056028c76c8cd11bde02040d58cb313ae02a41038b390066019c035831d0762142c6b540a38e82011c43387a3061640ac0519027216a07ac04080a90442075c0aa82a08153068c3dd40a3a16a3b7a050cf691d4d027619482b3064902566548d510a4e34b2048ccab0a4234ba046c96f0942165a03cc5750ab239b41f88f3080eb17c42fb849a80bb118470b40098b9e27b40308ead0afa0024858851100ba01d47588647074a0dec1c886430c961e4c181405d80ba011448780810c9e089202ec3a5004a0e74337837b0c8d00960218679000a37c2004c6130afa01e4004850d042e0f3a004c0791dc201842e985cf0b8e17441d9857d040601a41a587b5212e187c31b805d0452149471a80251ea60024323866902f208da02ec20300ea017410980430c8a191c31f808d0cd221dc251864c811b04dc36e40798b9e27b4030857d00f2089c4d281d700ea243c0fe40798c2615f428683cf0afa01e203dc16f0c3501e6309850d078e)) (q (ReplayFast.packedGroup 6 0x7c41280110016049400c800d0c0a191c6e18001000e03240028de10415001632380051db20004038814304060874108861702b6004c0288b0316462bcc37e8b288017006400e80090652071400a8039104a004400f800b000a3b640038dbb004a1c2c4108593001d009600c86070b92001401c888d04dd005600c8001000e009c0264009800200bc0168039004a00240149013002900a600c801d004a0ca40048001000e00340058031042a00cc1ab90310c0a00a2019c059004900c64808024805b0064194802504d60c94006879f0c720112012c005007209ba005c00b064a0354455401d864a0ca412280610072007200fc001005d007614b827700b60ef200dc0010fa1004e53e8a73146e1bf4522401187fa3ea2003c0110031000600280190036004c000800702020074185806b00620064001882507fa315408e8a8e8037006c00f40219d8a006200fc01f0e5a00d4018802500d600040928a4d01ae00dc5dd8085011208ac016824304a203cc62c8c4518ba05dc60a809907ca0f846ff8c5300423c5c6284025808200640008025000e01ac0188125017a035c01d803f101e20147e481b10bbe100c20b803305061abc34685c50aba0b9201ac03d0069010622e8031025900f6000801f0e5a001c018812501ae206c01dc7f3031e1dfa01ac7e300d605b200fc06b0069006e003830a800301ac00c8007000a006c529803b09263f7c4c685cd0be200c418580030a1a010400f829d007a000454a838d19e101060208043151a0e3467a404386e60ddc548404199de2a2c1c08cea807b1a74410403b800a0c2c39680358062013a00dc035000e00c4002830b003500d607580188063169c758803110ce035c72f803502c100c60188e5f080d00c600c8dc3010601fc269801900760094002800709e200f40188805000211844074031800a001c1858030807b04a401dc07f02460a7409180051d62001c185891100d6277c3bf403980060062018d02b09ad00b60428dc080570d6c2a683988053001414740278926003200ac3290c2e029410f809c8023005400840198032209a011c0971bfd002619480230012174c14d802e804709b41328009028604040138065042600a4015861b00f618ec011864d06060eb476483d10c8e041433484db04721c22015c0091d62009a014c265000a3b3c19240278c26184477b905302c9002630985d300223b54194821b00120592011cfb7007a010a00ec72d0fb60b1c3f54019805a006200dc72d2056013a008c007005d003e01480948007000c2ac85750022003422e801d1e5a3dbc3038007001e171c2e4802b0c3214440df834306ae238401c801b0502008c013402f80e21cb2008c0110006155c4158e6c802315644b7400f801e378481c83b12061000e00888f5002215f428981cf1272000c2cf8005008e183401785f300361fa416080408053024428f851d1941006e001859f007500462ac89392076004400d893900ad004600280290ab224e40018ffb1e2200c443c830b0022315200dc01b12f10106001859f005e1f6201dc02f0f8d00e6001859f005e200a013c0270ee900de6f790b8806b01fc05b8ed4804b2d1c06f8984802b124400640139b861cb2008c7f10efa063c40c400d800e1f443068559104a009400680111cf225847b48025002a3fa4008803507fa017c1ad84671a51004609680370029003600a80370076412c4b08f69002a3fa40128291002637140968041007203a4008800d17fa0a9c1548cf50b1a328a020cba1001b0b0c006403b802a18242e3860d12c2142401d898308ed00ee01b812c802b0054012cdc50fc5005600a85310252009200ac0351ed225846e2803b0b06005201dc60d12c2007c0da4015802a00ec69a8d2106ee2b0201dc03b1a1e0e04551403b86e60e345564015802a01dc1548bf9181a0e14603401586d60db400a8170806b3da4410403388c20982009c9611ed202f430485cb0c1a173414e80130066200c2188fe90a1a00dc01a87c6806f243c1944035852a012a019c0130c12173405e829d0066050c01a8129017d00d601986090b9a02f414e85cb06261a9c3d384310686206c3e880711002178414980c512ce20941fd856f0872356c1e081891cd500ce0098609017a172c3bf8fdb1019004e00986090b9a02f414e87d08027030c396812d0652029c0094031857a08c2017c825005e009c2ac845d101a1fcc2ef80170c0e17241258e1b0f7a0d0c70886b71e7d00be01385590aea10dc24889b10aae077401781a909220e1a017c18b008100762ac801c804f15642ba8937000e11743f187d104fe009c2488607127220342e385c91c36165c01581bf1bc2083c1ab88e10efd009e00387d1004b0b0c396401b8af61eda00cc0051f11005e0028ec280133ab4309905300aa086c6b9818101023c6a001c0250006002400d85530a96005c01380191dc624e417c4019800a091c7bf87be802f005c00c4027805a006a012c2bd0005006e0018559104d006622e84f080070064002801b091e002424984890aea000c2e485130a2200ac1ab802507aa024c7fd8073004d000e00485750036123c01785130a2200ac1ab8003004b001c49c8de0800715d401785110012006c247802b06ae25a4289849300063fec039809300de00943748124805f006c2e780090bae) (q (ReplayFast.packedGroup 2 0x646e18813000e203400480050036000c4c3877e8007006435786bb0806002401f85ef02020084006845d10420d6c22082a90016000c412400b88061abc35d835b087e130c26286b10d9e1ad435686a30a9a0ff401585290736139c1a385890045002600c8027103500160048329003a071400a84a10072) (ReplayFast.packedGroup 0 0x30002005a001c001005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30740 : (runProg 6 (evenMask 217) (s30740,get4 s30740 0) p30740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u45 := (R (R (R (R (R Z5171 u20 20) u63 63) u84 84) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s30740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6700,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2083,(R (R Z7278 u75 75) u104 104),Z2083,Z2083⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z321 71),Z5612,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6827,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2269,Z7494,Z2269,Z2269⟩,Z3570⟩,⟨⟨Z546,Z6028,Z546,Z546⟩,⟨(R u29 Z1555 29),Z6925,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u121 Z2548 121),Z7791,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3873⟩,⟨⟨(R u71 Z745 71),(R (R Z6332 u80 80) u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1827 36),(R Z7078 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2825,Z4924⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),Z6732,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2167,Z7326,Z2167,Z2167⟩,Z3324⟩,⟨⟨(R u7 Z344 7),(R (R Z5746 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6861,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u45 Z2308 45),(R Z7613 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3653⟩,⟨⟨(R u28 Z566 28),(R Z6112 u80 80),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6963,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2623,Z7814,Z2623,Z2623⟩,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6428,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z7154,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2882,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5284 u63 63) u127 127),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z6766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,(R Z7430 u80 80),Z2213,Z2213⟩,Z3384⟩,⟨⟨Z453,(R (R Z5801 u63 63) u127 127),Z453,Z453⟩,⟨(R u28 Z1395 28),Z6880,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u45 Z2403 45),Z7672,(R u45 Z2403 45),(R u45 Z2403 45)⟩,Z3733⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z6192 u75 75),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1706,(R Z7017 u104 104),Z1706,Z1706⟩,⟨Z2659,(R Z7835 u104 104),Z2659,Z2659⟩,Z4828⟩,⟨⟨(R Z885 u20 20),Z6508,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1950 u46 46),(R (R Z7196 u75 75) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2940 57),(R (R Z5075 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5401,Z291,Z291⟩,⟨Z1206,Z6799,Z1206,Z1206⟩,⟨(R u36 Z2244 36),(R (R Z7463 u80 80) u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3475⟩,⟨⟨Z483,Z5960,Z483,Z483⟩,⟨(R u29 Z1459 29),Z6897,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7725 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3824⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6264,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1803,(R Z7053 u80 80),Z1803,Z1803⟩,(R (R u53 Z2740 53) u61 61),Z4886⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6620,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u7 Z1995 7),(R Z7240 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5154 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1082,Z6713,Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z7287 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R Z5624 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z6834 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,Z7535,Z2275,Z2275⟩,Z3585⟩,⟨⟨Z551,(R Z6044 u80 80),Z551,Z551⟩,⟨Z1585,(R Z6933 u80 80),Z1585,Z1585⟩,⟨(R u114 Z2598 114),Z7799,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3877⟩,⟨⟨Z762,Z6352,Z762,Z762⟩,⟨(R u36 Z1831 36),Z7114,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2832,Z4949⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5205,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R (R Z6749 u75 75) u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,(R Z7378 u104 104),Z2177,Z2177⟩,Z3337⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5754,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u28 Z1349 28),Z6866,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),(R Z7625 u104 104),(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),Z6128,(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6977 u104 104),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2638,(R Z7823 u104 104),Z2638,Z2638⟩,(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R u1 Z827 1),Z6448,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7164 u104 104),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2891,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z5310,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u71 Z1167 71),Z6778,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,(R Z7437 u80 80),Z2221,Z2221⟩,Z3390⟩,⟨⟨Z467,Z5845,Z467,Z467⟩,⟨(R u28 Z1401 28),(R Z6884 u75 75),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2434,(R Z7681 u104 104),Z2434,Z2434⟩,Z3739⟩,⟨⟨Z655,(R Z6212 u75 75),Z655,Z655⟩,⟨Z1743,Z7026,Z1743,Z1743⟩,⟨Z2665,(R Z7844 u104 104),Z2665,Z2665⟩,Z4849⟩,⟨⟨(R u114 Z897 114),Z6524,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1972 u104 104),(R (R Z7200 u75 75) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2955 121),(R (R Z5081 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5442 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1217,Z6805,Z1217,Z1217⟩,⟨Z2248,(R Z7470 u80 80),Z2248,Z2248⟩,Z3498⟩,⟨⟨Z487,Z5976,Z487,Z487⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6902 u75 75) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2481,Z7732,Z2481,Z2481⟩,Z3830⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6280,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7059,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u62 (R u53 Z2774 53) 62),Z4901⟩,⟨⟨Z961,Z6644,Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z7247 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57),(R (R Z5118 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5163 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z6718,Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z7293 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5651 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z6852,Z1288,Z1288⟩,⟨Z2284,(R Z7558 u104 104),Z2284,Z2284⟩,Z3611⟩,⟨⟨Z555,Z6060,Z555,Z555⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6939 u80 80),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7803 u104 104),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z4734⟩,⟨⟨Z777,Z6380,Z777,Z777⟩,⟨(R u36 Z1835 36),(R Z7123 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2858,Z4963⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5237,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z6756 u75 75),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z7392,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3355⟩,⟨⟨(R u65 Z418 65),Z5772,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z6870,Z1378,Z1378⟩,⟨(R u126 Z2388 126),Z7639,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3708⟩,⟨⟨Z599,(R Z6152 u104 104),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z6987 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7827,Z2647,Z2647⟩,Z4774⟩,⟨⟨(R u65 Z847 65),Z6468,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z7173 u75 75) u80 80),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2908,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5326 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1174 71),(R Z6786 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,(R Z7453 u80 80),Z2236,Z2236⟩,Z3428⟩,⟨⟨Z473,(R (R Z5852 u63 63) u127 127),Z473,Z473⟩,⟨(R u28 Z1410 28),Z6888,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2452 u127 127),Z7701,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3760⟩,⟨⟨Z663,(R Z6228 u75 75),Z663,Z663⟩,⟨Z1756,Z7033,Z1756,Z1756⟩,⟨(R u36 Z2683 36),(R Z7848 u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u114 Z909 114),Z6576,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1977,(R Z7214 u75 75),Z1977,Z1977⟩,(R u121 Z2959 121),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5480 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1228,Z6812,Z1228,Z1228⟩,⟨Z2252,(R Z7477 u80 80),Z2252,Z2252⟩,Z3531⟩,⟨⟨Z491,Z5996,Z491,Z491⟩,⟨(R u62 Z1513 62),(R Z6911 u75 75),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7775,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3858⟩,⟨⟨(R u7 Z713 7),(R Z6296 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1819 36),Z7064,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z2787 62),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6664,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z7265 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121),(R (R Z5125 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5176 u20 20) u84 84),Z35,Z35⟩,⟨Z1109,Z6725,Z1109,Z1109⟩,⟨Z2160,(R Z7300 u80 80),Z2160,Z2160⟩,Z3318⟩,⟨⟨(R u7 Z340 7),(R (R Z5716 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,Z6857,Z1322,Z1322⟩,⟨Z2291,Z7605,Z2291,Z2291⟩,Z3645⟩,⟨⟨(R u28 Z560 28),(R Z6084 u104 104),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1612 28),(R Z6944 u80 80),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7810 u104 104),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z782,Z6408,Z782,Z782⟩,⟨(R u36 Z1839 36),Z7146,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R (R Z2875 u117 117) u127 127),Z5010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5266,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z6760 u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z7414 u80 80),Z2196,Z2196⟩,Z3375⟩,⟨⟨(R u65 Z431 65),Z5786,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z6876 u104 104),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u126 Z2394 126),Z7665,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3715⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R (R Z6176 u75 75) u80 80),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,⟨(R u65 Z1700 65),Z7005,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z7831,Z2655,Z2655⟩,Z4797⟩,⟨⟨(R u65 Z854 65),Z6484,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z7190 u75 75) u80 80),Z1931,Z1931⟩,(R Z2926 u128 128),(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z5372 u63 63) u127 127),Z287,Z287⟩,⟨Z1197,(R Z6790 u80 80),Z1197,Z1197⟩,⟨(R Z2240 u75 75),(R Z7458 u80 80),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3470⟩,⟨⟨Z479,(R Z5886 u75 75),Z479,Z479⟩,⟨(R u28 (R Z1418 u20 20) 28),Z6893,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2461,(R Z7713 u104 104),Z2461,Z2461⟩,Z3789⟩,⟨⟨Z683,Z6244,Z683,Z683⟩,⟨Z1765,(R Z7045 u75 75),Z1765,Z1765⟩,(R u114 Z2703 114),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z935,Z6592,Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z7226 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121),(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5508 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),Z6821,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2258,(R (R Z7482 u80 80) u104 104),Z2258,Z2258⟩,Z3550⟩,⟨⟨(R Z515 u3 3),(R Z6012 u104 104),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u62 Z1519 62),Z6918,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7783,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3862⟩,⟨⟨(R u7 Z720 7),(R Z6316 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1823 36),(R Z7073 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2813 126),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z6680 u104 104),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u36 Z2042 36),(R Z7271 u75 75),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3059 121),(R (R Z5141 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5148 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z6704,Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R Z7283 u75 75) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z322 71),Z5615,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6828,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2271,(R Z7496 u104 104),Z2271,Z2271⟩,Z3581⟩,⟨⟨Z547,Z6032,Z547,Z547⟩,⟨Z1558,(R Z6927 u104 104),Z1558,Z1558⟩,⟨(R u114 Z2589 114),Z7792,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3874⟩,⟨⟨(R u71 Z746 71),(R Z6340 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1828 36),(R Z7080 u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u53 Z2826 53),Z4934⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5190 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R Z6733 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,(R Z7327 u104 104),Z2171,Z2171⟩,Z3326⟩,⟨⟨(R u71 Z361 71),Z5750,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z6862,Z1341,Z1341⟩,⟨(R u45 Z2310 45),Z7614,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3656⟩,⟨⟨Z587,Z6116,Z587,Z587⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6966 u104 104),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2626,Z7817,Z2626,Z2626⟩,(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6432 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z7157,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,Z2884,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5296,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u71 Z1161 71),Z6767,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2216,(R Z7433 u80 80),Z2216,Z2216⟩,Z3385⟩,⟨⟨Z456,(R (R Z5810 u63 63) u127 127),Z456,Z456⟩,⟨(R u28 Z1397 28),Z6881,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2406,(R Z7673 u104 104),Z2406,Z2406⟩,Z3735⟩,⟨⟨Z652,(R Z6200 u75 75),Z652,Z652⟩,⟨Z1712,Z7018,Z1712,Z1712⟩,⟨Z2660,(R Z7836 u104 104),Z2660,Z2660⟩,Z4829⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z6512,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1957,(R (R (R Z7197 u75 75) u80 80) u104 104),Z1957,Z1957⟩,(R u57 Z2941 57),(R (R Z5077 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5402 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1207 u20 20),Z6800,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2245,(R Z7464 u80 80),Z2245,Z2245⟩,Z3488⟩,⟨⟨Z484,(R Z5964 u75 75),Z484,Z484⟩,⟨(R u29 Z1461 29),Z6898,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7726 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3825⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6268,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1805,Z7054,Z1805,Z1805⟩,(R (R u53 Z2741 53) u61 61),Z4887⟩,⟨⟨(R Z943 u3 3),Z6628,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1996 7),(R Z7241 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5155 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z6714 u75 75),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z7288 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5636,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1276 121),Z6848,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2278,(R Z7547 u104 104),Z2278,Z2278⟩,Z3586⟩,⟨⟨(R u28 Z552 28),Z6048,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6934 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u114 Z2599 114),Z7800,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3878⟩,⟨⟨Z770,Z6360,Z770,Z770⟩,⟨(R u36 Z1832 36),Z7117,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u53 Z2837 53),Z4950⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5207 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z6751 u75 75),Z1129,Z1129⟩,⟨Z2180,Z7382,Z2180,Z2180⟩,Z3351⟩,⟨⟨Z387,Z5759,Z387,Z387⟩,⟨Z1352,Z6867,Z1352,Z1352⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),(R Z7626 u104 104),(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z6136,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1659,Z6978,Z1659,Z1659⟩,⟨Z2643,(R Z7824 u104 104),Z2643,Z2643⟩,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z6452,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7166 u104 104),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2897,(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5311 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z6780 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,(R (R Z7439 u80 80) u104 104),Z2223,Z2223⟩,Z3422⟩,⟨⟨Z469,(R (R Z5846 u63 63) u127 127),Z469,Z469⟩,⟨(R u28 Z1404 28),Z6885,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7683,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3756⟩,⟨⟨Z657,(R (R Z6216 u75 75) u104 104),Z657,Z657⟩,⟨(R u114 Z1744 114),(R Z7029 u104 104),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2666,(R Z7845 u104 104),Z2666,Z2666⟩,Z4850⟩,⟨⟨(R u114 Z899 114),Z6528,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1973 u104 104),(R (R Z7201 u75 75) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2956 121),(R (R Z5083 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5455,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1222,Z6806,Z1222,Z1222⟩,⟨Z2249,(R Z7471 u80 80),Z2249,Z2249⟩,Z3501⟩,⟨⟨Z488,Z5980,Z488,Z488⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6903 u75 75),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7769,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3831⟩,⟨⟨Z705,Z6284,Z705,Z705⟩,⟨(R (R Z1815 u67 67) u100 100),Z7060,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u62 (R u53 Z2780 53) 62),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6648,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),(R Z7257 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57),(R (R Z5120 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z6719,Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z7294 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5652 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1300 28),Z6854,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2287,Z7563,Z2287,Z2287⟩,Z3613⟩,⟨⟨(R u28 Z556 28),Z6068,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1606,(R Z6940 u80 80),Z1606,Z1606⟩,⟨(R (R u114 Z2608 114) u122 122),Z7806,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z4736⟩,⟨⟨Z779,Z6392,Z779,Z779⟩,⟨(R u36 Z1836 36),Z7126,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5245,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z6757 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z7396,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3357⟩,⟨⟨(R u65 Z421 65),(R (R Z5773 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z6872,Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z7656,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3710⟩,⟨⟨(R u45 Z606 45),Z6160,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u65 Z1694 65),Z6988,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z7828,Z2649,Z2649⟩,Z4781⟩,⟨⟨(R u65 Z849 65),Z6472,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z7175 u75 75),Z1924,Z1924⟩,Z2911,(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5342,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1175 71),(R Z6787 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2237 u75 75),(R Z7454 u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3430⟩,⟨⟨Z476,(R (R Z5867 u63 63) u127 127),Z476,Z476⟩,⟨(R u28 Z1413 28),Z6889,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7705,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3761⟩,⟨⟨Z664,(R Z6232 u75 75),Z664,Z664⟩,⟨(R u114 Z1757 114),Z7034,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2693 114),Z7849,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z4859⟩,⟨⟨(R u114 Z910 114),Z6580,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u7 Z1981 7),(R Z7215 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2960 121),(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5492,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R Z6813 u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2253 36),(R (R Z7479 u80 80) u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3545⟩,⟨⟨Z492,Z6000,Z492,Z492⟩,⟨(R u62 Z1515 62),(R (R Z6912 u75 75) u104 104),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7777 u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3859⟩,⟨⟨(R u7 Z714 7),(R Z6300 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1820 36),Z7066,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u62 Z2792 62),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),Z6668,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2024 u104 104),(R Z7266 u75 75),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z3047 121),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z6726 u104 104),Z1114,Z1114⟩,⟨(R Z2162 u46 46),(R (R Z7302 u80 80) u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3319⟩,⟨⟨(R u7 Z341 7),(R (R Z5724 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z6858 u104 104),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2292 u100 100),(R Z7607 u104 104),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3647⟩,⟨⟨(R u28 Z562 28),Z6092,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1614,Z6946,Z1614,Z1614⟩,⟨Z2613,(R Z7811 u104 104),Z2613,Z2613⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z783,Z6416,Z783,Z783⟩,⟨(R u36 Z1843 36),(R Z7147 u104 104),(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R Z2876 u127 127),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5267 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z6761 u75 75),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z7415 u80 80),Z2198,Z2198⟩,Z3376⟩,⟨⟨(R Z436 u75 75),(R (R Z5787 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z6877 u104 104),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2396 u109 109),(R Z7668 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3716⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6180 u75 75),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u65 Z1701 65),Z7009,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z7832,Z2656,Z2656⟩,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6488,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R (R Z7193 u75 75) u80 80),Z1937,Z1937⟩,(R (R Z2928 u104 104) u128 128),(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨Z288,Z5380,Z288,Z288⟩,⟨Z1198,(R Z6791 u80 80),Z1198,Z1198⟩,⟨(R Z2241 u75 75),(R Z7459 u80 80),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3471⟩,⟨⟨Z480,Z5930,Z480,Z480⟩,⟨(R u28 (R Z1419 u20 20) 28),Z6894,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2463,Z7714,Z2463,Z2463⟩,Z3801⟩,⟨⟨Z685,Z6248,Z685,Z685⟩,⟨(R u36 Z1773 36),(R Z7046 u75 75),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2717 u84 84) u100 100),Z4869⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6596,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u7 Z1990 7),(R Z7227 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5605,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u84 84),Z6822,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u36 Z2259 36),(R Z7483 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3551⟩,⟨⟨(R Z517 u3 3),Z6016,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u62 Z1520 62),Z6919,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7787 u104 104),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3863⟩,⟨⟨(R u7 Z722 7),(R Z6320 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1824 36),(R Z7074 u80 80),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 (R u114 Z2815 114) 126),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6684 u104 104),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2044,(R (R Z7273 u75 75) u104 104),Z2044,Z2044⟩,(R u121 Z3060 121),(R (R Z5143 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5150 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,Z6708,Z1077,Z1077⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z7285 u75 75) u104 104),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,Z3105⟩,⟨⟨(R u71 Z330 71),(R (R Z5616 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z6831,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2272,Z7508,Z2272,Z2272⟩,Z3582⟩,⟨⟨Z548,(R Z6036 u75 75),Z548,Z548⟩,⟨(R Z1578 u63 63),Z6928,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u114 Z2590 114),Z7793,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3875⟩,⟨⟨(R u71 Z751 71),(R Z6344 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1829 36),Z7107,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u53 Z2828 53),Z4935⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),Z6744,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2173,Z7339,Z2173,Z2173⟩,Z3328⟩,⟨⟨(R u71 Z363 71),(R (R Z5751 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1346 28),(R Z6864 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u45 Z2313 45),Z7622,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3671⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),Z6120,(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6971,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2631,Z7821,Z2631,Z2631⟩,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z6436,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z7158 u104 104),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,Z2885,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z5297 u63 63) u127 127),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u71 Z1163 71),(R Z6774 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2217,(R Z7435 u80 80),Z2217,Z2217⟩,Z3386⟩,⟨⟨Z457,(R (R Z5815 u63 63) u127 127),Z457,Z457⟩,⟨(R u28 Z1398 28),Z6882,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2408,(R Z7678 u104 104),Z2408,Z2408⟩,Z3737⟩,⟨⟨Z653,(R Z6204 u75 75),Z653,Z653⟩,⟨(R u36 Z1723 36),Z7021,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2661,Z7838,Z2661,Z2661⟩,Z4836⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z6516 u104 104),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1968,(R (R Z7198 u75 75) u80 80),Z1968,Z1968⟩,(R (R u57 Z2948 57) u61 61),(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5416 u63 63) u127 127),Z293,Z293⟩,⟨Z1210,(R Z6801 u104 104),Z1210,Z1210⟩,⟨Z2246,(R Z7465 u80 80),Z2246,Z2246⟩,Z3489⟩,⟨⟨Z485,Z5968,Z485,Z485⟩,⟨(R (R u29 Z1469 29) u61 61),Z6899,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R Z2479 u64 64),Z7728,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3827⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6272,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1808,Z7055,Z1808,Z1808⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z954,Z6632,Z954,Z954⟩,⟨(R u7 Z1997 7),(R (R Z7243 u75 75) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R (R Z5116 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z6715,Z1089,Z1089⟩,⟨(R u121 Z2119 121),(R Z7289 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z334,(R (R Z5637 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1277 121),Z6849,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z7548,Z2280,Z2280⟩,Z3589⟩,⟨⟨Z553,Z6052,Z553,Z553⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6937 u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u114 Z2602 114),Z7801,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3881⟩,⟨⟨Z771,Z6368,Z771,Z771⟩,⟨(R u36 Z1833 36),Z7120,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2850 u63 63),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5219,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z6752 u75 75),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),(R Z7388 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R (R Z5760 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z6868,Z1358,Z1358⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7628,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),Z6144,(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z6981,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z7825 u104 104),Z2645,Z2645⟩,(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6460,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z7167,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R Z2899 u64 64),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨Z262,(R (R Z5312 u63 63) u127 127),Z262,Z262⟩,⟨(R u71 Z1171 71),(R Z6784 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,(R Z7440 u80 80),Z2226,Z2226⟩,Z3425⟩,⟨⟨Z470,Z5850,Z470,Z470⟩,⟨(R u28 Z1406 28),(R Z6886 u80 80),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7684,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3758⟩,⟨⟨Z658,(R Z6220 u75 75),Z658,Z658⟩,⟨(R u114 Z1746 114),(R Z7030 u104 104),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u36 Z2672 36),(R Z7846 u104 104),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4852⟩,⟨⟨Z907,Z6532,Z907,Z907⟩,⟨(R Z1974 u104 104),(R Z7203 u75 75),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2957 121),(R (R Z5085 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5463 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1223,Z6810,Z1223,Z1223⟩,⟨(R u36 Z2250 36),(R Z7472 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3503⟩,⟨⟨Z489,Z5984,Z489,Z489⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6909 u75 75),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7771 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3833⟩,⟨⟨(R u7 Z707 7),Z6288,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7061,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6652,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z7260 u75 75) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57),(R (R Z5122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5173 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,Z6723,Z1106,Z1106⟩,⟨(R Z2157 u46 46),(R Z7298 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z338 7),Z5714,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1302 28),Z6855,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2289 u100 100),Z7574,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3620⟩,⟨⟨Z557,Z6076,Z557,Z557⟩,⟨Z1608,(R (R Z6941 u80 80) u104 104),Z1608,Z1608⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7808 u104 104),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z4740⟩,⟨⟨Z780,Z6400,Z780,Z780⟩,⟨(R u36 Z1837 36),Z7127,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z2873 u117 117) u127 127),Z4989⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5246 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z6758 u75 75),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),(R Z7398 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3372⟩,⟨⟨(R u65 Z422 65),Z5781,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6874 u104 104),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u126 Z2391 126),Z7661,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3712⟩,⟨⟨(R u45 (R u29 Z609 29) 45),Z6168,(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,⟨(R u65 Z1695 65),Z6990,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z7829,Z2651,Z2651⟩,Z4788⟩,⟨⟨(R u65 Z851 65),(R Z6476 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z7179 u75 75),Z1925,Z1925⟩,Z2917,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5351 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1182,(R (R Z6788 u80 80) u104 104),Z1182,Z1182⟩,⟨(R Z2238 u75 75),(R (R Z7456 u80 80) u104 104),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3456⟩,⟨⟨Z477,(R (R Z5868 u63 63) u127 127),Z477,Z477⟩,⟨(R u28 (R Z1415 u20 20) 28),Z6890,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2454,(R Z7707 u104 104),Z2454,Z2454⟩,Z3762⟩,⟨⟨Z666,(R Z6236 u80 80),Z666,Z666⟩,⟨(R u114 Z1758 114),(R (R Z7038 u75 75) u80 80),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2694 114),Z7851,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4861⟩,⟨⟨(R Z911 u84 84),(R Z6584 u104 104),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1984 7),(R Z7221 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5502 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u84 84),Z6814,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u36 Z2256 36),(R (R Z7480 u80 80) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3547⟩,⟨⟨Z503,Z6004,Z503,Z503⟩,⟨(R u62 Z1516 62),(R Z6915 u75 75),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2507,Z7778,Z2507,Z2507⟩,Z3860⟩,⟨⟨(R u7 Z716 7),(R Z6304 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1821 36),(R Z7068 u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u126 (R u114 Z2809 114) 126),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u29 Z1025 29),Z6672,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u36 Z2035 36),(R (R Z7267 u75 75) u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z3048 121),(R (R Z5138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5184 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,Z6730,Z1115,Z1115⟩,⟨Z2164,(R Z7303 u80 80),Z2164,Z2164⟩,Z3320⟩,⟨⟨(R u7 Z342 7),Z5736,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6859,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2293 u100 100),Z7608,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3649⟩,⟨⟨(R u28 Z563 28),Z6100,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1617 28),Z6947,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2619,Z7812,Z2619,Z2619⟩,(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z784,Z6420,Z784,Z784⟩,⟨Z1871,Z7149,Z1871,Z1871⟩,(R (R Z2877 u117 117) u127 127),Z5016⟩⟩,⟨⟨⟨Z141,Z5275,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z6763 u75 75),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R (R Z7418 u80 80) u104 104),Z2207,Z2207⟩,Z3378⟩,⟨⟨Z440,(R (R Z5788 u63 63) u127 127),Z440,Z440⟩,⟨(R (R Z1392 u75 75) u92 92),Z6878,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2401,Z7669,Z2401,Z2401⟩,Z3718⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z6184 u75 75),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R Z7011 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z7833 u104 104),Z2657,Z2657⟩,Z4802⟩,⟨⟨Z859,Z6492,Z859,Z859⟩,⟨(R Z1945 u46 46),(R (R Z7194 u75 75) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z2929 u104 104) u128 128),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z5381 u63 63) u127 127),Z289,Z289⟩,⟨(R Z1203 u20 20),(R Z6792 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,(R Z7460 u80 80),Z2242,Z2242⟩,Z3472⟩,⟨⟨Z481,Z5942,Z481,Z481⟩,⟨(R u28 (R Z1420 u20 20) 28),Z6895,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2472,Z7717,Z2472,Z2472⟩,Z3806⟩,⟨⟨Z687,Z6252,Z687,Z687⟩,⟨(R Z1791 u3 3),(R (R Z7048 u75 75) u104 104),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u53 Z2726 53),Z4874⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6600,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u7 Z1992 7),(R Z7231 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5608,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1235,(R Z6824 u104 104),Z1235,Z1235⟩,⟨(R u36 Z2260 36),(R Z7484 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3564⟩,⟨⟨(R Z518 u3 3),Z6020,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1553,Z6923,Z1553,Z1553⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7788 u104 104),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z6324 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1825 36),(R Z7075 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 (R u114 Z2816 114) 126),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6688 u104 104),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u36 Z2047 36),(R Z7274 u75 75),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3071,(R (R Z5145 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5152 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,Z6712,Z1079,Z1079⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z7286 u75 75) u104 104),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z331 71),Z5623,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z6832,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z7518,Z2274,Z2274⟩,Z3583⟩,⟨⟨(R u28 Z549 28),Z6040,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1584,(R Z6932 u80 80),Z1584,Z1584⟩,⟨(R u114 Z2596 114),(R Z7798 u104 104),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3876⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z6348 u80 80),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u36 Z1830 36),Z7111,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u53 Z2829 53),Z4939⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R Z6748 u75 75),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2175,Z7366,Z2175,Z2175⟩,Z3335⟩,⟨⟨(R u71 Z366 71),(R (R Z5752 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1347 28),Z6865,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),(R Z7623 u104 104),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3674⟩,⟨⟨(R (R Z594 u75 75) u80 80),Z6124,(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6974,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2632,Z7822,Z2632,Z2632⟩,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u1 Z825 1),Z6440,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,(R Z7163 u104 104),Z1898,Z1898⟩,Z2888,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z5306 u63 63) u127 127),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u71 Z1165 71),Z6775,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2220,(R Z7436 u80 80),Z2220,Z2220⟩,Z3388⟩,⟨⟨Z459,(R (R Z5816 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 Z1400 28),Z6883,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2432,(R Z7680 u104 104),Z2432,Z2432⟩,Z3738⟩,⟨⟨Z654,(R Z6208 u75 75),Z654,Z654⟩,⟨(R u36 Z1727 36),(R Z7022 u104 104),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2663,(R Z7843 u104 104),Z2663,Z2663⟩,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R (R Z890 u20 20) u50 50),Z6520,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1971 u104 104),(R (R Z7199 u75 75) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2954 121),(R (R Z5079 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5417 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1212,Z6802,Z1212,Z1212⟩,⟨(R u36 Z2247 36),(R (R Z7469 u80 80) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3495⟩,⟨⟨Z486,(R Z5972 u80 80),Z486,Z486⟩,⟨(R (R u29 Z1472 29) u61 61),Z6900,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7729,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3829⟩,⟨⟨(R Z703 u94 94),(R Z6276 u104 104),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7057,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2772,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z958,(R Z6636 u104 104),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z7246 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57),(R (R Z5117 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5158 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R Z6716 u80 80),Z1098,Z1098⟩,⟨(R u121 Z2123 121),(R Z7290 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z5646 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u93 93),(R Z6851 u104 104),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2281,(R Z7557 u104 104),Z2281,Z2281⟩,Z3595⟩,⟨⟨(R u28 Z554 28),Z6056,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6938 u80 80),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u114 Z2605 114),Z7802,(R u114 Z2605 114),(R u114 Z2605 114)⟩,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z774,Z6376,Z774,Z774⟩,⟨(R u36 Z1834 36),Z7121,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2857,Z4955⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5221 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z6755 u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),(R Z7390 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3353⟩,⟨⟨(R u1 Z398 1),Z5769,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,(R Z6869 u104 104),Z1359,Z1359⟩,⟨(R u126 Z2386 126),Z7636,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z6148,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),Z6985,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z7826 u104 104),Z2646,Z2646⟩,Z4769⟩,⟨⟨(R u65 Z845 65),Z6464,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7170,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R Z2904 u64 64),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,Z5324,Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z6785 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,(R Z7443 u80 80),Z2232,Z2232⟩,Z3427⟩,⟨⟨Z472,(R (R Z5851 u63 63) u127 127),Z472,Z472⟩,⟨(R u28 Z1407 28),Z6887,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7700 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3759⟩,⟨⟨Z660,(R Z6224 u75 75),Z660,Z660⟩,⟨(R u114 Z1755 114),Z7032,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u36 Z2674 36),(R Z7847 u104 104),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4856⟩,⟨⟨(R u114 Z908 114),Z6572,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1976 u104 104),(R Z7209 u75 75),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2958 121),(R (R Z5086 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5472 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1224,Z6811,Z1224,Z1224⟩,⟨(R u36 Z2251 36),(R Z7473 u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3505⟩,⟨⟨Z490,Z5988,Z490,Z490⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6910 u75 75),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7772,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3854⟩,⟨⟨(R u7 Z710 7),Z6292,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u67 67),(R Z7063 u104 104),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u62 Z2786 62),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6656 u104 104),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2022 71),(R Z7261 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3034 57),(R (R Z5124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5175 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z6724,Z1108,Z1108⟩,⟨(R Z2159 u46 46),(R Z7299 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨(R u7 Z339 7),Z5715,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1313,Z6856,Z1313,Z1313⟩,⟨(R Z2290 u100 100),Z7601,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3642⟩,⟨⟨(R u28 Z558 28),Z6080,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1611 28),(R Z6942 u80 80),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7809 u104 104),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z4749⟩,⟨⟨Z781,Z6404,Z781,Z781⟩,⟨(R u36 Z1838 36),Z7145,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2874 u117 117),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5265,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R Z6759 u75 75) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z7411 u80 80),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u65 Z430 65),(R (R Z5782 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u92 92),(R Z6875 u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),(R Z7662 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3713⟩,⟨⟨(R u45 (R u29 Z615 29) 45),(R Z6172 u75 75),(R u45 (R u29 Z615 29) 45),(R u45 (R u29 Z615 29) 45)⟩,⟨(R u65 Z1698 65),Z6991,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z7830,Z2652,Z2652⟩,Z4789⟩,⟨⟨(R u65 Z853 65),Z6480,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R (R Z7189 u75 75) u80 80),Z1928,Z1928⟩,(R (R Z2925 u104 104) u128 128),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5370,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1186,(R Z6789 u80 80),Z1186,Z1186⟩,⟨(R Z2239 u75 75),(R Z7457 u80 80),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3469⟩,⟨⟨Z478,(R (R Z5872 u63 63) u127 127),Z478,Z478⟩,⟨(R u28 Z1417 28),Z6892,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2459,Z7708,Z2459,Z2459⟩,Z3763⟩,⟨⟨(R Z675 u46 46),Z6240,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1760 u100 100),(R Z7044 u75 75),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2697,Z4866⟩,⟨⟨Z917,Z6588,Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z7223 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5507 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),Z6817,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u36 Z2257 36),(R (R Z7481 u80 80) u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3548⟩,⟨⟨(R Z514 u3 3),Z6008,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u62 Z1518 62),(R Z6917 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7780,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z6308 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1822 36),(R Z7069 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2812 126),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z6676 u104 104),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u36 Z2041 36),(R Z7268 u75 75),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3058 121),(R (R Z5139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5185 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R Z6731 u75 75),Z1118,Z1118⟩,⟨Z2166,Z7324,Z2166,Z2166⟩,Z3322⟩,⟨⟨(R u7 Z343 7),(R (R Z5737 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6860,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2294 u100 100),Z7612,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3651⟩,⟨⟨(R u28 Z565 28),(R Z6104 u75 75),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1623 28),Z6955,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2620,Z7813,Z2620,Z2620⟩,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z811,Z6424,Z811,Z811⟩,⟨(R u45 Z1876 45),(R Z7153 u104 104),(R u45 Z1876 45),(R u45 Z1876 45)⟩,Z2878,Z5019⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5276 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u7 Z1149 7),(R Z6764 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,(R Z7423 u80 80),Z2210,Z2210⟩,Z3382⟩,⟨⟨Z452,Z5800,Z452,Z452⟩,⟨(R Z1393 u75 75),Z6879,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u45 Z2402 45),Z7671,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3719⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z6188 u75 75),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1704 65),Z7014,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7834 u104 104),Z2658,Z2658⟩,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z864,Z6500,Z864,Z864⟩,⟨(R Z1948 u46 46),(R (R Z7195 u75 75) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2930 u104 104) u128 128),(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5389 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1205 u20 20),Z6794,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2243,(R Z7461 u80 80),Z2243,Z2243⟩,Z3473⟩,⟨⟨Z482,Z5956,Z482,Z482⟩,⟨(R u29 Z1450 29),(R Z6896 u104 104),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7723 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3823⟩,⟨⟨Z696,Z6260,Z696,Z696⟩,⟨Z1802,(R Z7051 u75 75),Z1802,Z1802⟩,(R u53 Z2735 53),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6612 u104 104),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u7 Z1993 7),(R Z7237 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5610,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z6825,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2262 36),(R Z7486 u80 80),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3566⟩,⟨⟨(R Z519 u3 3),Z6024,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u29 Z1554 29),Z6924,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u121 Z2547 121),(R Z7789 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z6328 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1826 36),(R (R Z7077 u80 80) u104 104),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u126 Z2818 126),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6692,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2054,(R Z7277 u75 75),Z2054,Z2054⟩,(R u28 Z3080 28),(R (R Z5146 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30740 ok30740)
