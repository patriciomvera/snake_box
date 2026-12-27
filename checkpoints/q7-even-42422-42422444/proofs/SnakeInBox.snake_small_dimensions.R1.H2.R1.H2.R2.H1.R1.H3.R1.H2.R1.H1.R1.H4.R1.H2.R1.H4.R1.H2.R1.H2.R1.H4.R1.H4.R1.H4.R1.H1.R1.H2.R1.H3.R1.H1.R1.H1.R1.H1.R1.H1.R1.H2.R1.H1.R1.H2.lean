import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 1071939184618553364) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 1035922479409578028) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974708232082422267924) (lf 1130491477332590612) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 100062672109592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134153036538004) (lf 123157516910646) (lf 134153036538004) (lf 134153036538004)) (node (lf 1117015867454570708) (lf 1130507971215212582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3383707) (lf 1071978770393186374) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 7010438362724686807048) (lf 7181492323) (lf 7181492323)) (lf 3424565))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1116985074618548264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 1035953265735155812) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192058063) (lf 1071961174851436564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647179) (lf 117656804737110) (lf 647179) (lf 647179)) (node (lf 90673421238059478307602444) (lf 116560312827956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106488855) (lf 1130500273559961622) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 972874282441244708) (lf 8121032793) (lf 8121032793))) (node (node (lf 47832447000599) (lf 112157300195352) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421737) (lf 1008906379203444790) (lf 3691421737) (lf 3691421737)) (node (lf 6510321693) (lf 1130525563669954602) (lf 6510321693) (lf 6510321693)) (lf 3260687)) (node (node (lf 6936696433977169445004) (lf 125354795368476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 1071953477464621064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309887))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 1130494775062216712) (lf 6376005711) (lf 6376005711)) (node (lf 140753663541424) (lf 7010483406417541988374) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5435957261) (lf 1008898681950502936) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 8265096207105371308084) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 1130512368456482842) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105589) (lf 1071961176059396134) (lf 2105589) (lf 2105589))) (node (node (lf 1677910037) (lf 1080987063388209176) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115755) (lf 8265096210403906191418) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338079) (lf 138001460822078) (lf 6510338079) (lf 6510338079)) (lf 3375389)) (node (node (lf 6375858207) (lf 8855401011470265925660) (lf 6375858207) (lf 6375858207)) (node (lf 15369543813) (lf 8486529206778466173004) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (lf 3244369))) (node (node (node (lf 79790579942186610048679940) (lf 196615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 8265096202707324796972) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396716473473078755344) (lf 720652914045222924) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023651) (lf 7969714100451206758426) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1080958476085461016) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 9150611980239078457396) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882073) (lf 999887086058979360) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018097) (lf 7969885257028256448574) (lf 17249018097) (lf 17249018097))) (node (node (lf 32437673631771) (lf 7895963154052764991516) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 116561923440716) (lf 4094074925) (lf 4094074925)) (node (lf 53332689952801) (lf 138003608223824) (lf 53332689952801) (lf 53332689952801)) (lf 3326247)) (node (node (lf 53328528777233) (lf 98967321215016) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430101703) (lf 8486511196778003169364) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 765688909446594572) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 29140078338083) (lf 8265060171711282511912) (lf 29140078338083) (lf 29140078338083)) (node (lf 7181262915) (lf 9150621006130030886998) (lf 7181262915) (lf 7181262915)) (node (lf 7584194637) (lf 720657309608706068) (lf 7584194637) (lf 7584194637))) (node (node (lf 95118293049477) (lf 918836583665713159) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266125508770) (lf 9150666019036560490540) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307530389) (lf 1130500273425743892) (lf 119311307530389) (lf 119311307530389)) (node (lf 974935) (lf 882793493264105504) (lf 974935) (lf 974935))) (node (node (lf 99516339626117) (lf 1035930175722176536) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309031) (lf 131953610063926) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154291384394) (lf 1130522264866586662) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3260681) (lf 999917870841004112) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025429) (lf 8486322014807327686684) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819284126) (lf 136353804124246) (lf 12819284126) (lf 12819284126)) (node (lf 15504007363) (lf 7010483398720960593928) (lf 15504007363) (lf 15504007363)) (lf 3211577))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 7822230229749414133804) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827939107644646129676) (lf 1117018059967381604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108085454) (lf 909808493958610964) (lf 16108085454) (lf 16108085454))) (node (node (lf 81605370723245044590002182) (lf 10469212184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 126455917625396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 137998776270870) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284696) (lf 999903577189629988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84023517546408279848181766) (lf 1026937269984591896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623145) (lf 1035927976967716918) (lf 8120623145) (lf 8120623145)) (node (lf 15101305045) (lf 1130512369932877872) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 136349911810076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 134156258156770) (lf 972852293282758664) (lf 134156258156770) (lf 134156258156770)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 125355869110316) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 1130512367248523272) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8191102048734865047574) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 1080956277062172696) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 8855392017465150701620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 137999044902938) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 7969786166841337839658) (lf 2007277) (lf 2007277))) (node (node (lf 1677910025) (lf 1117018059967332376) (lf 1677910025) (lf 1677910025)) (node (lf 11584834534455803985946) (lf 8265105217603160948794) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376054863) (lf 138004682801220) (lf 6376054863) (lf 6376054863)) (lf 3178785)) (node (node (lf 14966595743) (lf 8855446047466539712540) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1035940071595622476) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 666609717644263436) (lf 135805189808295) (lf 135805189808295)) (lf 3375445))) (node (node (node (lf 9740061028098951421958) (lf 123151744958475) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11342758024) (lf 9150539918246993887276) (lf 11342758024) (lf 11342758024)) (node (lf 712787) (lf 1130496974353940492) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 7969849208440028119066) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 954862082686615576) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 1080962874132480052) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769369) (lf 137999849668644) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 999903577189777470) (lf 3162371) (lf 3162371))) (node (node (lf 3959676955) (lf 6641602571436743295004) (lf 3959676955) (lf 3959676955)) (node (lf 12685107381) (lf 126457528238156) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738600517664) (lf 134704670769240) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309867)) (node (node (lf 123705863954589) (lf 7527091329569755938856) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023109831) (lf 8486529211176512684116) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 1071953477733056524) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8412670153098246389800) (lf 55528894341157) (lf 55528894341157)) (node (lf 13826097355) (lf 1026943867457142880) (lf 13826097355) (lf 13826097355)) (node (lf 7315497005) (lf 1071944682176774164) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907479523460) (lf 14362402902) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538393350187) (lf 102266661453876) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002018649834406084) (lf 137998642053140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130775) (lf 972865487422292000) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 14362001432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 8265060179407863906358) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297153620230170) (lf 1130500274902138922) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3195149) (lf 999917871512141912) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280084) (lf 8264979100320919928860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 131956428636256) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264549) (lf 792708304429416456) (lf 57731139264549) (lf 57731139264549)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 1035920284480454790) (lf 810742498040643628) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472097464516) (lf 137997837049864) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722695761) (lf 130851816472596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302663) (lf 85769020735512) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 7822338320538517733428) (lf 3288719403) (lf 3288719403)) (node (lf 122610110882003) (lf 138004682424342) (lf 122610110882003) (lf 122610110882003)) (node (lf 893021) (lf 972888576092618788) (lf 893021) (lf 893021))) (node (node (lf 118209782210711) (lf 1117009263874179096) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120606745) (lf 116560715481146) (lf 8120606745) (lf 8120606745)) (node (lf 14832803997) (lf 138004682637360) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 2214846487) (lf 918820093004709916) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 8855392030659290234956) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 5903624713299868942348) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 136350985551916) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 1130525561388253192) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 855766397941694486) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 837764092583575576) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 9150548929844295155764) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 1130496975696117792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941693) (lf 8191210146121038413866) (lf 1941693) (lf 1941693))) (node (node (lf 2214797333) (lf 131948912394264) (lf 2214797333) (lf 2214797333)) (node (lf 1126004373065261210) (lf 9150593969139103825978) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1008928926440472734) (lf 138001997692998) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293473)) (node (node (lf 12819095703) (lf 8855464061865049227292) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 1117004865827848268) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 7453178237092054122508) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490133))) (node (node (node (lf 756683911430455428) (lf 11543085063) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 8412724198492798189612) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134467) (lf 1130512367516958732) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 130852219322394) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 1035926877187244056) (lf 14161207443) (lf 14161207443)) (node (lf 3557187621) (lf 7527109351664846848054) (lf 3557187621) (lf 3557187621)) (node (lf 14564384981) (lf 138001997414436) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 1071975471321382974) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 8855211860285916020764) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 117661971955796) (lf 12685058205) (lf 12685058205)) (node (lf 1013431976714764448) (lf 130856782831710) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522861)) (node (node (lf 1008894837821505680) (lf 9150422822457658785832) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564253833) (lf 1035944469642133588) (lf 14564253833) (lf 14564253833)) (node (lf 58830516477995) (lf 1071967771384430604) (lf 58830516477995) (lf 58830516477995)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 963862686348263464) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 9150621011627589025888) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 999880487445233684) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453707908) (lf 16644104312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538393350181) (lf 8486340042399976734772) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002018649834291348) (lf 1130491477466808342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 91266444738596) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957683957892) (lf 868376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135252682399910) (lf 9150539923744552026166) (lf 135252682399910) (lf 135252682399910)) (node (lf 761933) (lf 1130514568553513002) (lf 761933) (lf 761933)) (lf 3326221)) (node (node (lf 88521223397517) (lf 112160655638556) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 6494019600652427411464) (lf 57731139018789) (lf 57731139018789)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 8855256905078282829868) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097415308) (lf 1130485978969063432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 999880488116797460) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 837761893560287256) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 918833287144243252) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 1130496975293464602) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105595) (lf 999917870841004068) (lf 2105595) (lf 2105595))) (node (node (lf 963870386419851398) (lf 1117010363385823256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405189058061467672) (lf 126456320278586) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6510338127) (lf 138001460625470) (lf 6510338127) (lf 6510338127)) (lf 3244315)) (node (node (lf 4228112411) (lf 8486457122796149047324) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 8486511192379956658252) (lf 15369609413) (lf 15369609413)) (node (lf 13208400238713586335782) (lf 6493920523659648335884) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3457357))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 3288670217) (lf 918828889097732140) (lf 3288670217) (lf 3288670217)) (node (lf 12396644407632502292496) (lf 1103463281961631756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 1071961174985654294) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 963864884028997656) (lf 11879587985) (lf 11879587985)) (node (lf 1080961228892078224) (lf 8855446060660679245876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882133) (lf 1130512368859136032) (lf 66526426882133) (lf 66526426882133)) (node (lf 25636552798) (lf 1071975470381858864) (lf 25636552798) (lf 25636552798))) (node (node (lf 48930482233353) (lf 6862945485923151052828) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548349) (lf 9150620990736868098106) (lf 1548349) (lf 1548349)) (node (lf 122609909481630) (lf 999910175803162698) (lf 122609909481630) (lf 122609909481630)) (lf 3162407)) (node (node (lf 1318945) (lf 9150666010240467468316) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 963886875604074580) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500755045) (lf 972854491231846412) (lf 66527500755045) (lf 66527500755045)) (lf 3424599))) (node (node (node (lf 614411) (lf 12080021515) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972369477) (lf 138004682342412) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007253) (lf 792721502327144480) (lf 2007253) (lf 2007253))) (node (node (lf 29139004497941) (lf 12214255640) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 837769593363054646) (lf 3557072917) (lf 3557072917)) (node (lf 16711885015) (lf 16845176868) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 8191327254005001420868) (lf 3350935) (lf 3350935))) (node (node (lf 102265051635858) (lf 8412526031313100505116) (lf 102265051635858) (lf 102265051635858)) (node (lf 4228341807) (lf 14227947604) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214430691488) (lf 630578717038575624) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3260721)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (node (lf 13289160840) (lf 9150666041026793046100) (lf 13289160840) (lf 13289160840)) (node (lf 13355929156955920744490) (lf 972854492306014220) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 136350717116456) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 9150593984532266614870) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742797) (lf 7969687075554907602964) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 12214255627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266125508770) (lf 9150620983040286703660) (lf 102266125508770) (lf 102266125508770)) (node (lf 102762974726246480931749908) (lf 137998641692692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 8191210140623480274976) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 1116992771199516696) (lf 99516339626131) (lf 99516339626131)) (node (lf 16376045716) (lf 125356540198966) (lf 16376045716) (lf 16376045716)) (node (lf 6376104011) (lf 1130512369261789222) (lf 6376104011) (lf 6376104011)) (node (lf 3178761) (lf 8191327257303536304202) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 7527091322972686172188) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015844192414) (lf 126458199326806) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504023779) (lf 7969669054559328321544) (lf 15504023779) (lf 15504023779)) (lf 3473717))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 6715425585324827770924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928820162629) (lf 8855473108646722584676) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957436235982) (lf 7969876226739257507860) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385055) (lf 136348502524010) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 1130507970141470742) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466164312) (lf 96764002959396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84022336846697872777953286) (lf 1117004865827602456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421721) (lf 1026920777712959542) (lf 3691421721) (lf 3691421721)) (node (lf 6241820749) (lf 138000118644778) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 126454307012636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 16107044970) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304034852) (lf 7969849198544423469064) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (node (lf 140753663525040) (lf 8191075027137100775446) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 2214731785) (lf 1026913080728420376) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 8412670159695316156468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 1130514567479771162) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105581) (lf 1071967773129261094) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768329) (lf 1117015860944044056) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 8412670162993851039802) (lf 34638576050203) (lf 34638576050203)) (node (lf 778327) (lf 130854635348030) (lf 778327) (lf 778327)) (lf 3440925)) (node (node (lf 10805829787) (lf 9150548916650155622428) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1026932872340865100) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 666609716033650700) (lf 135805726941383) (lf 135805726941383)) (lf 3260753))) (node (node (node (lf 9739988966106397196292) (lf 1105944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768366002312) (lf 8486457131592242069548) (lf 96768366002312) (lf 96768366002312)) (node (lf 1728595) (lf 1130491476795719692) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 972862187813240858) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1035926877456089140) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769429) (lf 1130525562998865952) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 8191246185913173721150) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 8264898035527627112476) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094074909) (lf 117661435084876) (lf 4094074909) (lf 4094074909)) (node (lf 53332555735073) (lf 16845176912) (lf 53332555735073) (lf 53332555735073)) (lf 3195179)) (node (node (lf 10625473221738958618640) (lf 8412526037910170271784) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503843527) (lf 1008922871877861460) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227497) (lf 7010555458514021908492) (lf 62129454227497) (lf 62129454227497)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 8412634124301227360296) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 1080981565830152278) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194605) (lf 7969714097152671875092) (lf 7584194605) (lf 7584194605))) (node (node (lf 112710479093893) (lf 1008908577555300359) (lf 112710479093893) (lf 112710479093893)) (node (lf 12483649698) (lf 100067638165556) (lf 12483649698) (lf 12483649698)) (node (lf 117112149942421) (lf 1130507970007253012) (lf 117112149942421) (lf 117112149942421)) (node (lf 974903) (lf 7969876233336327274528) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 1116994970222805016) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 136351656640566) (lf 4228309015) (lf 4228309015)) (node (lf 1558297154291384346) (lf 1130525563401519142) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 3293449) (lf 118754235842640) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 102265050841116) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015844192414) (lf 125359358771296) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007331) (lf 8191075019440519381000) (lf 15504007331) (lf 15504007331)) (lf 3277113))) (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 7896017206044386557996) (lf 127005875314855) (lf 127005875314855)) (node (lf 121509793849541) (lf 9150666049822886068324) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235982) (lf 7969903248337021779988) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187975) (lf 1008892084880637976) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 12080463924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 1130522263792844822) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905708437720) (lf 104460584468516) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623129) (lf 9150620988537844842550) (lf 8120623129) (lf 8120623129)) (node (lf 15101305037) (lf 1130514568956166192) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 7822338307344378200092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042021381) (lf 8412670172889455689804) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788370116) (lf 1071975467697504264) (lf 134155788370116) (lf 134155788370116)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 126455380754476) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7010555464011580047382) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 1116985074618007576) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 9150539922645040398388) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191327264458147414166) (lf 138004682457114) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 792726999885283370) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 126450951569432) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584825526706189451290) (lf 963872581952913466) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025162959) (lf 1130514570432561222) (lf 123710025162959) (lf 123710025162959)) (lf 3211553)) (node (node (lf 10671579287) (lf 9150593952646429409308) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 8855473095452583051340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 1071938084570038284) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391829))) (node (node (node (lf 9731907717) (lf 126452897726488) (lf 9731907717) (lf 9731907717)) (node (lf 96768366002312) (lf 8265105209906579554348) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (node (lf 1126035163149254866) (lf 7969903251635556663322) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 10403094675) (lf 963869282075574296) (lf 10403094675) (lf 10403094675)) (node (lf 92484965266054652776169490) (lf 1116991671688314932) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12691792317210438565912) (lf 138000118136868) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3187075) (lf 104460584615998) (lf 3187075) (lf 3187075))) (node (node (lf 3959644179) (lf 94568469331996) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 13691076684) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179297) (lf 138003205652568) (lf 123710025179297) (lf 123710025179297)) (lf 3326251)) (node (node (lf 123705863938193) (lf 102265856147496) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 1026937270387376212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 7231979437793722482700) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 9150539916047970631720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13691871426) (lf 8855464099248444571744) (lf 13691871426) (lf 13691871426)) (node (lf 16175177957) (lf 882786895388770324) (lf 16175177957) (lf 16175177957))) (node (node (lf 918820095555379332) (lf 15033171975) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131661) (lf 7822257255745224917044) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 1130525562193559572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 999887085186564128) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 15033171992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 7896161326730020814902) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 1130507971483648042) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1071978771601145944) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 8412553052910864777244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520101) (lf 74773770305544) (lf 59930162520101) (lf 59930162520101)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999046) (lf 8855247897879028072492) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 990904631520952460) (lf 137999045009434) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454063665) (lf 8191327227616722354196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695879) (lf 1080949679992307736) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 1130491477735243802) (lf 119311441748167) (lf 119311441748167)) (node (lf 892989) (lf 118753162035236) (lf 892989) (lf 892989))) (node (node (lf 819742003734659206) (lf 1008923970718318616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120508441) (lf 117660227125306) (lf 8120508441) (lf 8120508441)) (node (lf 14832738461) (lf 1130511271360757822) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 4228128799) (lf 9150503880653881835548) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 9150539935839179931724) (lf 15369543875) (lf 15369543875)) (node (lf 57731273482311) (lf 666609713080860684) (lf 57731273482311) (lf 57731273482311)) (lf 3293511))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 7822338316140471222316) (lf 2751766537) (lf 2751766537)) (node (lf 16040845519) (lf 137997836943368) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7969849206241004863510) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 11543085080) (lf 11879456909) (lf 11879456909)) (node (lf 132503030800529) (lf 8412724202890844700724) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798001593970114710) (lf 1130500274231050272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1810621) (lf 855777394668585002) (lf 1810621) (lf 1810621))) (node (node (lf 1677893641) (lf 136347495776280) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 1026922976736215098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269340830) (lf 138004682817606) (lf 123160269340830) (lf 123160269340830)) (lf 3326241)) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512300269574) (lf 9150666036628746534988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365720617126) (lf 7969687071156861091852) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539285))) (node (node (node (lf 106507) (lf 11543830572) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 8486511174787770613804) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134419) (lf 1130514566540247052) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 765699900402073632) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 98963160465432) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 7896044233139708969014) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043093) (lf 138002265882660) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260675) (lf 999903577860980798) (lf 3260675) (lf 3260675))) (node (node (lf 837756402579759250) (lf 98966515908636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005191840) (lf 138004683014238) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178801)) (node (node (lf 123156108132496) (lf 112161460944936) (lf 123156108132496) (lf 123156108132496)) (node (lf 14564237449) (lf 9150621005030519259220) (lf 14564237449) (lf 14564237449)) (node (lf 1630362445917470794) (lf 972854491232206860) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 9150548923247225389096) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162635) (lf 1080987063388291168) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 7969741118750436147220) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 954875280248963148) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 837768493851426868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 137998775910422) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 972870983906312228) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519248516) (lf 16107044888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135252682399894) (lf 8265105215404137693238) (lf 135252682399894) (lf 135252682399894)) (node (lf 761885) (lf 138000118448170) (lf 761885) (lf 761885)) (lf 3162383)) (node (node (lf 86322065875085) (lf 116558702215196) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 59930162274341) (lf 7010555456314998652936) (lf 59930162274341) (lf 59930162274341)) (lf 3195197))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 1071978767037743124) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1140957193) (lf 11274616856) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8855355988668131672116) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 1130500273828397082) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056429) (lf 130856379940900) (lf 2056429) (lf 2056429))) (node (node (lf 7896026205551422750854) (lf 1026943867054456856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 12483117114) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1130522266477199422) (lf 794719) (lf 794719)) (lf 3277083)) (node (node (lf 6375596059) (lf 954848890023739420) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 1008918473831350348) (lf 13758931077) (lf 13758931077)) (node (lf 108203214755541699262988326) (lf 7010429357724455305228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490125))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 8855355984270085161004) (lf 7046832169) (lf 7046832169)) (node (lf 12396716465226540220432) (lf 1130484879725854732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007267) (lf 1071965573032230934) (lf 2007267) (lf 2007267))) (node (node (lf 792721505079361672) (lf 1008900880973791256) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131953275011216) (lf 9150593965840568942644) (lf 131953275011216) (lf 131953275011216)) (node (lf 48934106603545) (lf 1130514567882424352) (lf 48934106603545) (lf 48934106603545)) (node (lf 25636552766) (lf 130853695717424) (lf 25636552766) (lf 25636552766))) (node (node (lf 5972959257) (lf 92369446043676) (lf 5972959257) (lf 5972959257)) (node (lf 4094124085) (lf 1080966172667363386) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 1130525565817438282) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 18144022470681) (lf 6862963506918730334248) (lf 18144022470681) (lf 18144022470681)) (node (lf 98531217821735768159698950) (lf 8855401042256591503444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 999876089398722572) (lf 57731273498665) (lf 57731273498665)) (lf 3490135))) (node (node (node (lf 1155085) (lf 98963160465419) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1026915280154820652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 7231979448788838760480) (lf 2007221) (lf 2007221))) (node (node (lf 46731190542357) (lf 954863182198259736) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 112162400469046) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272277) (lf 16846274596) (lf 15101272277) (lf 15101272277)) (node (lf 3449251) (lf 1071967775276744774) (lf 3449251) (lf 3449251))) (node (node (lf 102265185853586) (lf 8486313007608072929308) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341791) (lf 131955623329876) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 6272523563778688778248) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (node (lf 118760544960648) (lf 8412724221582542372950) (lf 118760544960648) (lf 118760544960648)) (node (lf 1630361895557480490) (lf 7010438369321756573716) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 7822338313941447966760) (lf 15235113123) (lf 15235113123)) (node (lf 7181279307) (lf 8486529212276024311894) (lf 7181279307) (lf 7181279307)) (node (lf 7315742765) (lf 1071941383641841684) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 12482723847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11544125602) (lf 1080958476085968940) (lf 11544125602) (lf 11544125602)) (node (lf 102762974726248130400518164) (lf 1130494775867523092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 855771897110446112) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 12482723864) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 6376022091) (lf 1130514568285077542) (lf 6376022091) (lf 6376022091)) (node (lf 3211529) (lf 1071975472126689354) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521691) (lf 7822239228152575868956) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819316918) (lf 14362165334) (lf 12819316918) (lf 12819316918)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 16108085478) (lf 7969885233938512265236) (lf 16108085478) (lf 16108085478))) (node (node (lf 647199) (lf 774704900767711256) (lf 647199) (lf 647199)) (node (lf 846773498580123788) (lf 123157382692916) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 130853695258660) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84023517438318590189256710) (lf 963886874261880856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623157) (lf 8855464076158700388406) (lf 8120623157) (lf 8120623157)) (node (lf 6241820701) (lf 138004682588202) (lf 6241820701) (lf 6241820701)) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 10469851164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 16643981418) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 1071961174046130184) (lf 130307497681093) (lf 130307497681093)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 117659287601196) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 855766396733521942) (lf 974965) (lf 974965))) (node (node (lf 3288473609) (lf 1035920280117379096) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 8486457135990288580660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068487) (lf 137999044706330) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105565) (lf 1071978768245702694) (lf 2105565) (lf 2105565))) (node (node (lf 2214797335) (lf 125351439925272) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455804051498) (lf 954865382698156090) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 778319) (lf 138004682752062) (lf 778319) (lf 778319)) (lf 3490077)) (node (node (lf 10805829783) (lf 8412724189696705167388) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 8855464088253328293964) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 7969660049559096819724) (lf 135805726941351) (lf 135805726941351)) (lf 3293521))) (node (node (node (lf 9740061023700435124228) (lf 196619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11812544678) (lf 954857686116761644) (lf 11812544678) (lf 11812544678)) (node (lf 5839167571) (lf 137998104821772) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1071950180137648154) (lf 2056419) (lf 2056419))) (node (node (lf 3422740499) (lf 837768490630152216) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 8855473082258443518004) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332377) (lf 137999447556128) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248952545) (lf 1071965575716585534) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946378259) (lf 8412471988117571960860) (lf 1946378259) (lf 1946378259)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 16846274640) (lf 53332287299617) (lf 53332287299617)) (lf 3244331)) (node (node (lf 87046200935750735069642768) (lf 810740299017388072) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503909063) (lf 8855446078252865290324) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738601) (lf 7969786150348663422988) (lf 66527500738601) (lf 66527500738601)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 7896161319033439420456) (lf 55528894308389) (lf 55528894308389)) (node (lf 113263389532354) (lf 1117010363385987158) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693645) (lf 8191075026037589147668) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 102261695397895) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 1130512368053829652) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 8191237162221244547104) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136348821) (lf 13690830872) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 7822338321638029361206) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154291318810) (lf 137999850209318) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 3326217) (lf 130856379940944) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 7527109337371195686940) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 747672307484622856) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309881))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 8412526040109193527340) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1117019159479009382) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902862) (lf 972858889278717972) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302673) (lf 1026906483658555416) (lf 1302673) (lf 1302673)) (node (lf 1062952877763674252) (lf 131953475846196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151174) (lf 1130525562327777302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200461528) (lf 999906875724562468) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 100615985488019) (lf 116555346771992) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557105689) (lf 1080963973644107830) (lf 3557105689) (lf 3557105689)) (node (lf 15101304989) (lf 138000521101360) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 1302559) (lf 8265060165114212745244) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 8486457149184428113996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820260036) (lf 5534689831825006821388) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211591))) (node (node (node (lf 882786900221427845) (lf 3539325) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3288670245) (lf 11543593004) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 137997836746760) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7231979443291280621590) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 810742494416699416) (lf 5436219409) (lf 5436219409)) (node (lf 97318390276241) (lf 8265105214304626065460) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571222) (lf 137999446999072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007229) (lf 1071953479746322474) (lf 2007229) (lf 2007229))) (node (node (lf 5972893719) (lf 1080990361923141656) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 9150548933142830039098) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162911) (lf 138001997496390) (lf 123710025162911) (lf 123710025162911)) (lf 3244321)) (node (node (lf 12819095707) (lf 8486529180390187106332) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 7010438364923710062604) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424597))) (node (node (node (lf 11342520453) (lf 85769020735499) (lf 11342520453) (lf 11342520453)) (node (lf 11812544648) (lf 8412679162496524402732) (lf 11812544648) (lf 11812544648)) (node (lf 14295916739) (lf 1130507969470382092) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 972862187813601306) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 1008905279020367896) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9150666023434607001652) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498008) (lf 138000520839204) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3195139) (lf 8191327250706466537534) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 131955086458956) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490593) (lf 138004682965080) (lf 141302345490593) (lf 141302345490593)) (lf 3375405)) (node (node (lf 88521290514576) (lf 7896044225443127574568) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564253893) (lf 8855464092651374805076) (lf 14564253893) (lf 14564253893)) (node (lf 59930565173291) (lf 7969849200743446724620) (lf 59930565173291) (lf 59930565173291)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 8265105207707556298792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13826089154) (lf 9150612004428334268512) (lf 13826089154) (lf 13826089154)) (node (lf 16175177933) (lf 891794094777729044) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648401540) (lf 16107044871) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538124898341) (lf 8264979113515059462196) (lf 33538124898341) (lf 33538124898341)) (node (lf 9002984002601856041108) (lf 138004682407956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 792724797103849508) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087519248530) (lf 15301640216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968320663) (lf 8265096208204882935862) (lf 135801968320663) (lf 135801968320663)) (node (lf 794717) (lf 1130511270018580522) (lf 794717) (lf 794717)) (node (lf 3260685) (lf 130856380072024) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736230924) (lf 837755299711893532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971973) (lf 6494001586253917896712) (lf 59930430971973) (lf 59930430971973)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 1130480481410842632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792527921232) (lf 972858890352525332) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1695903) (lf 1116978477548142616) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 137999044345882) (lf 119311441748119) (lf 119311441748119)) (node (lf 761917) (lf 122052099571748) (lf 761917) (lf 761917))) (node (node (lf 963857191810515078) (lf 1026938369496236056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405152774043533336) (lf 123157785346106) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1826911) (lf 1130512370872401982) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 6375612447) (lf 8265096193911231774748) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 9150548943038434689100) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (lf 3342663))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 8265060173910305767468) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998051014) (lf 138004682309640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13651122103079349665842) (lf 8191210135125922136086) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715081) (lf 918828887084204056) (lf 10805715081) (lf 10805715081)) (node (lf 97318323159184) (lf 8486511179185817124916) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777753) (lf 855771897982861344) (lf 1777753) (lf 1777753)) (node (lf 9445858999802391134396) (lf 1071961176327831594) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5972893717) (lf 1117024657037197336) (lf 5972893717) (lf 5972893717)) (node (lf 1126003273486385306) (lf 8855464078357723643962) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123160269275294) (lf 138002265931850) (lf 123160269275294) (lf 123160269275294)) (lf 3195173)) (node (node (lf 14966841503) (lf 1080949679992946716) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 8265105231896812109908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063))) (node (node (node (lf 221195) (lf 12080021511) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1008900881645305900) (lf 58827831877675) (lf 58827831877675)) (node (lf 963886882651390098) (lf 137998105182220) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2040053) (lf 7010510433512864399392) (lf 2040053) (lf 2040053))) (node (node (lf 945840594210685075) (lf 1080962874132037656) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094074917) (lf 8264979114614571089974) (lf 4094074917) (lf 4094074917)) (node (lf 15101272279) (lf 16844980260) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 130854635241534) (lf 3293443) (lf 3293443))) (node (node (lf 86871888846994) (lf 7822230220953321111580) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 16846274664) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211569)) (node (node (lf 123156108116112) (lf 116559507521576) (lf 123156108116112) (lf 123156108116112)) (node (lf 14497136836) (lf 1080980466318524500) (lf 14497136836) (lf 14497136836)) (node (lf 1630362445917470762) (lf 130851279601676) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 8412724196293774934056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 1117015860944126048) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7969786154746709934100) (lf 15906480301) (lf 15906480301))) (node (node (lf 253963) (lf 116555346771979) (lf 253963) (lf 253963)) (node (lf 90673421238059478307651620) (lf 8855274923874838855732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775721031) (lf 1130494776001740822) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147497) (lf 93465468026916) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237015) (lf 16643981336) (lf 1237015) (lf 1237015)) (node (lf 135252212498582) (lf 8486466144289054965814) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510321749) (lf 972870985852846122) (lf 6510321749) (lf 6510321749)) (lf 3211535)) (node (node (lf 88521223348365) (lf 117658213859356) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 15435907174) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7969786148149640167432) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244351))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7527109346167288709164) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1130491476527284232) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 130851816669204) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731789) (lf 954855485616750616) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1130507970409906202) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056413) (lf 792724800862027814) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768341) (lf 1035951066443415576) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638710399027) (lf 131953878499386) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510338079) (lf 999903578733396030) (lf 6510338079) (lf 6510338079)) (lf 3293467)) (node (node (lf 4228112407) (lf 8855392004271011168284) (lf 4228112407) (lf 4228112407)) (node (lf 15369674949) (lf 8855446073854818779212) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (lf 3178833))) (node (node (node (lf 1630343) (lf 92361661284363) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 9150503889449974857772) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553901350691461298487312) (lf 1130485979237498892) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 8191327228716233981974) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 1035922479140667416) (lf 1204243) (lf 1204243)) (node (lf 131953274978448) (lf 1026919678201331764) (lf 131953274978448) (lf 131953274978448)) (node (lf 66526963769431) (lf 137999447359520) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640521278) (lf 8191237178713918963774) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5972893705) (lf 7527028272577902870556) (lf 5972893705) (lf 5972893705)) (node (lf 4094124077) (lf 1116994970223198266) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 138002266128458) (lf 53332690018385) (lf 53332690018385)) (lf 3260711)) (node (node (lf 18143888220177) (lf 94569274638376) (lf 18143888220177) (lf 18143888220177)) (node (lf 14430036163) (lf 9150548947436481200212) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 76972793561100) (lf 66528037642343) (lf 66528037642343)) (lf 3277145))) (node (node (node (lf 24740152582149) (lf 837769590141796359) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267570048622602) (lf 8855464070661142249516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 1130488178797658132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 7305766425083811184672) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 963870381587218456) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 116560447045686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885013) (lf 1130496976098770982) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 8191327255104513048646) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 810733701947621404) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 136353669906516) (lf 4228309039) (lf 4228309039)) (node (lf 6913040483) (lf 6493884492663606050824) (lf 6913040483) (lf 6913040483)) (lf 3326257)) (node (node (lf 2886000675) (lf 126455112319016) (lf 2886000675) (lf 2886000675)) (node (lf 14497136776) (lf 8486511197877514797142) (lf 14497136776) (lf 14497136776)) (node (lf 1941613) (lf 7969669061156398088212) (lf 1941613) (lf 1941613)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 124256223805603) (lf 7896125290236420390952) (lf 124256223805603) (lf 124256223805603)) (node (lf 7181295691) (lf 8855464093750886432854) (lf 7181295691) (lf 7181295691)) (node (lf 7584194661) (lf 7010483405318030360596) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 12482723851) (lf 112711552868493) (lf 112711552868493)) (node (lf 12483657899) (lf 1116987273641803820) (lf 12483657899) (lf 12483657899)) (node (lf 119311307530437) (lf 1130496974890811412) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 1071961175656742944) (lf 974951) (lf 974951))) (node (node (lf 117110136283283) (lf 954865381221548056) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405335) (lf 12214681654) (lf 3691405335) (lf 3691405335)) (node (lf 6375956507) (lf 137999850012710) (lf 6375956507) (lf 6375956507)) (node (lf 3227913) (lf 130855440547914) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819316894) (lf 131955757547606) (lf 12819316894) (lf 12819316894)) (node (lf 15369789603) (lf 7969687068957837836296) (lf 15369789603) (lf 15369789603)) (lf 3178809))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 7527082324569524437036) (lf 100616656707747) (lf 100616656707747)) (node (lf 100344827939109294114947140) (lf 1080989262411546724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436235982) (lf 1071965572898013204) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647215) (lf 837755296490422296) (lf 647215) (lf 647215)) (node (lf 1062952877965025450) (lf 125356405981236) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 65427317907527) (lf 1130514567211335702) (lf 65427317907527) (lf 65427317907527)) (node (lf 140754200477940) (lf 882809985133166628) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84023517546404981246148614) (lf 1008922871206674456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691323417) (lf 9150611981338590085174) (lf 3691323417) (lf 3691323417)) (node (lf 6241755165) (lf 1130507971886301232) (lf 6241755165) (lf 6241755165)) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 131951865233436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 972852292208951304) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 123156845821996) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 1130507969201946632) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 972859988789985302) (lf 958547) (lf 958547))) (node (node (lf 5435957257) (lf 92366090600472) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 954862084163272756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 1130525562596212762) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105533) (lf 7010555475006696325162) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233367) (lf 1080989262411497496) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834534455804051482) (lf 9150539925943575281722) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 778271) (lf 1130525565414785092) (lf 778271) (lf 778271)) (lf 3522845)) (node (node (lf 12819112095) (lf 1008892085552283676) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 9150611993433217990732) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 9740061028098481635332) (lf 123151744958471) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96768366002312) (lf 8855392013067104190508) (lf 96768366002312) (lf 96768366002312)) (node (lf 696403) (lf 1130494775330652172) (lf 696403) (lf 696403)) (node (lf 2056403) (lf 7969786158045244817434) (lf 2056403) (lf 2056403))) (node (node (lf 3422773267) (lf 12080021528) (lf 3422773267) (lf 3422773267)) (node (lf 3959873587) (lf 9150620987438333214772) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 138004682506272) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303889133792) (lf 972881979022901310) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 3959660571) (lf 9150341751067296202780) (lf 3959660571) (lf 3959660571)) (node (lf 11658617006051033448476) (lf 125358016593996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12986944728738600517712) (lf 1130525566756962392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260715)) (node (node (lf 10625756950164884619280) (lf 100066832859176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023044291) (lf 9150593983432754987092) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 792710507210866700) (lf 66528037642281) (lf 66528037642281)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 8265096200508301541416) (lf 29140078338053) (lf 29140078338053)) (node (lf 113263389532354) (lf 8486529217773582450784) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693613) (lf 720657311219318804) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 9150404814656219037748) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 1130514567077117972) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 87967910199328) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 14227767320) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 7896125297933001785398) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558296054108602394) (lf 138004682555430) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3178765) (lf 122052770775120) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477269) (lf 7822257242551085383708) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 15033253984) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 765686706262540296) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 819747502366670982) (lf 8486313016404165951532) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121509793849485) (lf 1117024657037197418) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 999880487445594132) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1035913683047514136) (lf 1695889) (lf 1695889)) (node (lf 1062952877965025420) (lf 136351522422836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 103367511432038939215151126) (lf 137998776467478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 130855037599780) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 1080980466318344216) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120606761) (lf 112162668904506) (lf 8120606761) (lf 8120606761)) (node (lf 14832804045) (lf 1130525564072607792) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 954875278302806092) (lf 13758931139) (lf 13758931139)) (node (lf 134156258156740) (lf 5682263784414951669772) (lf 134156258156740) (lf 134156258156740)) (lf 3227975))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 131952938975276) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 1130522262853320712) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7305766419586253045782) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 819749693805658136) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833321) (lf 963869283418030132) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 1130494776672829472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1941725) (lf 7231979454286396899370) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 1117019159478976536) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004373065261226) (lf 1008908578226700346) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123160269340878) (lf 1130525565549002822) (lf 123160269340878) (lf 123160269340878)) (lf 3277089)) (node (node (lf 14966579355) (lf 1026906484061798428) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 1080976068272013388) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071983720075411622) (lf 7969669056758351577100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473749))) (node (node (node (lf 11342585993) (lf 11275395112) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1130511268005314572) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 8191327230915257237530) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 1026919677798285336) (lf 10403111059) (lf 10403111059)) (node (lf 4094074931) (lf 102266795671606) (lf 4094074931) (lf 4094074931)) (node (lf 123709622509781) (lf 138001460477988) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227907) (lf 972881980096708670) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 774704904928591900) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 136353133035596) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 138003608305758) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457325)) (node (node (lf 123156108132508) (lf 8264979106917989695528) (lf 123156108132508) (lf 123156108132508)) (node (lf 13356277897) (lf 9150611997831264501844) (lf 13356277897) (lf 13356277897)) (node (lf 59930564976683) (lf 855760901994168332) (lf 59930564976683) (lf 59930564976683)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8412679160297501147176) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1035951066711900256) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 81369229459476) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828892453732493) (lf 16643981319) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 24741897609229) (lf 8412553066105004310580) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 1130488178931875862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 972868784883023908) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087049461892) (lf 15435874328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104465886920854) (lf 954863183674900534) (lf 104465886920854) (lf 104465886920854)) (node (lf 761941) (lf 1130512369530224682) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 130856782725214) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 9150422815860589019164) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 15301689444) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 747672311913824264) (lf 59930430971941) (lf 59930430971941)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 8412535047308448284716) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921200) (lf 1071975468502810644) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 113260302041222) (lf 774711497837576216) (lf 113260302041222) (lf 113260302041222)) (node (lf 3154468903) (lf 8486421107193269551156) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 1130494776270176282) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711431637323710524) (lf 15972565028) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963870385950048390) (lf 1035945568885194776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1405189058061565992) (lf 125356808634426) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6510338135) (lf 1130514569895690302) (lf 6510338135) (lf 6510338135)) (lf 3195163)) (node (node (lf 2080595991) (lf 8412670146501176623132) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 8412724216084984234060) (lf 14295867589) (lf 14295867589)) (node (lf 13208400238713586335814) (lf 6272559594774731063308) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3375437))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 8412634126500250615852) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 666609718516678668) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 855766399552307222) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 954857684640038936) (lf 11879456905) (lf 11879456905)) (node (lf 131953275011240) (lf 1008905279691817012) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287348821) (lf 1130507970812559392) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986733119) (lf 972874282441506864) (lf 7986733119) (lf 7986733119))) (node (node (lf 2214797321) (lf 6346436651858344083484) (lf 2214797321) (lf 2214797321)) (node (lf 1126004372998013082) (lf 9150611983537613340730) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008928926440472734) (lf 1130522267282505802) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 1116978477548781596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736550504384708614) (lf 8486466160781729382484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243941) (lf 7969714092754625363980) (lf 62129454243941) (lf 62129454243941)) (lf 3408215))) (node (node (node (lf 352267) (lf 12080701492) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 8855446056262632734764) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 765699904562872352) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 837769590141796376) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 8486340043499488362550) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 138003608223780) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 999906875724660804) (lf 3318163) (lf 3318163))) (node (node (lf 102265185861787) (lf 8264952078723155656732) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 126458065109076) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564909216) (lf 5460866824533992112136) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244337)) (node (node (lf 1335331) (lf 117659019165736) (lf 1335331) (lf 1335331)) (node (lf 118760544960648) (lf 1117009263874359380) (lf 118760544960648) (lf 118760544960648)) (node (lf 1630362445917274154) (lf 8191327223218675843084) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1008898682622050344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 9150666047623862812768) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994217999302828) (lf 7969849205141493235732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 385035) (lf 1008923970718318603) (lf 385035) (lf 385035)) (node (lf 90673421238057828838834188) (lf 112162266251316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775720983) (lf 1130496975025029142) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147481) (lf 855780690384781348) (lf 8121147481) (lf 8121147481))) (node (node (lf 47830836387863) (lf 1008918473160097816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 9150548930943806783542) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321741) (lf 1130522265135022122) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 103914654638221) (lf 123155772080156) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 792708308187611144) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 8855274919476792344620) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 137997836386312) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 7969687076654419230742) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288473613) (lf 963862685005709336) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688745) (lf 7896161325630509187124) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 1130511268944838682) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056381) (lf 8191210143922015158310) (lf 2056381) (lf 2056381))) (node (node (lf 13745439023113) (lf 123152416636952) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 136351925076026) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510338135) (lf 1130525565012131902) (lf 6510338135) (lf 6510338135)) (lf 3326235)) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 9150593979034708475980) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (lf 3211601))) (node (node (node (lf 1122313) (lf 100064618266648) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 7896161321232462676012) (lf 7046766601) (lf 7046766601)) (node (lf 12396716473473078771728) (lf 1130488178260787212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056439) (lf 1071975468637028374) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 94565113888792) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8855464075059188760628) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1130522264463933472) (lf 53332287348761) (lf 53332287348761)) (node (lf 25636356158) (lf 882809987549134910) (lf 25636356158) (lf 25636356158))) (node (node (lf 1269787) (lf 7822176177757792567324) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9150666026733141884986) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 138004682850378) (lf 53332690018337) (lf 53332690018337)) (lf 3309863)) (node (node (lf 53328528777241) (lf 8412490009113151242280) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 8412724220483030745172) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 7969759128750899150860) (lf 66527500754985) (lf 66527500754985)) (lf 3342681))) (node (node (node (lf 42334217805837) (lf 12214255623) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 9150611975841031946284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 720657312091734036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991351) (lf 855771895499833376) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 1008906378532012056) (lf 46732801187861) (lf 46732801187861)) (node (lf 16376103093) (lf 117659958689846) (lf 16376103093) (lf 16376103093)) (node (lf 16711950553) (lf 1130500274633703462) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 1071975471858253894) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 8855247889082935050268) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 123159664394326) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 7969660047360073564168) (lf 7181475939) (lf 7181475939)) (lf 3309875)) (node (node (lf 3422904355) (lf 11275157544) (lf 3422904355) (lf 3422904355)) (node (lf 14497120392) (lf 1008923971389489238) (lf 14497120392) (lf 14497120392)) (node (lf 7584194667) (lf 8191029990041315360788) (lf 7584194667) (lf 7584194667)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p40849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213c36e50738cda41c67cf884f8d6e3cdc427506f9e461fea836cd4d20923582819d0330eb541262279048a0d706bc0c080a9010641a638d883d0e1d419e0248094a0cb0104048502f8d7e1af4020804303511be63da86f781521be439246eb8eb21d7c37586f70e061ecc81750638e3e02a2378c0a90e361c7c37586f10e061ebc817d02f00c9418605483d50e3e417e41787aea0bb07447e9505b9a461a8468f50598ebe1fb43d9505780a60154681505583ee0a2a829c1fd043d41461c983d49f5f1abc7d7504f872612a41ed504d804a0a2a825d01519a541262638558a08f34ac7bc8d289fef05247fb50459ef2353a821c051018a09640a480a90e361c7c37586f10e061cb4820c0610006048a163c2c701511dd641f8774a07f071c1c3503d808601c281dd035015140c681880a8a07320bc396503781923f2281ac72d206720bc38f50318e423dc409142c78e460b1c3bdc6f70ef540be00383d4a05b01d403b8cb8a05706747de502980a20be40a08787866a048c3c39027907a1caa80fc04100e140760be817f0122011c641500d80a200cc06181431fef01847e6c0a91f8b3f14381473b90321cea4f7c6af143d1cd635f86bb0d5e1cd480e89ef054e287e100828a93df1abc1c2901f203a3f046738fcd19f60c141888cb100a205147fb81230e561bac38189ef04c2315401980c300c127be6b28305203a0c4465880511f82339c7e681451fee048c39686f10e3e407c39a900d0546349403b86bd0d721abc065838703aa35cc2ba8fbb0ac202a450f827713dd40962d883daa0471abc810c1cd070d3fde06e80e31fee332a80fccfb04aa35d280ec6af1fa607447d7501b899204d27f2cfe50eb140667e18d64a02f06dc091501583323ff2809c6331ac9404641e8758a01f015c038500d8e6a1afc35d82ad0d5e0a2c01280291fee332c1c380b503aa1054805cd730a0e357a804c0ad070d1cd67e08734a00f10f46b24f498c6635d26a4c4171ef210b46a98d491aca015421f838f1ff635cc22585550ab2156c24d8f48a00b20f43d54ffb887e01540dd80a90e361c7c37586f10f7a1ebc22c853707a53f7641f871c9f83071c7e947359fba3f546928ce71f9a3f4c05681d503a207346b98cb119963eec0a28fbf1f82038c02880771ff602a4138816d0e6a14ec375874903c93fee07180511ff53f867f08722a007078c05490019f8a1d227ffcfc119cd3ff635781769f6f197c02c805b063a3eda7fdc71b0e3e1bac37887490e5a07947fcc53702493fde0e68fb29feb03a40994ff38de23fc638380689fdf08747f6c72f1fd720643ae4fe9824601847f3c72b1fcb20f43814fdd9fba3f4a7d7cfaf07093f8e39881fd1fc308747efc6f70ebd3f7635e86b90cce197c0ea81d1039a071c6b98ccb0a8614ec2838d5f1ef2134c2ba8a6a9fb73de42694fd990a6204642288109faf1d7c05486f70e453f2e3578fca9fab1abc1434fd38d5e0e1a7e6c1ad0d5e06bc0d88fcc9fa307f410e4fcf8eb21bac3b982c29f9b32c46658fcb81de05ea7e4c2c31f8f02a43b98fc5907a1c6a7e1c0cd05861dcc375871b015210f421f8fb89f83032c6b24fbf82fa05fc0c08c9518f23ef602380909f77111c2228fb99aa63de46af4fb78d5e02c41c548218d72197c32c86a68dfb1bf44104f258cfe1b6c380cf250d451bee42788550e021bec40d88090c6e09042dc4fb5948613645224fb38d5e05ea7d8c44f0ab13ebe32f831c9f5b1abc1c24fab8d5e18b405a83869f5319e41db852f092113ce33c84f30d513e9e101866a9f4b19d427e86a48dff1bfc41d4fa38a42077c2b44fa182ce06427cfc67f0db93e7633d83009f3707541c34f998d263e127cbc6750dc21a927cac5690ce211943f987cd08fd3d9e34586dc8f031adc7b38780905320a432a4f938e861f3641b87cc8fc31f8442887409f2319d434786a69f1f1fa43fb87969f1b1f247c5c8510fc13e263f0885110613e1e06c82d49f0b19d43524f838caa1f9441b88288fab21443ea43518d5e0d427c0c8370f013dfe01280270b193df610282849ef71a3426f8121095d169e33b85a70d9e1242268c39d09a13de6224839d08292f2e074811097832f045e585d70bc22f325e5cbd30bb22f2a5e0cbc7178a17745e046ad8dc61ab27bbc759107a1dca1aac6af06d60d527bac6af06a93dce3d88f7190321cba7b7c36905fd3db6059802a9ed719bc2d18f698d6e1ffc7b3c837108d3d9606a81c503d93d8e31c8f6188a602da7afc0ed08e93d7629584349eb7198433484cc9eb307242a84f578d1e1aaa7aac43d08b93d4e074811283eb14ac21c41ef83ea02b40f74f5194a20dac59f4f4f89fe1ab27a6c6750d593d2e06c82da9e930f4c22c8f478f563d1641e87bc89a3112420644cb89a2198c2654f439896141c62845538cf616ba2a7c553016a153a7a0c53306e61b5279fc5330da93cf628c84050c063cee2848f398d6e1f8479bc85110813cd610082829e67180c20285f69e6320cc3fec8450ff93cbe29586d48a8b151436c4f2d8a3210142874f2b8b8e3c72794c5150a153c9e07680f303493c964188f2390a2213a600c0f302e92f6e5ed8be509b230025edc4dd09c62f6a790c9a706be2cf278fc46d08de00aa78ec20104693c6e28a853708d2142278cc9f709ba27e2351c66d0d45) (ReplayFast.packedGroup 6 0xc3c6504fdd802a02a47ee86ec8ed31fb43b45113a226332a88ac05903a612e409a5113868634923dac7a30f69444635782a3050d41a683480a89e8b02a47a28458a21f02a422f8f459e8a1c6a174c0c30176333c1748c66a21b038406f8cb71f963272873c13f21cd337e84681e29957337c65545498cca197c2a4510b868605b2883c04f0176441a641c0311905442605682d4a20f0204031908b0e2544160718122a2070d0c13c51018a2a11a429b850aa1ff01dc13c50fd8c4243ee35c86bb0c7143e635f86bd0d5e0b5405680d302ee3ecc07581aaa1ef1afc35d86af21eb0a2c15650f38e4602a4878c441088a111c8408cda8f2321143c850ef809e030c0d881e3024643b681c874ca1d31afc35781770d7a3ecc07581ab00f63f2c8658c7b21cf053c64c4c7d8e4e3f2c86c865f0d5e408418d472798fa32ec393825b199131f68738c7d0e4e08dc87480570086035c03850e9a1d230ea875c72f10321ec41ec47198f8e1e8c38c50e9a1d2332238bc7ed0e2d43a612f8726a1cf03dc35f865921d20c0487346f78dee1f1a874c727065a2462496c8b111e62b1c07d897c916322c407c80fd137522c649680ff1161439e39386590cbe1ae447983330d4e2baa872c7ed0de9438e7e580b50c5232c2870c6b7106621144214fc581523f1403150df803201040d5817899bf337c64c81591871337e0a58147187932ae6558cdf0286313a81ec0ad016240f286ec39307a515ce27a85728dff1bfc3e850d9960e1c9c1938918a183214c3f1c8450fc520d641b8834a13f1c8c054505d997a3f2c6514fb78fb61fdc42c47cb908a1f2a393c9ff0203040439390c11f6e3f2c82e909f21b2351286dc4151a6d436666b8ca30d7a197c35c866721a2114c2288d391a7e15d469a84d30ac212a45ff50d18d721aec85250b38d5e0a2a84fc6af038605ec80a802505161afc35d82ab149941f61458d12a0bb3f2c42d865f06353ede39381011f6e27bc52686bf0d760a9a42dc6af10b62cea7dbc6af1676430465e865f0632216a7d6c0530d5e3f4410e905519711c9e08087270d5e0e1408090b30e4f09c43938cbd149a216c167865f1f5a08ac18c4fad8c4a332a42dc377160d1c9e7e58727059e2932393c65f063609c432c86650d721aec5838ba306ee1a9c2d48d41174a17845cb45498b9a17441a4c4510c51040608082718d5e2cea080c6af0692408414683491faa32e4138902d1f6e3eb439381010f321e9442d8cb5051e0a5c65d8c5f1f82034c659905d192e41f40288145213e1fb43af8fd1196e098461d80c300664034030843b0e0602dc41e81d50e56331c2a48128a13f3f046598c97028a014483e80d30cbe1abc3988751213e04a4023809102fa42ec0f280c3070a30ec130831ca1771a2429f86dc86931c9c7d6834919793eb63938fad060a42ec6778fcb060a42ec651828d0d7e196435782ff21a23ecc0e1828719ae344c0a2829718da434c64582f911e5434635f865905fe0c1485d80eb19160be455550bb8d5e408e0e6838a9f5b1c9c65e83051f591e1e0fb828882030404393c3750e4e0ddc35f86590cca197c35c86bb196a0bfc583831904561a9c66485a90f0e2b7457185d915d51e1e1088b968e530c2465b472786ee0dd41a4cfcb0cbe0c6c58342e983864052080c35d068e0d2417482e705c209c414687290202408c3c3872718be0a5c65a47879fa606b40e88c9700a21e1a393c6af0e4e42ec64b4727828231f48158145196504061468cbd188e3f2c65190d718da033c83290d30332322c66b813d1f96328c06790650332335c0d890d319160144091872b107a1c9c080803d19dd1ca635790d1197a3f2c65190d919ae070c0bd901501d631b464580bb027e1ca286ccfcb1946030c0a187289f97072c7e54729a1aa013c14680610e0a20fc394810118da435e14b8cee82031abc8698c8b020205f40bb8179015a006404850d38d5e434a86ac6af005e00c46368c8b21a703ac0cd8178a1a3013c03b86af20460e1c0d681d103aa071c64b8cc71966030c0a181230e5e206439080a9219f111c22284412102330a866c2e706ee0d1a815c0d12055432e0a1813f1902405462d50c984823412863c241196d3d0e7a18c3aa18b090468550c38d721aec22990a4a1831abc1c290b3a16642fe32f86af217b0c7485dc1d1070d42e6332865f216f174431650b3a1661cd285ac393002942ce357838504563eaa844c447088a4222858c24f19d142be0679064a15b02b47de50aba15642b462d817f18bd42b60c6818118f942ae6408cb3030e318a854cc83027a326a853c0570d721aec03880af214b190c31442c78c4a18b4317843b058d428e66d81b1194d41f683e8c97035e3262850c1ad19a206bc0d88cb91f96327a84fc12301c6037c63e508f84f602a47ee8762a0f7423c83d8c68a13b033c038509b9a323de468b5099905e1d6a84bcc9f190e310c84ac13f0245424e06280bf1869424611c8243187d423e14d829319d542363a6908b905e1c1a83cc053048641e2844cd051ef2340a843c051015240d40955085893612a42ac8d0aa1070334054478f90a21e3a840cf791a9941fe06480c5187941f60d881b7196541ee1478c64a0f300c403050778d5e197c0e3831d07153f1e7e382c49e6f1dcc16448258caa1adc79b8824a0eb)) (q (ReplayFast.packedGroup 6 0xa34012802902f210540be8d0500f2050c89982e903c643bc3a7910d1032321438a90d30102319a44fc7070386073c7e580b513de44ec44f91312075227e35e865f0d72199c03b807919a2346484d8f790952134c2ba8d1b0ac2227a81dd13b13de1c1c0e181cf039a3f2c0d6804f2076344c66880c321e6438c05450f393de334405a86bd0cbe1ae435786671a4a18b42e385751a36134c68b856109520de45a450e38e0e070c4f78cd101864094871503b8e0e05248a190250e0e07340d6804f21e6000c86a8123057240ea879d1432276409438381cd035a02d4058804f0d5e43cc0bc8025004e037420a81230e561cbc41e88190e061c843d88061015208dc15c82311a6e35142d885c7209e34d2879c1c300be44f487981cd227a452c0be913b204a1c1c0e181ad009e02a438d871f229220f441791070e921cb41498129228e334a8a5c2b90562349a89ec17d22761c1c0af8c7d0386073c0e68fcb035a02d402786bd0cbe1ae43578667227a450c8a480a9057209dc66b8d450c5a171c2ba8d3909a634d42b084a9169145268128707038606b4027871b0e3e20f441787490e5a048c09480df228a451e29f81e4a28b318c8698c80a287070c8a0c0c3227f031c66e513d82fa057c63e81c3035a013c05d9107051a09cc054871b107a1c0c030823721f144ee4f790250e0e070c0e781cd035a013c69f8ce31a42030c03b82b9227602a4871c71b0e3e20f441787490e5a438a89dc1cf2272356c7bc8d4f087e3582812c707039e0734812830b1a7d44e605a84431a9e35cc89bc5c70c5940963838219038607340d680b5009e1abc81282e91a02333c0a19089226644d467e8fd505160a34012802902f21054674817d1a0a01e489b883f0e220204633911119fe0ad41278fc8a26f1d2c0f15135843244cc84487070386333c0a181cd1a020ba40d6804f00ee0ae47e25133805e00c463390d31909409605a9025226311042238fbb225f18b42e38d4ca04b1c1c0e181cd009e40943d5883d0e0644bc019913119ae030c0a1806104ae3502898c30b0e0d44be38381cd061633ba896c30b1a6d44ae35c91298d76190a812c3050e0e07340279129061602d40588d371ef2105469a8029071a12a48128234a2530c1438381cd009e44a4895912d0b62413c89785c7061634d2897c30b1a8944b605a862d19f544ae03c89ef0e0e070c0e681ad016a44b4316807913de013c2d8904f0b8e34d466c912b1a2d44b66a28ce71a4a44ae15c900ca25302c40278237046616c4827912119f6095c6ba51218b8e33c412b8d50963716c411847079f96073c656911f039a328c10c8c9d13de327c15c81c31932030c0d6804f00ee02a438d883d0f7a02d465886290c5e32a4201c56108bd08660e181cf039a3f2c0d6804f04321c1c64c8ca3195a030c15d911f08064484054871f105e1d6c8918b1aa0ab16c43168cb096371abc7e8821d20aa327a201cfcb039a1c1c65182bb0386326406182190cbe085c18f804f1942090c44184028e0f070c02f8b1b0e0e43ce061907f19a51c1e58d870721cf090c11e8cec8e0f08640e181cf1f9606b4027870705763fa487381431902338c8698c6300e644743af87ed21e544763578fd1043a41546684fe9809e41043f6875f043a003c0028fe8963708640e181cf035a013c3578cf90e0e0aec88e8b1b19c6050c82087ed0ebe3f4410e9125a0aa3482820c04f0e161cc4820511d99f21c1c15d8219038606b402780c30176318c86991111902334409f80df1fa23fb40914b1b99f21c1c15d8219035a02d40278b1b10321c843ae821d0446002c2d880a90c5a3eea58dc219224a2c6a819d03304452c6e10c8fcb039a197c10b831f0386073c05a86bd0cca1ae42a1853b19ce18b42e8857507ca2c6a383c219039a070c0e781ad009e1abc86a8cd71a7e030c0a180610e061c1c41e882f0e561d3488e51258e9e1cbc0d6804f0d5e050c88ec1230252037429b817902fa079267cc23d049633e288cc8190f3d438e0d6804f0d5e050c09181e301ba447210cc1cd04320c3c88c824b1a814006054900103cd08660e181cd1f96013c3578c991946030c15d8219222e090c2018377110d100e7e581cf195a447c0d680a90e3620f43b982c90c5e438a10ccfcb039e32b488f81cd19460aec0e18c99018606b405a804f0d5e4484054871b107a1c3c8928c5d005e08648738c7b01d605e40be8083082e1044653841d195108667e5912518ba00bc0e78cad223e073465182bb0386326406181ad009e4484054871d107e1bb438d883d0e061c3c0af8c7d015a1abc03082370432100c0bc817d0102449e14682d488073f2c0e18c99016a009c06e80eb082a005463d8ca70806063404151259f96073c656911f039a328c15d81c31932030c0d6804f224202a438d883d0e06434c63d8031029e0184891c23d1935448603b8073193e444462e511f888a111c6538f79194944660e181cd009e1abc18790d519ae030c0a180610e061c1441e883f0e361cac3889119013e0acc15b8d271a263f54888828b051a31b40128081223b05f40bc5119839a070c66b81430186073c69f81ad009e446464580df024a12a469a8f791a6e01e488dc445015144660e681c319ae030c0e78d3f035a013c8698c6d00e602a42228441088e420469b51179a4e) (q (ReplayFast.packedGroup 6 0x117c034908b0f8143ae0278143095243ac0925013a02602d435c86bb214a34c2891c2b90686004c204827ea23f0974378c04f0de1441625484470df20f62878c0b5009e356c7bc84151a9e0e341ea50ef9ef2356a844c4a9210d404e8959089016a18a48098d74a19f050c87750898e0e27bc05a912b0c521cd410c86af167a444c6a2507782864412822cd530886357a686cd3f03a6328a67cc71b01512bd6027806893d30d0c51d4715a2960ad4689470795ea071467c8ccf0186086465b80750e0e06b402789e91a164224054871b107a1ef405a87150c5218bc2018d0699f31c1c05a87150c5a16c457a81c513d208640278cf9198e338c03a80c3208a343482ac0b50c5a199432f85d11ac23de421e8d5aa08b33e44f4824b1add34360d680a90e3e20bc3ad86af1e8a414c8924cf98e0e02d438a862d0b622bd40e28219035a013c3578cf91a1a32cc06190cf1fd60a2c01481f7082a3d1403c8cc29fd740b465c81fd1e89343667c8707016a1c5431685b115ea07140d6804f00ea34347f1913f21e23d127f1c6af03ee07f489a4d0d80ea33e438380b50e2a18b42d881ad009e199432f86af018617441e68f791a1a07dc0fe828b0a0e426a686cf45088211146aa4707816a1c543148af5038a07444f4870704321afc35e86b90d5e343415d82b3056e417466b8d3f1a26349c1439111059e35040d38c6d0aea34e41258fe29a1b02d438a862915ea07140e889e904321afc35e86b90d5e32dc6678d011a160ae415a8cfd19fe0a1c88882cf1a1a069c6338ce90aea341c12b8fe3830215844b1471595ea074438a8faf9a1e0aec6a247159f5e2bd40e289e9043206b40278d0f1996339c6b98fbb00ea02a438d883d0e0633ec0ab87149fb741146ad4fd78e3620f438180649f5f2bd40e2914095eb1c1c10c8c9713d232b405a86af15ea327c1458029082a3dde2838ca69e8b3f5c10f4af58e0e27a4656911f193a2bd410c8c9700ea06b405a804f056e32c431685b12246087c3af87ed0e4602a40638ca893d31c1c0e98c9d224627a2655c43d015127a638381d3193a2bd40ea8ca3057602d402789e920aa087a57ac6af03ee07f41458c9e93d3074c38381c91932030c10c8c9700ea32740ea8ca3057606b4027875f0fda1c8c05480b50cca197c658862d0ba232a47bc843d194d1c1e32f811d0e0e3ebc4f48375061e0c7c1238f451eee3f6c05d8cab061e0aec0d6804f15ea34bc63b8149222244147f18d2095eb038c18782bb016a013c3578af506863fac111821d0b6207dc316828b1a493fae0d6875f0fda1cc42a1812a9fb70c3c12382bb035a05247f44f778e0e3ebc4f4830f023a197c1ba831f048e0aec02780c51eee3f6c6b98cab861e091c7a28cab160d3f6e02782bb061e091c0628f771e8a01d410c81ad15ea1abc80c9113051a0a1a7bbc0b50c5a18a42d8862f1eee088a7a2c2bb04323f6c7d6875f0fda1c8c3858219035a013c66280c7088202a4000806493d33ebc12382191fd632f43838faf023a197c18f913113d23d127bbcf7705913fae08e870722623d147d7821920ee32cc1238feaa26b0a2c66851318392075466b49e9861a27a2413c845104e19524f4d0e301c601d40d6804f13d208743af87ed0e461cc409584a91a6a3de469b84450152031c69c49e9816a1af435d86af05660adc6938d131a8a0a2c14391110c5200a463682cf082a34e421a8d37083a27a27f5c0e31f5e1c1c08e804f0d5e41dc1c283051fd6141c66d4feb835a02d43578f79082a336401484a9051604ac668872f056e3fac7e84f459a7e41dc671471781021c5c3af4cab861e0aec08e81ad009e017c0e48f451956441439788190eba447411e8ccca1e70a3413c4f458392038c03a8f4519b233740e481ad015a013c063843f0152421c38d871f093620f4417854f0f7a1d6c2ad911d08be08dc121862f05ba334a7a2c1c900ea06b40278f79096e336c2a78407080a156c66e80c71e893f6e66381c919652bd629a811d0cbe1abc333853b0a862bd457984f509993ebe3838ccf0392342c10c8cb7016a1abc7d78cfd051600a420a85071a093ebe3838ccf0392342c08e90771a02086465b865f0d5e199c1a185070a8634147ed8b328e0f1c1c08e8fae913f0a348564715809e08f401980608e0f1c5444f87068e2b227c0ec811d0432075c0a180c3035a013c65b8d0101c6441438a90ef0e5a319c0be817f105e32143ce90ad21e633f415c910786860dfa44fc30d113d43ce146804f222233fc67482b5049e00cc161806121161dda38ac219196e01d40a180c3035a013c357818103c63f343a78343103233f438a8287051a00bc0404fcd81c601d43a5816c8dd33f340344391843232f4071807503b204740eb8143018606b405a804f0d7a1ae40318703107a1ba43958015024a0e3424d84150a9e34dc2bc8391072634cc1f68d34a1c71abc0fb81fd20f91d2e39c8737105e20fc396874b024a079481dc49b0ab6153a44fc30b1a011c1e10c889f196a050c0618219035a02d4027823d03f241043f68ccb0ebe1c1a812c1430186090c1598fe8913f013c0a181ad220a1cbc40c875d0e5620f438180c3016a33e40308005006633ec383c2210b6218b2174c04f00c508660d680b50d5e073c0e182190e0e409444f8d0b199e44d467e8fd50516) (ReplayFast.packedGroup 6 0x329468b814318e21d9441791211fe1059668681d303aa1c1c4f78d5102ca436c6a241659a1a07540e98d5104321c1c4f7902d035a013c054871b0e3a1c7c41e883f105e1d243b1872d19ce05940b3817d03a6086438389ef205a06b40bf818119e2050c89e849b0a9e156c0f34cf1a28631ea638c17d19b205fc0c08c8d18e242b48798cf09aa309dc10c870713de40b40d680b50c5a44dc66c8ca51a2e34d415c9121201a33c2686c21921e2075c39a870704ee43bc05a804f226e343466c8ca51aa21f040a1825f1fe543c6383827721e243be05a91271f76353c89c90eea24f44dc6a784411a9943c638389ef04ee31940e88c6f0572086481681ad009e02a438d883d0f7a3434809cd730a0e3ee2686c2770e0e02d431491370c5e353c66c84031a9931be69a8d3f1ef2141c69b4c65a136227e2838d2084ef09dc39a889f04ee351244fcd0d04ee086438389ef205a06b402790db01521c7441f87370ec6319444f81c518de404c0b68d25001e0384071827918f60a348158c9b052e3172809c70713de08648894c6f82fa086438389ef205a34340d6804f04ee436c0548c650e3a20fc3b181671a4a31bc8098c7921e20a3489d50f1816a02b435e86bb0122025c00e8049082a10c2809c187192931be05880ad035a1c1c10c89ef205a404c686827721b6013c0548c65113e072469290f10e3a20fc3b180b50d7a1aec893912b226a44ec14690ad18de44fe8928434a277086438389ef205a09e40fd8cfaa24f1c1c809827713de02b435f86b90d7601ec156863905b5319613b90ea913f1c1c4f782771a4a227c10c870713de40b468681ad009e09dc86d80a90e3a20fc3b18737068631940b6501d882e1042641c049012131960078279051a407244fc17d04321c1c4f7902d1a1a06b4027827721b602a438e883f0ec6059c89d9127000a00cc6418ceb18ca227c13c512784321c1c4f7902d1a1a06b4027827721b602a438d883d0e061af435c91270aea074c8a3913f193232048a6c13f00c544fe0bf913f18f5451e35c86bd224e15d40e9855b0e0e27bc10c902d04ee436c68681ad009e02a438e883f0ec6059c89d817d0e3620f43de80ad2256450c89f8cdd18c6024c20b8458a27f086438389ef205a34340d6804f04ee436c054871b107a1c0c0a18062a24f1c1c4f78219205a09dc86d8d0d035a013c054871d107e1d8c0b3871f105e44ec0b2817d0e5a449c0e9854f093644fc8a38c991902452609f8124a28f05fc89e8c7aa27f086438389ef205a06b48a1913d18c6334489f8ccca287327c62e8c9b227f42b4879c1fb21e544f60278143024944ee0c08cd1199a07ec14b8278a24f09dc10c816702fa0dd40eb912702fe060464a86bf0cb203a489582ff022144d605a80ad0822024c63991318a0e31da895c70713de09dc86d8d0d2026086481681ad015a02c4025804718d243c4637512784ee339a892c3970829407610c870713de40b468681ad009e09dc86d80a90e3a20fc39b871b107a1c0c80980ad05aa08dc0328003005e00cc0b68ccd203a3192878c04f01521c7c41787af0e3a20fc3b1871b107a1c0c01a838f07aa01942d88237046207dc89382789f9b013c00d802d1f9943ae10c8ccaa1b70ae46924b1b846e2c6a7e6c065046e08c2686c2770de310fc6b2437d82863f3213bc3cd016a017c13b8443087e355420a839707f109de05a86290c5e18b42d88707043227bc81681ad009e09dc1be8d231ac60ae40548d0d0e3e116c41784170f5e10441ea83931ab90df613b80b50c5a16c410c870713de013c37890db06fa0f641ea84a9071a0e4c20a8ca7038a336a1bed02d035a1ebc3d8882f10321c7c39780a90572334465c81c5193e038c254837d0255436e02780b5035a1c1c4f78219205a18b42d882771a1a18a431790eb0392348486d8d60a1d71bc402780b5035a1c1c4f78219205a18b42d882771a1a18a43178cd119ba436e15c845f0152156c39287b521d51bc602780b5035a1c1c4f78219205a18b42d882771a1a18a431790db0de2117c2ad90eb0f5e1ec441788190e3e1cbc05482b9197234840e9854f193e126c0a180e3024943ae02783d907aa126c1c9854f21e11bc613b80b50c5a16c410c870713de40b40d686f0a1b7013c05a81ad0e0e27bc10c902d0c5a16c413b8d0d0c5218bc20186f19a360ae412f86f09a1b1f043e3882f0f461ebc39283d501520e341c982b919cb105468c43918ac2443a13bc0b50c5a16c438383cd043227bc81681ad0d7a197c35c86af0cce0e4463e8cbd1972332466281c703a20754659857509a6325c663825f0ac212a4378827716910e4605a862d0b6206b41c88d41038e07440ea8ce5195e43ac6b74391816a18b42d881ad009e0e4468690db19ae071465180e309520f643d888190e5e052409250db835a013c0e381d11932052412f80e3095201a47f381249a1b44c469f81c719c50e4605a86290c5e18b42d881ad009e436c29a81d51a1a34e40a180e307220f543d587b1107a20643de872f08be40ec0924391800e004c1c850db816a18b42d8804f21b6055c12f80690e0620f43d583d5072643c286dc0b50c5218bc31685b1035a013c86d81d1224a43ae07190eaa1b702d469c856108be1f0441787af07aa0e341c990daa24b02d4314862f009e32a42b0815704be)))) (q (q (ReplayFast.packedGroup 6 0x401c69289ef06ea3ebc0dc8075009e02a438f882f0eb634944f78d0f06ea3ebc0b2804f0d5e33ec11e81f9051608740108025060a0c3c0998cb084ef06e403a816508a615542ad8ffb13de44dc3148d1721ba18bc13b87ab107a1ef422f8d1aa1d70c3c7f450dda0ee352c85ac43d1a9941de221843f1aa9414615a82bb19fd3fee0b28ffb218509de0b284530ab2126c02790dd04ed3fee2298fe18ab2155435e86650cbe1ae431685d100ba3f0625b857901b202da5a4c0e3061e421a04bc097169235ca39ac7351a71351e06180c71a723f0466e4b49812e2d246a24c71860a0e2a5a4c097169231c40dd80751a8e031c6b24d4785723eec02780a90e361c7c41e882f0f7a1ebc7bc8d531f76359402785430a760f4c22c838d082e104a638c09718e2351639a8d4498e3025c7f08c711a8d3f8606280bb018e346c696911118e9351e04b83751f5e2d247dd81bb00ea013c054871b107a1c3c6a34d49805e02126a3c07502ca1abc692828705160a34014841319f6105c6a48033010a31e25a4c507012e357a0b4c3091a09025e04b81691ef2113420884151a9e105c1c68d61087e031c314862d0c5e16c422d8f4719c908660628443223d05a604b8d6102ca1abc0b48b491a4208640dc8ffa843318b42d880971ab610f4063807502ca013c3578d471a7e0e2c10c8d511a9e44dc6858d6f056e07f47bbc24b1e89354621e804f20a1351e31685b1087a031c03a804f057202a438e871f107e20bc3b187af0eb6448c6728d4f226e342c8758d6e99cb013c1ea4b498c52059435c86bb0d5e0a1c1458021163702dc168864282d3025c6ad8d6102ca1abc0b48ffa84330c146ad843d018e01d402787af0f6220bc40c871f0e5e02a415b8d0b1f820c4467190770e9505a604b84511a9e0e4c057843d018e05a403a804f0372086469082b901521c6c38e871f107a20fc41787bd0ec61ebc1ea85b10c4a18bc22d8417080a106420e827d1a8e31dc14690668433013c4f78d0b0576086467b4707818a02ec635416b8f7a116a04bc1650d7a1ae435d87070c52025c208816b0829025e04b90b48e0f05a404b87070a0e06ec03a86bd0cbe1ae4357866708a211346a58d371eee134c3a584a90a762d247e085748e0f141c0b286af1aa23fcc1c38d12812f059435e86b90d76025c2268411082a18a40b5c023072e3f8405b409782d60ae46728507037605a403a804f0e96355407180c7088202a438d871d0e3e20f441f882f0e061ef439b87630f5e1d6c0b680970c5218b431785b1215a352c89b8d05061e07f411240979aaa110406380b3015e11446a58b1b012e09e20b5c507037601d40b58707089a008c20a49e9852627a2672c05902d2059435e86b90d761c1c15c8ce5089a104420a80b70c520e5c7f0cfe10871339628381bb00ea013c6aa80c7088202a438d871f107a20bc3de87af0eb63394314862d0c5e16c48568d4b226e34146ae90eb8496414a856c441018e013c22f853707b1339603a85071aaa031c0dd804f088202a438f882f0f5e1c7441f87630e6e1c6c41e87bd0e0601640b280af08a2352c58d8279012e05b406e801107a6126c09a4b1b809e07dc009800503fa0f540328b1b1a09025e0be86bd0d760a346728091012e01242184ce59aaa1104639807f0a761162383c507037601d40b58ff30e0e426a0b5cd55088209da0b4c16902d633940b286af215a3fee1c38d3e99cb1aec672844d08221af420a83970872008c7fd4ce599ca42d62838d5182ca1abc1c38d3699cb141c35783431aa2008401180b305163392856c0750d5e0d0c69089ef1fe60a2c6858d5b03ee0aec67b823d0066358402780c7087a3d1405485b10e3a18b441f84510dda42d46a74f779aaa11047bb4ffb82ca1ae431480b71fc3034c3214f7782ca013c3578d371aaa031c1c583050622341415b81fd048e3f840544d518a0e05a403a86af0686354463289ef051607dc7bb8ff38d5e3fc614580291faf113420a4f77809e352c6aa8d0519e611440638441057608f431685b11e8935461a181690e0f1c1c223850700ea059435e86bb04ee11342088415072e10e4686c0d1016d09de0278d191aaa27bc06382768e0f111c283807502ca1af435d86af0e0e11342088415082e00a41c68397087234346a8828b1a35354603a80c71ff5343635782b5016e0a2c0698d108e0f013c66d8d19018627bc13bcd05057633cc10cc0a9047a00cc7eb4165843205940638cc5016a1c1c0b280c704ee44bc6b24cf19ae612a4658427784ee059405a81c9079a031c05d805f1ac231d42838d55082210b41fc4277a28205963838219016a09dc0b28cc1226e43aa638c9ef1a491c96027800700c50df639280a882cb09dc0b281c906fa404a3a5cf7719590df610c870713de40b405a827702ca071c67881ad009e072487780a90e3620f43de8629226e18bc6a78d4d0a0e116c80e8d4a82cb09dc38381ad016a34340ea81d302ca35443a591371a8a0d0c6588ce7009e0df23a5c1d303aa09dc10c870713de40b40d6804f19b2329463880e302861d2a6a8c9ef1a2e44dc6924cf199e20ae469a91371a8933c64f78d131a2e44dc86d4c71994a345c69a80e32215059668681d302ce05940538c7104ee401c7dc46ef905e1bba638c27704321c1c4f7902d016a013c316913719b2) (q (ReplayFast.packedGroup 6 0x44e404b8c7d080a116a80ed139211218a4317862d0b6209fc15c8077012e013c21f914f195a02a48ae871b0e3e20f441787bd0f5e42b422d901d1ab544e604b8165018602ec0638cdd18ea40546625089812e114c6568451089a10ec059827f057201dc0b2804f0d5e02a438d871f107a20bc381872d211245a489c8cc522a23f2c0bd8ca901ba03ac2549149192145a604b8165009e1abc6608fcb02f6329401280dd01d63234018813f22c70184091915f846e0c141175139812e059402786af22ba330c6ad8fcb02f6329c06e80eb09524524647508984fe01dc15c809708a632b421d804f01521c7441f86ed08a211348448d6d1a0e44e46aa508980ee025c63e8165009e1abc6608d031a9605ec0fe840901ba03ac00a8031191935b604b8453195a113421d81650d5e45746618d5b1a0a3f2c0bd8ca701ba0c3c844427f812e059435f86bd0d5e35b48b189ef1a3632e413f8ffd02f603ac8af906d22cf034c06c81aaa2bf025c65c8fcb193e1abc0b2817b01d6321c09f803118fa013c226845308a24584690915f00c71024254806307a645968028702a2c735b404b816522c642e4316862900ba0f342d8911f2136346c67e8079087a0aec7e08cad2255458e6b68097089a114c228916322be458465682bb227135b605d80c71ad944e603c843b012e013c054871f105e1ebc8ae8cc522a244e47e5904f1951457e04b81650d5e33048af8d16a2c7025c0b286af196e457c67e5161812e05943578cc31a32457e826817aa2bb025c63e840502d532b60de81c1195a3f2c663416b80f2013c37c80a90b621c6c312883d0c5e05aa37cc04f00f21be46a8515b887643423c3c28d0f0d456602782431f91455e1a18d44a2ab34bc2548ca0a2a7190c312427f887610fc21e8fdb1f72155489b827f1a9545462298d60a14b15648528554a29f059402785590aaa126c2ad8fcca28f43b40f35143837235128a0c1b9037634fa819d033015144ee15b8fd0a27316d46b14fdb888210f47ed513586120892895c2472243013c054871b107a1c0c03280051e89447e357828721e70b4405b50e78092024a7f0c5b51ae9351e1e9838d072610546af47358b6a3502378cc6d2222344a138c65f063204e204bc2711a8e1cd404b81650de215542ac82711fc235140b2865f0d5e199c89b8d3507160c44852c4f5099d3f861388fe11a894236054903502493f8637880970d721aec7f090a4a0ef05947e94fe182ca3f8239ac6f104e241dc84690d10e69423604b81650de215542ad8559093609c46a2804f1f99420627a8578a0ef1bc404b81650ab2155483b86bd0d7241b427a8ffa9f9b10fc314862d0c5e16c47e65077879a1bc413890b91a893f361ec8f4708bd1bc6138809708a6351213bc02f0726107404187130e2220bc41f87af0f7e1bc2138c09702ca09c405c80c5018e34b413b8fcd20da3f346a6805d1a1235927e6c44f1a9909de13880c70172059413b8fcd20db016c05b4fcd879a42e46b24d6d98ea444468d4d579a4a444463c427784e2031c878809684e3025c0b282710802112c2aa827704fe1ae435d90a51f7109de13b809702ca09c422585550d721aec21f8d65214a09fe20a83970046104435d80b701a607d213bc271012e112c20a81650aaa104420b838d0ab2126c13b82b900ea06e402780a90e3620f43de871f105e1ebc879855b08b24202138c2770372025c0b2827f0876156483b82711a96017482484b7194e355c0a58d6d226e357a6b6cca708760ae40b28d05061e3fa41218d5f1a1234aa138c27704fe0d0c20382709a13199432f862d1f821742034c069211a079a13fcfcd04ee0ae403a81b9009e02a438f882f0e5a1c6c41e87bd012e059485b8559093635b48368d0904fe2d246a59049194d41b60b285550ab641b26b6c165216e156424d804f1aa6447c25b80e3024a052c6b6506da25e3dde314862f08bd09fe04b8165216e15542ad8559093609dc15c80750372013c054871f105e1cb438e883f0ec61c6c41e87bd068614d468481fd04fe10145a4911f1eee439c311862f1eaa41b465450e7809e16c48738f44a23f354c8248cb0969306e403a8b489eef42dc02780a90e3620f43de8165223e3ddc6a9805d1f813dde027862d0b623ddc6b1511f82ca42dc2aa910b8ab6116285bc44f08a6354a7e6c277057201d40dc804f01521c6c41e87bd012e059485b8fcd1abe114c31485550c5e3554877c55b08bd3f3602d8277057201d40dc804f01521c7c41787af0e3a20fc3b1871b107a1ef43818343012e059489190ef1aa21bc41e985b1082e101420e849b1f9a09f42ac828d015e114c04a8c78a16f0f3404b86650cbe442c6af8453216d442e13b82b900ea06e402780a90e3e20bc3d7871d107e1d8c38d883d0f7a0d0c04b912321de059402786f107a6101424d827f0ab207f42298d0ea1df059402790ef21e3114c6b246f1809e0f4c81d845884ef025c13b840121e2442c7f986f11f71442e200909b087e346a878c44b082a00a4357828b21e143ce02783d2a1e3059422585550ab610541c68411082e100484d90f10f5620f43de84591a3543c60b2804f21dd34260b2804f1a0641242278c9d0ab2038c24d84b7024a052c68450ef8ab2126c1e94fc18d7a1ae422785591f8215527fdc0d90af109de04b82771abe) (ReplayFast.packedGroup 6 0x1c7c417875b0e3a20fc3b184530a9208dc7e882188a93114482b8453015e0b5414682c70686340469a8d4103fa16d411242c784f207f410ccd0502cb141c68540978a921892041cd19113e32e2031c453217100c683b809702ca1abc0188cbd02f6009c0318d37082a11346a24063812e00c482e8cbd0d5e05940bd80eb191604fc06e801f004a018c10c90d500f2020c68089ef0e2a351413b816b037e430c69f416b809e05ac05442778876110c89b8d3482d7013c38d871f107a20bc381872d22c5020e03c80970062417465e86af02ca05ec0758c8b027e3ff40be80630432435469390790e0a20fc388816b0362335c69c901518da1074041416b80c600c4693809720ba32f4357816502f603ac645813f043241e4381883d0e561c6c159807901ba013c05481250876111424d85591a7d00c6031809700623de40b589ef0e2a09dc3838cad08961be4163470782ca1abc38390ad02f6086401380eb082a10ec0278d2519623f1464a4707812e1be67e58cca84ef1134868416b80c600c4828816b02ca1abc13b817b004e10548b38d6484ef4144856816b9ef2025c0b2804f089a3fcc20a8027072e3ecc65f8cbb198232dc65c8035018a090c0328703107a1d6413f9052806300c48568fcb22d200c40b58fb9006209dc4f790ad0d5e05940bd80eb00c608647e5809718fa436c02780790df2101c05446f999621c6c41e8703009e1be464a4277806242b47e5916900c600c40b58faf215a1abc0b2817b01d608647e582770e0e411a13bc0311f5e018c856809718fa09dc2038fd500f21abc0b2817b01d6037410c8fcb009e02a438d871f107a20bc381872d19e2340c8998c9d190a04fc85880609a0701e47dd4cf1809e3284644909519fd09de357816502f603ac06e8fcb229d05ae018806302d627bc8568fcb043245a485686af02ca05ec0758fcb21b60f34822804f19e209dc8b78d1884ef1abc0b2817b01ba3f2c86d83cd009e197c3338079196202a438f882f0e5a09dc2ac85550936133c2b590e9024909de86d804f00f202a438d883d0e923f2c65886af02ca05ec0758ffd02fa43c413b90cb03c644aa678d0ad0d5e05940bd80eb01ba3f2c1e69045009e340c03c80a90e3e20bc3968cb119e2452464a4d03809e34646538c8f1ab601dc09f84a9211905ae1e68031012e42b47e5816b195a0b1c8b390f082d7018c0188faf215a1abc0b2817b01d60374012865f1f9608641e686671a0642940188faf00c642b47e582190d5e05940bd802501ba03ac68183cd208a013c6b680a90e3e20bc396816b0062018c7d790ad1f9635b4357816502f6037410c83cd208a34a46b18fd51f770a348ac4d6d80f2357a6b1cd2b222e32848aa8079210d34a67dd90ac9a071abc1459096991b141428188248e0f34146538c8f04860c3c09f8fe8858f025c0b2865f0cce06f40d98cad193215642aa856b099d08660b280c3018a412c383416b993a32148429148806300c403190d08063018c04b8165009e1abc059843b08a6114489c8cad02d63f2c0bd802501ba03ac1458715043234a46a58ca5191a01e4018813f01521c6c38f883d105e1c0c396907900c2048c8af8d028433018c357816502d605ec012828b0e2a03ac7e5809708a632b405982c7211216c410c4715a2961c546884219a2e2358c68d8d551a5a01dc10c46f980624532163c6af02ca018c0b5817b004a0a2c07580dd1f96025c2298cad227210ec0279051206a01dc054871b107a1c0c16391391a0e32a46488d2d027e41e2163c06320a2025c2298cad22721abc0b2816b02f600941458fcb01ba03ac81a80771ad905ae04b8453195a44e4228843b015e013c65d8cc3198a330415a807902d61be420b8419083a16c465f8c5f0092025414682c680c7018c6a280632136059480e90aca29f013c6588d251a1e06f4187914f0e5e20643ae8fd1049635d27ddc097195a1abc0b2817b01d603747e5804f1a4a35cc8a780771f761cbc40c87210152030c05d912aa03b1afc35e86af2039426e0318d650166018c0b286650cbe1abc8b690b7213642b47e5817b004a42248ae8f790b9545761f18454a137025c8b690b7195a018c7d780c70876059402786af215a3f2c0bd802501ba03ac145909708023de484d8d03194a323403b830f027e40c284bc43b009e457481ac43b009e017c8b08cfd193e01e418780a9206a425a8b8c0c70876013c37c916122df329c6478fc580ee00c409f8fc4a2db197c03190ad1f96459c05986af02ca05ec0128665079a172c844516b863608ba8b3c6af02ca05ec012828b01d603747e5916722d306f46585167a1b6031c21d804f1a4a457603b80a90e3e20bc396914f9a1e013c6588c95212b0c3c84a512b99ce405463c50ad812e332a844c65f063608d2684c2bb19f909fe2da8cc880c744e404b81650d7e1af4357827f197a3ff40bd801f01d6342404b905d197a1abc0b2817b01d6322c09f90d518fa013c21d844d08a6114469b8d3f00c634d213fd139012e059435f86bd0d5e422413f8cc5203b3ff40bd801f01d634268b380b684ff44e4844809702ca1afc35e86af203a09fc89b8cc11ffa05ec83680eb22cd09fe89c908921723de402e901d0c5218b42d8827f057201dc04b8165009e34246568fdb01521c6c41e87bd215a44ac68250ad8c5e))) (q (ReplayFast.packedGroup 6 0x2be2578c43d21c6014c03a81ad018226261248f4480fb018c0168083079a074c637406380c6357c03e86bd2222197c03180830cb2199435c86bb0e6a10d42e685a907e21a943acc6b90d7618e46b28c791aea10745e0407d8cbe01f418f806301061cd469283430d761af46878cb1061e1d6203ec02d03a631f4031c08300ea00b40d680b50cbe18b431485b10c5e018c6828d5d00a60aec03e831f194e0c3c04281fd044a1d6c417879d220d02163578d1919e60a1c11f82cf13cd01f66aa83cd035a07140e98cdb0e0e356c7ed839080c700b405a86290d7e1af432f86bb0d5e018c18f898922220a1c21a82cf00fa07240d380851ace0c3c64c8caf18ba326c0c0823f12b502160428167130101f628380b50c5a16c403a81ad19ee1d2c63b807d20aa342c6b08d6f047e014415d80c12065262632f8063063e00b405a862d0b62020c03a81ad015a00c435e86bb043226240e4872f15e20d0c57b8c9d1882341c667805101c6010421e80cb01521c7441f873702da05f457ccaf301252bde0e4830903fa014c05a862d0b6206b435e86bb0d5e021457c82250862101c3af87ed0e4602a41f7854895e3072403a81ad015a02c40188c431a36334467e8c9f008210f40658053061e40cc11b80708e5f1afc35e86bb0d5e10d40d38af10686021457b830f1a0e333c3978c6695ef1abc64c8ca90e5e3172578cd1b19a233f46348c9f083a060418789829313197c031831f01060f3401886bd0d763d0c632807d06861d66579808480c700b405a8629015a02c435781c503a61d64888828705160b3c00d807100ea00c46208c3518a2313461e8549187e014c15d8445083a018a3acc02d03a6020c1e68075043231942838d0b03fa014c0e981c5016a18b42d881ad20aa338c6b087591add21f63578c7719c63584397c181083a2632042c6af15f210145784083805a02d485c8d45005a02d485c8d5f005a02d485c865f01060c7c04281c90cbe19942ea86bf0d7a1abc6878cb11aa60c3c6ba85b515ee444c0b39111034e2622042c02d016a42e463e4083805a02d485c81d318f9018e01c906a805b018c66580630d5e00b4145802101060f347e090128107018c0168083010a357a377c4691e7902163578287051a0a2c82b81f704de01d46588d651aae33ec6a980e30109020e357802d0e5e0a2a031c6af005a0a2c88886bd0cbe1aec33384350106114c2288063198e330465e8cc3196e331462f872f083a0c7c64b84d3061e12a45874063805a020c228845300c6351a041c6af0516008488f862880c701d4041802d0d5e0a2c888806321ba1cbc3778d05194e352c6aa8c731ab60aec18780e30e7312a406090868ddf018c82b807522221abc14581f7050e0a343a580e30a0e35846a78cf718ee02161c98039083a030404280150dde1c4a397c0250042197c65f4271a0d20212016c02d0106450c665408384e232f40de8cad0106325a138c1b9036e45046518083a092018a016d02d010609c46658c8d1a1235146af865f063e08641e6873501ae00b4379c3091acd01f6283874b061e342a016c3430d5e21f457c84070a0e32c420480e31a1e35cc85b81fd0ab2126c5a4812b0e5e1cb440c882f0de61d9c39c801504f205b4016807d051a05f40488c789a1309c46a28c8d04e2332c32f8083063e0d0c6848d631acf0c2c64e4d63861e32c2684c65f0cca17543578af71a1e3f846a94c8d84e23492579c3ef086109c632f8083063e00c41388cbd198630ec65c805701ae0b1c65b8c97061e1c9c2f885ef1866197c357866700c633042698cc709522bcc395c6d7067e0d046464271810609c4684805d08a218b439583e50ab1342632f831f00c633c46848d479a6e34a62838d3e9a13199c32f806309a61abc1a1874b1a1234146a58d5b061e12a45794d098cce197c26986bd0d761abc3a585071a16353c1878af915e610142508af11ace0fcc2184cf180623d0a138c0311886346402b80d704e20b1e22880b684e3018c44f4083a05a0b1c0418ccb19e209c46659049079a404a138c73500b2197c684827109363d940be8319026603748ab904520ae05b439c882f0f5e351c6a94d099abe1af435c8c7d0aaa156425c857899e3020c678827107c209c405784550a9607ca681c3091a1d33c6041902d058e402c82482191a8a35941a19057087602bc02c865f1a1e339c0fe80cb01521c7441f87370ec609e41468fbf02da037465fc319026531f62838d728e6b00c462a408380b2020c06c80b708a2114c04180d90cbe199c13884c904ff13d40f9427180b209c2041c059043200c40418c3b198a32cc06b827e8107020c39a90b88eb309240658f448e6b412402c872b80623d0c394c0d7016d020e10c845301061c1c2838ce301964542383cd550196336a37ccd390196335a2a4c031187a032c62642c79a4a00c462180d700b202dc68c8cb908a6227a13fc0cb010602da10cc21905720adc68042199a12344a041c453205a020c10c827f0e5232f213fc43b08a2415c054871f105e1d6c229827f046e0b1c6808d350e6a414a163c1690a0e0c24685427f8876114482b80a90e3a20fc3b1871b107a1ef422980af05ba0b54317828d058e0d0c69c8cd7080634fa10cc43b08a2415c054871f105e1d6c10c8cb7198207f413f8224843310ec22890570152) (q (ReplayFast.packedGroup 6 0x9e44f78cd11a36345c065805507260f543d5883d0f7a117c22d85650832347c13fc3f31a2909e622190b4847f00c46218549189a312415c843d00aa0e4c83040e19a8e00b44f780e11a320d0c0188c4b01ae09846ad8cdb00b61af435c86af0aea35542b080710086010481790ab1321038663e9141005a27bc8168cf100c6020c070823f04c2262413c80cb0a0e338a13cc0a90e3e20bc3d7871d107e1d8c32c86b90cbe1a9c35785071a4235bc6a7834322462cfc1ea85df13d508fe15c889e81c310ec221912681071ae435e85750d5e015468b8d4f1a9a33641a185611115018e2289136805b00b40318cc3010608fc6658cbb198a03340e48cb700a601e465e905108a615542ac855b0936038457881bd192e41247e68cc0847f018c6618079005a331c65e8cad196e014c8288cbb198a1aa4070c71f105e1d6c65b80e11979020e0318cc3005a32f48288cbb196632f465b8727080e01e4041823f1989020e06481b300a602a438d883d0ee6020c164423f8c663322070d0c706123eb2041c2451991018e01680631a6e08fc6a28d011a4e0acc02980750cca197c35c86bb04f207242298083036e328c82486228107072469c80cd087a00c46238af10e3620f43de808301c109e66938d010cbe0c641208d3f228200c462382b300a601d469c86a90e3e20bc3ad827919460c34871821c84f3035402b86bd0d72071409c81f304fe15ba11fc063005a34dc6938cd7035e3404159805300ea090469c8d2719ae032411f871b107a1dcc16480838c663502031c0630106357a070c0d521de07ca041c063005a038404142398d5e346c4f48c7481c341440dc80750d5e34c46878d6500a610f406680a90e3a1c7c41f882f0e6e1d8c3ad80e11a06090480c8787043903860188c5501aa06e403a8d25222607f413c828d052631e4832902b02fa038464a408380c6357c041802d00c61abc3a581d30f3e0a1c673828d0cbe0c7c82881b900ea34c4064885b080e343c67d805304723f223cfc65f063e41446988ce7037201d4064885b080e32c402880a90e4220643cf81b91a1e349418791068107018c6af802d00c6020c698874b20a2343c0dc80750d7a1ae439780530d5e43c4143828d1f8608e467d474b80c631f20b2c6bf0d761abc157828681071ae401680630d7634c431f8d25068635943578f491679018e0169051037201d435f86bb0d5e018c143828b051a0084157816501a21d2c8ad80b7010611446828d2b19e6355482b823910f9020e35d86bf005a018c357828705160abc0b280d100420a3482881b900ea456c05b845308a2415c041850722a2431443ec0cd1f91059603186af050e0a340169051037201d40b28d051a5633cc66d8053047203248ad8fc882cb00b40318165016a43420b2c6bb0d7e1abc143828b055e07dc010828d20a206e403a803122b6059422980b7019e21f46224165a0a206e403a808310fa033c05b845120ae059403a81b920a21bc438f882f0eb61c6c41e8773226a16c4312862f0a0e338c67b80c904720b2243ec031188241fc84880531f91018e031874b816a18a435c802d2251018e32f86af00c634641a1831902d22bba354c0cd088202a22b9c6af0d7a1ae46ad85430a762ccc2b98b3480fb1c840544063805a41440dc80750cb2197c35c86af00c601f46838cfd19fe10f406683430e96059422985550ad621f4505828d06321aa44428fc915de0ca459f487d99fe33f468386bf0d7a1aec35782ab086a319c20e829314791d2e03e86bd0d72141c3a58d0a80fb00b4031807d218621f2578c43d2105282e02080d50d7a199432f86b90d76025421883ef0c47190c2e8862290fb014c82881b910fa227c1a181fd0a0e358421e80d500ea34bc06680a90e3a20fc39b876304f20a34832902b02fa324c070c0e102d921f635f86bd0d760aac21a889f068644c443e89898a0e358243ec6af083a28f414980838a0e34ba03ec02d00c6414435e86b900fa020c3a5c4530e5f155484085588107033c02981b900ea227c1a181fd0de21c7441f87370ec609e41469065010605f40b680e30e951bc611f8d2d19ba3584064911a847f10f405480cd0196334a041c041019e015c35f86bd0cbe1aec3339065012a069421880e907e60fbc80d407d8d721afc35e865f0d7610d40d3807d08a615542ac857909720c7c397407d80fa0d0c283887c80fb1ae435e857518d233446908d1b083a15845b24063a0a206e403a8031188231346218c4500a6033421e834303fa02a438e883f0ec609e41478c3e805b00b40318cbd199632dc15d8053198601e40d680b50d5e18b46648cc50b6210f403e9111051632d462f81f7047e020a03eccc3198a10f405a862d0b62332485c8cb7006230ec0d680b10cca199c03e80c10196317c659804115ee071457c407d8576014c1248fea80c7018c03e8d44810703047a2407d80c6340469b8031188e020c01680b50d7a196433286bb0d5e18a469c8d4100fa09bc88882870de233bc2d48435059e107411f8a0b07de1664699407d80c634dc69c843d005a02d431685b11a823404871805300ea06b410c807d03921be44c4407d8432018c03e802d016a18b42d88d411a72340469b8031188e020c05886650cce075c5788c6d00822bdc57cc19d01ea0f7c103802a95ef010405686bd0d76) (ReplayFast.packedGroup 6 0x5ec012916a847f020c02d802d006208fc36b8c46847f020c4f7805b005a3f2c35f865f0d760c6c87c822f055a05a400d909c82d3020c0168031189605a462a4239804e0f2a10cc03d002905a60188c3d036601e44f7805b1f961abc031823f0b6218b484480b5004a05ea041c02d1f96057c35f86590cbe1abc18f8083038640547fe817b032e0094859821902d241746808c6d1916344c86b830119de43dc186823882d31abc0e1817b004a42cc06c901502be43647e586f303fa05a211cc2f9144507f6357817b01ba007c0af90d91f961af435d80b7086a10ec2298451195a09e468c8ca71aaa31cc6ad8d4b00ee1ce2041c02d1f9603840af808320ba34dc6808cd7036207f411b830d04723f5416780971a8908e603c8d010432344c7e8875f0fda1c8c69c86f9195507f6018870f188d021606b900e810700b40af8fcb0cbe0c7c86c8085010644440b4c6bd0d7610d411c8d5e810700b40418727010a08dc35f8faf005a3f2c35d81fd055a434c1d790a319e6329c0b48c8f01be40a21d7ccb1075e05146734727805a020c387c0570daf035c03886a980861afc35e86af21bd0ebe65881bd192a3ffc06f83ae886f06ac7fe43af81c201e4658900701521c7c417872d02460c3c6874085805a020c0428237012e0b3c7ea81fd805a057c7e5865f063e4364357821903fa34640b4854883fb199410380571f9603840af90d90d7a1aec03c84070812101421b86a9037a0c2c57d84350862434c020870f03fa3f443af87ed0dea1b5c1d7802b01ba00540a28c81007a3332387c30b037a3214674910d20511b5e39187310152048c06f8c8101963242354c6af193a0c242a4caef04ea28d221bc6650cb21aec2d486b90cbe1a9c0708cfd19a2428464f8d1b19d6348c18780cb03f23d1458585d9160502160168fcb0cbe0c7c0af90d90d7a1aec357843704de44441458435004a3ecc05a8629010a08e6202823906162bea042cd0502d202146ae4437805a020c06b80570d7e1aec16a82ad0082427213cc40515f508e664e830915f5038602880531939020e7e580311882312c61e8c39057606cc1878c5500f2014c01886af189a152421e80a90e3e20bc3ad8083044a07dc0fe828b1885020e01885b10c5a114462985b5189100b635f86590d761abc01689ef01061c9c6198cbd198632e466585ef0be2038465d90c3196a0a9c17f8cc7051e289436b85050a0628ec170835b104903860418cc3005a27bc665806319820e4c2218cbd19720ae40188c3b205a016c13080d7198a038413c8cb281c301540d980cb01521c6c38f883d105e1ef43d783d50b621894316862f08a6100c6634083805a020c0708d37047200c462380d513de016c35f86bb0d51038635f865901c20d0c17f86b90cb2197c35386af167e2a4413fc3311209038601689ef086e1c540dc8083205a00c435f86590cca197c35c86bb1886344468c80e1046e348c35385a9054e33ac17f870f2056321c17c8aaf154e416c2cc827e8e1f31a483d80bf149a21c4383c4071f910386016805b13de020c0188c430cbe038400d902f045e3d9418d40e1806227bc62180d501c110de041802d13de016c35f86bb01b210dc39a86a984c21aa480f82ac8d5309847c34437805a020c06c805b086e098413cd01f04c203644f7805b0d7e197c35d82ad05b209e400d822f04620c6c87e8573838a02da21bc0d900623d0c0e4827d88a641b213cc26101b2038602d80708107020c69b80e10473351486884531a51020e070802d13de020c68c83430ae6430c6af4083810600b407086bf0d5227bc35d8c7d1a4a0d0c13c82a704fa401c11c80cf0d7a1aec5798094847300b44f780831a4a0d0c35e86bb0d5e10d411c888d080a222211cc6bf0d7600b44f780e10e0e0a9c11b80831a4a06e438a902d086e34c47a4823884fb1afc32c82ff0d760a9c35c865f0d4e09e433285cb0e1e033c35f86bd0cbe1ae435d8667012a419421881a507e60edc08b857901d209f2387c6650cb21aec2d486bd086a1d62383c02d01c21aa44f780831a4a0d0c13c8c7d00b601c435e86b9015a02bc3974437886e1bc466980bf18c51bc606480bd18d510de054871b107a1c3c21b8cd319da31ac0c08039052e020221bd07b1f8d09e635e86bb0d5e010c020902f008a42ac21b8995080a2632041c02d00c6038435c81b913de1c5481686bb21a2114c44f80830de21c7438f883f105e1d8c3d7912322a627bc03180830b6209e41ea85071a9d1aa667890c30e6909f6267854e81c300b4070827d0e69188e1f284ce84fb1ae435d863901ae098416e40e181c200b4018845300c618a4316862f0b6209f46238d3719ae09dc69c86f91a6a01541c983d50f5620f43de845f08b6159420c8d3b07e634ca13ec02d01c2114c31685b10c5218bc03189ef205a06e413e8d191aaa1c1c6a582b900aa10fc054871b0e3e20f441787bd0f5e117c81d83d884fb06e401680e108a618b42d886290c5e018c4f7902d047e098406b827905aa0a3431182b90d5209f439b8cd907260f543d68ccd107e07ec3b191028e6f0ae4146806304f218b42d880cb225e33d41c981fb22061dac3da83d484fb0d0c15c828d04f206e431780a90e361c7441e883f0f7a1d8c13e910303f6101422d8cf48d53018c229805100aa32940e9906c8c47))))) (q (q (q (ReplayFast.packedGroup 6 0x4a602881288247014409142fd8ce60bf2240c671090112163388484890719c4241447f8ce211fa23ec67108f9168e33785a28b3b19bc2ce459f8cde167a0fec67503f91dc641b88288edf20dc404476b906e1f623b1c8370ffd1bce42286f28eaf20bc3ab475f907a33e23adc7a50f311d663d287848eab1e943b847478f4a1d1a3a7c7f70fe91d2e3fb87e88e8b1fdc3ed47398fee1f4239bc7f70f751cd63fb87448e5f208c40a472d9046202a395c8230f711c9e41188008e472144407472190a2201238fc7a30fbd1c763d187c685d71fb4175471b8fda203238bc7ed0f191c5640c87dc8e2320643c5470f90321d3a1b3c83f06cd005641f80148e0f20fc3d446f9907e1d5235bc84d0d6d1bd642586b68de7210c35b46f190821ada376c8490d6d1b5e42386b68cab20b432a46ad905619521b3c79b06cd0bae3bf82ea802b1bb400a42778186013c13b46ab868606e415c837e8d53014c89d46a781c6014480b46a5819e010480746598d1e3e92279c69109e516be33a86ac8b5b19d47ab45a98cee16a2181c67b060516ae02d8f2a845f016c117423580b608d2118c05b046108ce02d8232892719e4249413380b204ca09cc059027104ee02c813a826f016409b413580b204d22a4c6770b5d126633b85aa892f19dc2d644958cf21262248c679092910de33c8490881319e424b42ff8cf60bfa203c6750d4d0fae33a86aa86af1abc1ab43538d5e0d4a1a7c6af069d00de2008036875f1a3c7cb437b8cf63dba180c05b1e3900c60188c4e85f300c462542798062314a13bccdf00c108fe02c8ff480d31594034421990461dba0d1c059038a04ca0d0c1a30da606820fec4f90d221a920b4c2b502cb032416141018c320ee421840e18eea1d8a05fc05d07d502a60e48558810740e43ce40818fda1e82038c30d1fd100f63ad882f0f3900de01686af070a42fc016c6bf0cbe1aec357802d02be3f2c041831b21b200dc653912d15de00f44f78d1904ea0a9c51a403d8cbe00b47e5831b01061abc01b8ca7225a34ac69b8aef00a20ad40af90d91a0a43240388cdb0386405463980bf007a059468c4071806e020c69590c91a0a197c0168fcb0636329c8968d370d5e2bbc44181bd00a20ad40af90d9019200f468c8fd5051a40dc8ad8d5e807b3f4413a8fce806f00b40af865f1f960c6c04180310d5e01e401e81c3202a3ff40bd817d032e009400f807120ba311c6938c6d1916014406a80bf006e02a44f78d1305263514040806304ee1c4c05b82351a6a20bc22985b10f5e413c69f40a9805a00f40e1901500e231b47fe8197191600dc0af905d00a2020c69386af02f600940be80791a020c34120907d056602fc7e882930e2d01c60168fcb010600f40e190151ffa065c0af865f06364364203840500e227bc38a80a903fa0c2c13c40a98d7e1aec4f782ab00f21abc6508c7b18ba327c01b80bf05260be451d837b04e101c6016815f0cbe3f2c18d90d9007a070c80a86bd0d761bcc21a8278807b01e4016815f0cbe3f2c18d808300e208dc01e905d19ae349c02881b1015234044f787151a2633bc1478d4504ee40da054c15f20ba06c4028807921b21abc18682b315de101c81b828d04ea3f54689403d80e208dc016808300f2057c32f8fcb0636436435f86bb080e101401e89ef0e2a0a9c070810101523334668830b051e28d2054c1bd00a21c540af865f1f960c6c86c86d721a602a2080c6af1a220c2c2a440a9837a014418580a881c301e47e582f9075d00f60168083007a01c2054c6af01923f240548aef0e3e09d44178c870e5a05a2038c02d01060384354805702023ecc056807083fb1af435d8434820303ac0fe40e18cbe3f2c18d8031188e311461c8301056a0c2c11f89e713de0904620403d9f9603841808079046e057c0809051080e102420283af037a00f4056843719a6333c666830f1fc644743af87ed0e461bd405480bf228a037c10c4437837a41447e580e10dae434c21b80c901523f2438d828d107a3f54832874902fa196236bc6f102ca1b5c83d8fc88daf31ac6768d11052e00e4138403d9f96038482883af0d5e05ec06e80eb0dae333c6668c81061e07e401e821d002a43943af46d78d5e05ec0758ffd02fa06f48288fcb01c210dc06480a91f921c6c146883d1faa1d2432cc1e3027a42a41478c86886f038467f8c8919da445c0fc8fef02d10ebe7e58c991942326c0d980c91f920a341478fd5193d0c0603c823702be04047e58031188e311461c8301056a01440de907f047e3f541468706860301e40e18ffd032e05f480a8fcb0062311461c9093186a30dc15a8051037a00dc18080810e2220fc38e8af118990c06018828d05263f5462142f980aa32940318cb0847f01e47e58031188a41fc61c8c3d00a206f411f8c3701be04f417c81cf18a21114054871b0e3e20f441787490e5a3fe40f342f980623f2c61c805100f23ff40be81e30e9a1d3c41788190e5a1c8409280a9093610ec222855918a108fe0188c43188a30c435f86bb0d5e434c0758c3505563ecc1498a4d039e28ec2f785f10e5631420fec6a900ae1afc35e8071213a02b421b416981be04f40914083805a3f2c018865f010627bc11f82610636311c61c8c4302d20ae418581c3202a03640fe8c54847f020c02d802d1f96197c357823f0386) (ReplayFast.packedGroup 6 0x32f46b74dd18cfe1a8a652c51d1949368636886cf034e069402380949b3f160c24b4d758d321322649c6070afe324c2f94d7380563c7c249810503d935be28a853b0a1135b62c085f285570dcc30e808f0555359e1d983c1005508e600c82388093012404c4d65857a18da6b1c763103d20be41780649ac31f246afc7d5095d357628e867105ce0ddc6854d358c0634d26adce55061a3afa634c3a718d1335e66b85689aaf13fc7c244f789ee32126aacf230db5195632a8d538e7211f26a7c6130da9353629984348f071c9c3c14d4b81ee06a2311c6950c45352629484ef18c5351e6f782971d55351635b87470325350614b828f1bc534fe2bf859e9a77139469cc46708fd34de23284db08fd34d62bf8275080a17e2699c6ed0dfa18d2698c6ed0e4e1672697c2750b0234aa696c72f0be9227e221889e9a5730dc2fa4d29909e1b6a685c35d1a15349e233853b1e79349670f81871bd9348e29d850a9a4339a474081811bd91bfe37f847e9a3f1dc442a4d1b88ce310662086d69a33321c23e4af78cda2bda68bc1871bad345610082309a273f9c0914d118c0a1bcc687c85319f5342e30282750de21e3c1a24d09840a19aa683c6c70d821ae4682c66b040a3dd2681c7f10ad1340603b82b1213d33fe2b5855699fb33f42ae85651d1933f677c85611d1533ee34386da99f3036467bc1c7016d33d606c8cf3839202da678c02719a23c7c0894cef99de367c1238ebc99df096c12082591b2d33b63038cb099d70f740154a0b8a5a13bc2358a0a99d315fc2d04ce78c6e1bf441c4ce58f9a204a426c84d07a5052e6e2814b1b59338e860850a99bf03446e1488b887e222c1ec4cdd9bea10f46f84cdb880a374266cc5c7046905b60db80e302d9335e3a786f481bf037c0718dae99a701448464cd18b12333e34b866a999b02bc3144ccb810e0aaa070c2b10586038487f4cc9892e186430d809884f70ac40fd828f04f5331e0e580ef027533161b88f9c99870d341414cc18bea32fe1ba826f069d32f63a588590fce1cbc2f986490db132ee13a8ed4997314cc04781aa996f1ad4657853f0f9232d679186d899671ad426b8f94996315f42cf4caf88ca135c23f4cad8b721c843fd4ca588ca3292655c6b509ae14fc85d8ca98ad2329e3a78858994b135c85d847f0f9a2152651c5e50d4532862948436993f1a4c08dc6e1080d045608d8019022932761db8494993710dc64cc669092d325e3978c32992b198c7c24c938b3a32463b18812991f023c1574c8d8dc21b52645c6130c8532267c286610b51321e39c86f4990b1a447c24c818a7614542b44c7d8f961ff42ce864f08f931ee047843898f318142fbc6f10e4617da63bc69909a531d634c831a98e711ac2484c6f81b215bc0e48f6298db1b9436a4c6b8dca15e2634c7cd08f9319e3768c658e5e17e2631c46b09251db6391876c98bf14d47cf4c5d89f610da62ac3c3092d314e26a856e98a30dd41a84c4f8e6a1bd2626c7cb0a7e312e3f885668b4f0ef42d34c498da21b1c31c4c478a761432622c9ef08ce310e3f28c418f9a11fa61fc3b908711efe38387be987b0e9c2ce4c3b8216102261cc5870b0a00aa61bc7230de130d6271847d074e10e2619c5ff0bed30c61b586d493df145c4f74bc183d607a405b4b4981fe064a587c4fb0add2be637882e10f1e0d2a57bd0e10d452bce170834a95e304347ce4a3d906a204a511c57f0bf1282e086849293df119c28749e9869a408a4c8c0530f66417c7ef90630016087a4c6c6d10da610c2356c5b90e5a1ab24c4c411082a0e5c0fa489f872622361ea888ba2ca0192428c8511b41222615a837e90e300d4062825d00c9216e15a909f01020dfa428c2b51b4921368b282e89097010404941a381de068a2bbc30b024515c62bb86c50ae109de0d98276909306f41878122908f13d42b74845838e07ca421c49f025521062de85c30cd520fe2638134874303640f6439f87420e7c335483d8f6a0f4a41bc37105fd20be7f2821e905b00cc033482b8c2a18e2414c661080d1fb63f682208f031e0417e482380b2074405b481983a604ca40ac019201d203e1c3836d1ee915ce02c85728eaf07547b0421383f609ec3ab8212901b0edc218480b85fe046a404c4f108d63ea2402c38f07a5200624d81348fff03a409d47f7843e004c1ea47f588a618aa3f6d05907b11fa6388875c8fbf0c3435347dd8ebe0df438187b500ca001c1e941e58abe127c0f290ed02491f6e254812a872b0e5405f47d98b6202fa3e8c5b505530e3c1ea42a585521b4415247c78772125a0cfc19f01211eee7b485a08f7310fc3af439b87360e6433547af80c23f9c35347658dc23d323abc7570ec91eae06a8043201d1ea637a874f0acd1e9634c83188f471a8419c47678ece44641bf47a1a11601920b5c05b02d501a6027806884e301cc138479f80a63d12375c0550dd51e6e0d8900c880711042014799856a0b223c6c2bb16911e2e0d8913c8f0f06c48124785887e33923bfc0731a911dd633a8f4e80cb013c0324061809e0182033c04f00cd168633785a082db01d40b6421d80a6087213dc07704f50f5e02a83d687ab01541ea43d380aa0f4a1edc05507b50f6602a83d88443014c110422580a6089210fc053043d088e029822282570144095412580a20492093c051024d)) (q (ReplayFast.packedGroup 6 0x44762f08700a23741e42fb483b8e7220ec6e8511989fe15ba88bcae920f22b7437985e1217d30ae8448c371855444e8448c3717d9301e8448c37180d44466528b80a21f2de45c789a501fe32945c2510d8e5e441e42b86daa2072a944b98aa3194a063c65550f9864a0c5c58350f78ce6430a84dc67317d6426c5a250f18ee2204a876c66d0ce22b2a874c1c3016d42361e38438992f4394609d08d21121bb464b8c12a1c7438c872c363133d438e5c586732111437e1dd802aa1bb13541f54e09955a17fc704499586b60d8c4ca50db8de620cc6e850d992fe0d7c54e434b8d6e1bb43ad872f0695435e51e8eaaa1ab4224508832f17dd424e84990b121121bb464b8beca1a732442cf50cb93524326197895aa18f2e94862c32f13fd430e8448b99186f30cc2ff8c36a1830d8c4d250bf90661a8a85cc1df122942de548835f12e542d633890b3955642245534af996ba3a2457c50b195420d8c4cd50ad95862b1c855c66f211142a61b19088a14b2e6c851c3251605425e84b8607139d42861928b16a13b1194356492589ba249284dc60715f1425e2ff860113a142362ff860118252a5654a8ad312ee423456b509596f242245ba50938bfe18045f65091958625d45498ac7211b19bc300857f06be319a844c601211138ce7058e2d0ac238ca844c57f18cd42161ad836313153516338836301fe351283dcba51def0c945834e89985e181c6144e0992e62a44556835f20f533f626a8e090aba159467e847b1c1938267048ef70abe3a221a5c5f90ca215fc1a58a96a1072aac3008aa6a103138c26b8ad09c5f2abc71785e513c141fe54d835f12f941f65768aeb20f730dc6194e2f955e2aac5538dd10afe28f42fc4e0988f638bc2af8e08a0f341e456e85ff15bd41e6303860115d107960da81e480d3031c034427782ae09da656c5d719591c96063872480e3091c0384f4f856a3d3a65bc689196d222e063888a9cc318047304fa186be3e8269dc5171a753a3633c8e8c908706fc4214cff839233fa2bbc1bd0aed311e28a8c46a0ef1b94321506b8c2a190a201c0cb08051e66064879898bb14a462e414f8a66053a834c1c5026933a63008ce8a0cf17fc6b64ced8bae33b2832c1d5071132be28e8cae8eff02ec3bf47758dc61dd227bc6e309ed30060e78c00a0bb185c30a9065015e4172832c615082141861cb8408a0bb419c04a801d0082103c22483f8a0b71b3c3618b0ea0af112c208450d902e1d2c286505588ae159a829cf8b0a1d414607e8d36a09f0bd42cf504b8d121b62824c4f1086d411e1b4834e833f03440cf50458ebe00341e9503b8c0e1672446c88d044140d60a185d2a0670314375502f9fce0ba2816c36906a140ae1c783d68dd72234375502983f208ec10e502588a607542aa502386b6239a80fc35f133930862f085dd184139861d48ce89a4b29943058bf49a2f3494734417f82fe345c730501d8a52124a80dc6970b06172a80cc0d705b93ec625f8fb0a02f159422f501583f20aec10e484b819e212a7a9c0431ea53e8628d8fa0a02719ac1cd900d8b1600aa380c67f0e021b62805c2010509401e0ab80c300c1400e01f859907593ffe1b782fe9ffb0b5430b82dc9ff303640f681f305aa0b747ddc52d06e61b947dd4ff580b20c547d3866b074a00aa7f9cff316e613645c94ff389ae13745be4fef83a20e22656c57d195a33b27f6c2b5019a3fae319910e9fcb136c26f84e117cd3f8e306859c9fc3145c233847c9a0343fc3b48d009fb70c144f4418d88ea19aa0bfc18d02fe374a7eac4a902493f46159807c9f9f1a6418f4faf892e19a420447878b6a091415980c913220f6c00680131f5d1bde187878688bb1bdc22e4fc180ba0164334866109a5005e00f801706de0dcc0884fbb8c2e1b5217cc03904e100de01b82f89a73145c69c4f3f8afe18042cf4c7b8b0616a2448c6690cc2133a447c67b1e7d22062be859c8ba70aec87545cf8ba619842e74863836236b22d1d0270245120633f86d8829f187463d40b18422183c2d140ab9f8213e44318fbb02923eec05880ab10c607cc7e084d500ba015c4408fcf029e13f41fc888f074e224434684651ac212027e7c0b3016201642ab8e42911b004c002888c9f7702c4059805900ae3eec2ab8d849f77218c4408121112122067dd88809f9b184c24b4fcb8a2a41d27e2c60719ad3f0e232847c9f83017402b83fc9e2f017402c846b099d3c061128fed02553b167628f010b6a3c5a7dfccb50fdd3eee02d80590d260c7265cc37319711be637c8f7a9e7f0dc479f4fb98b06174237cc7d50fdd08560fc87ad0f661be47ef871b042a088419285ea9f67403c00d822e8e4b1c243d8872507a522260d988889f5f0acc3cf4071829201c2375c6eb043d3eb614582851f4b0dac1a847a18f421f027cbc0b5015e07ca7cac0af0c593dbe1cb840c9eaf06cc8014f4f84b60b227a4c36d1e7d3d160db80e302553d0e2388641874a19aa31ec63d0d861902795c0f1098604ea78ec1bd02553be65e08de29dab1bb439785f292531cbc3f348ef880217ca456c8ef125222b407e89b6925303e407f892891df23bc4bc80fb15853afe02c80b69d571a043514e8d88d63a2e34c866a9beb13f47d44df18afe16726f1c52d0ae932f62ff853b197a193c32585f31fb21b6265ec53b0bfe) (q (ReplayFast.packedGroup 6 0x424e2ee8eaaa0fb10045d18c13192e2e7a7c6c67304de10045d38c371749325e34385fb192e1cbc1ba9106992f17ec40b874b192e27ba7a1c40104de0b4420590ed155630dc5564c138772367a4d3c5dd1e4924fe5768aeb0bfe41f2177cf1b1f1a32ba043c40b05a23de41378401010e269c60986731e86424c339893f186e0bbc4d04f438ce630ac744c3631351304e2ff90b318661cbc42b8aaf0cfe1b6c1ba8c972251269e55689a7127f0d8c87b4087927e2e8c5558b792182021c5cb90c10ce6181c2f090db162f139c48c4ae987123e92043c6730a563a244eb846701fe1b5c37887cd1f1611fc241850909aa0e9c2a18c0d099610e42b881c5010e07b24f2c44d0c5124fe5748673127e2c5c889836313ca26d258bc673162e304c1b189cb138a2724177cc330cfe15fc233881305de1dc258bccbd162d2fae3e682f708fd2c5e58b90c713a12c5e339836301fe3fd4615493f8ce624fc5fa8be317ee26ec5f583630c0e178437890db1f16135426e8d6f17b20c942318d75162d24fe3398f43183a30444e38c1b0c0e17841b190db09ce24fa7a1d0a521aa275c7a189cea1ab19cc1b180ff22823fd474450a5a1aa30bc7facff308ce138c6214ae9a0f22ba489c8ff515a62b6c56c90a509ce23b27faccbd1fe942962bf85e10bf2204c41a8dd09feb425456f4ae995d62b745748ad7158e3d0e33f84e30bc24292672c673211226825ffcce508fd23ce7a1841488170b447fa80b3016a102c4798bff212f0ee42a44c9782be3e925ffc6e30d8a0a047bc826f0802425c21c807b011a00ac5ff91330ce6325c8498cbd218e2e625ffcaab16f243043398ba3228a30444e3860708ce1bc46a28f8b02be14247d2854307123e0c5ff5145a18219cc7f9874b0dea181c5cb5143989e065284bc6e308020e9c84b91330ce6325c8498cbd218e274407f9144a12f2aac5bc90c10ce60e9c84b8c11138e450c60d5097874e430484b51498afa175c3038d30a12f45243398ff308ce1f943a587cd0dea120c07f9096a29343548a2cff308ce3e3424148f39fea113433a82d106d61abc20086d50a5610ac2a488f2992f19cc64b51438c0e03fc2338c87090523ce137811511e5450679c8ff2a27b1604633513b8d0e1b6289ccac9197a2b02863c601212b15fc2fc9095102d3fd61688ff5218d44de34884f909913fd63628415072e10e40438f790c5210541d283a3072e009c00e82a31c72008c05b86750d5e33f413283011fea1a4c1c0831aa2672a9465e8aaca18f1054013801d02320e5c1d282d10c5219d41b586af04de100436a852b092e23ca71cc68f0b9523ce0fe81ef11e6431c3398c9722660d8c65e89a691e7101c34781ef11e622c47188b8e91e72a948598acf11e62b745718ae912fa14fc07d85d71c7144ce3399089222630dc4e8853b01fe38ea888c363134d437e33a86af0cd63e943498388a1ab275407f8bf4a18f42cc33890d49c63384471d85611c6142a615d807093cb32f44de42d185a211344f286c50c713e265c78ba51f122de2852c6a308ce44e284ac74b1fe7119c6b74f8988ce35bc2718f891ba13326239866a93cb113420580b501662794622c6e50c71279631e82a308720b3c357836b191a3de41378401212a279466483b9188938be23390a913dd311633990a521c638bc7d280ef188a13547f984e309962e22717c37507123e0c7174c4582be3112664c2cf0d5e0dac64690c693cb0a8c21c82cf0d5e0dac646826f077242cc66483891f062792664c3a72166432c7d2815f1991432e56b8aeb08ce138c6b790a99f1a11f284ac2a308720a0486f4bfd8a862ff283dc0e906393e0e239812f18ed38be33990e321960d8c84a867306c603fc844911098cb03fc07e88a893cb319455242d193ca10541cb82cf05a200747bc8cfda01e0fe24f2c415072e0e9424b836b082a279401182af010e33f420084150046009c00e811913ca0dac89982af085e021c05b8e2f04de3e941c0913720f619cc7c182df160642a44c0513784de44da89ccf891add3e0e33990e31f06429685890949f0719cc85289a91342119c33f857f1f0635ba852c67306c642248525137a1da2aac86ac973154e2a94664853b2112060c0c48e0c9c5f44bc67eccf71f49319684090831c5e2a9a4f2c415004e0e5c1d286af04de10040af81750386319415182cf1312125c89b89e50ce6125c137913919fa42c486a4cfda272009c00e811904de438c67e8c45988a432a89cc027003a04645bc89a5171e2e5c4ff853b01fe083470c49e5804e007408c8397074a0e8c20084390d9619ac33e8cc9158e2b5c4f28add15d627bc67e8f89194544de20a83a5074619d4370866b0d1e44b6316863898cb31948964e3399fa38ca89ac6011715311607f8c44a2671b8432151319f161fba896c415072e44b2646c675191944b621c86c50c8542ce85890ac9993420c8948aa098cb105401381750386057c00e8397074a09bc200807b085e3324859912f225a44c4359836321c626846328c46a26319cc844912b971626848958b74a25f1b942ba512da18226945c78b792257311c3f0c7e1169142ce137906b0dc243b455590b30d6642c4894caa713de31962bf8c650fcd17de84485f70bfe2d52893c35b15e543c687885faa24730dc5bd45fb8b0217ea88fd08521ed) (ReplayFast.packedGroup 6 0x2a845bc899717be2f9c5ea86010a8641ca4cbc67316ea2df429d860120e1264e338899313aa43945c78b7f1716150c344899693ab10040438993221e27541b18beb1351275633882ad00f644ac30089c18dea1d2c4f7499393262a924cbc60120e9264e3388aa3210614ec344910320e924fe0e68174913b15fc300887b9ed2167a436c57f0c023b523f0d0f3199602da039c07500e621ec436889d20fa1f844f74795815a30ea2fbc6af186102ce04390d5152e021c05982d1876e053a059c08721aa43c426a8e09054602cc27782d1209a04d450f826f08020e1c57c8795127e43e44eb40b3854643c486a90a5209a2d747f88a1f1ef209bc20088090166173c4c98673132e270485585f7180e30dc1708469218e308a4cbc67318560d8c1ad899693272a546088cbd21b102ce3ca84d5127e19cc5798fc508c6198c2ea89e50fca1fac41a875b0166264c6e840b393aa02cc5ad49e58ce6302c6b789e49817306c78d8c0a9c13021c27e90f096bb081414542a3a1aa3fc429783b705452be688f8b4f1c11275e3398af916ba059c4eb50f19ef20edc1fa50d5a14a008c297836b0502272404790b92136053a861c331122542e678f843709260e5c85ac1050055426e1cb848f005605c40d4504f8af6125a4e8c3c30a91272614090b90502008c8528f1f0a5e19e4357836b0daa426c85a86e693831acc1b189d10afe41fc40988170ec61d2c4e085e1209d27064e48f1b138142e627d90b8a1831a242a19074a173008c8528f1f0a5e10dc2b88397082a42de05780b503d942d61408023214a3c7c6fa4fc593ae30a46178c1d12a614ec0ef8fc4927f2d3c49f867f222d4186015811120c10a8e21c82a30c7942b685c89a0a14b14bc1e2808d0871426e29783b708720a8c0468af3004e1054226863ca12b3c6c5c2507da1822aaa61dc175015e009c20a49d193a232f44e24c3582ea02d420a4c218a5e0f1461d4c1790261d8c6f84c11a23642ac3368ae0969f19b43378ae095e714bc1db8af2914314fc4504af382221022059c16715e5021e043853306e6023c05982d1209a05ec5a781a897db0d6c5984b9d86b62cf25a7c11700360a2a168c0b505a12d2e42c913a93cb2d3c6088c1705c2181c2be86871049264e2e78c208167021c4c98b4b01662794565c331121d279605989e5132609bc200907d1866288e198891a8167279435783730a6610040598b7b16fa2e7465e8b72816727941378401144602cc83e8c33174d288e4f289930ce609bc200907d1866430c5cc86b3144527964c989e5139b0cc448c40b38a660dcc3578281011e008c5ce89cc8047008c05949e596f2279435783730a663de42008acb171e2e945cec6750dc61b52565c4670a763fcc3f2874b0fc61f3442c87f115962e9489d8b9d0d1e135c5c291370cd2172a5a9c47100552d2e0438993050209bc2008b4b16a62fb461a909516ea09bc300857f0bf2205c397874b10ae426c6228b72a13714ec6238f9f02be0dd47d65095880241f483f90858662245261ac3730a661abc6468b7d0d5e100483e8c3520ff18045114c3586e614cc6468b9a97db021c5bc8b53188a023c2008adf95be0d2c5c74adf86e614cc3578c8d17492b2e2b4847f03b203dc65c4993932a264a4e6c9cd029d264e4c986b30d5e09bc2008bed155641fc56f907d15862b2461a8aca95bf17e42bf8c3315bd30d62f08c34a0ff0dcc29984010cea1b543718f4320fa17e42bf8ad3197a2b7a83ec467011e0dcc299840120f930d661a8c92a0fb204c40b87cd0e9627bc0af81a901ee120c61ac3a7029d2fb64c986b304de2aac5a98aa1188a0dcc29986af191a023c2008be906962a925f4cae1212a2b6a5aac22b0b9d2d4e2268415072e053a5a5c53306e61abc33b86d5011e1b940a783b5139a02ce0598414968b125c5a1c3a50829264e4ca8992939b14cc1da83c7082a00ac05780b502e207cc0d349958772053a4c9c26f080242d4856434b88ce14cc7f987e50f9a30d2043c087069622c684290b68f2b265483f434b810e09bc200834b0f2a22c454b8673211230dc5f689d120fa2d52458c087069626943ca8f7904de100454b88b102ce2bcc3cb874b13de426c5fa48b18ce62d6c5a28b5308ce03fc30386d70de21f347c5847f09063fcc28484d5074e2d3c2a18b4b07ee132c7b285708f2b19cc7f88a1f1ef209bc2008a97116242244c98b43136e059c57987950e5e17ec2e78be893272a5c458840104de19cc8448ff1143e3de423390a513260b8486385cf1399431e2c0868721e14296200826f0ce6422483e8b36a12308ec2dc48b184de10048488b451376059c57987970e6a1d2c6238be30a5644bc0ec88b10321424613789a508022cec83ec16713de3e3c5794f8d8e72200a1a5c08706962a5e54b828a95370e941cb8496952f08142d4434b84de10048489083069525e634b8318869719c43788f8b153642241a58a9702ce25e254dca9b12fa059c4f74c97889a18e2168c28b00521052043c26f0802021c1688c9721613d0e89c8ac6992f3d0c1b190c1192e304c4d14beb88ce138c7f98beb0fc93d0e5558c9718262aa2205ce89155d0b46168826f08023d0c339840b22462de2205cf430ce60b44205808704de10047c6907d186e304c58b8467214a20cc3e5847f216703fc4d250a5973a)))) (q (q (ReplayFast.packedGroup 6 0x62400a8a9b082a11348878401192e1b945558ba5171e03fc2928ff480e73e2c7f9401582fa062483e8525080201cc0c388470e6e436420a8027003a046486c8415072e0e3407f85251ef22e5c52686710c1e084436b8e171c2a384c70c8f810f9a110402a83ab05fa194c17282e308fe005424e87ad1009067e86c819f08211cde29280ff0ce210044e68a871852183c39b84670dae45045e887cd183a11fc372852b18a5211e0be907d0a4a19c42008add146242cc233860f0de23e2c7f9850915ae150c372852b108e2b3a0c3c52502fa008c21584130052009c60d817d0a4a10ac2098027082202d40c48175074a0e8c0c390df1749061e20081890a4a05f4215841120fa061c1b58413004e02d44c9826f172e2c5c60541878a4a19c455c8add08ce18341d486d70de21bb43e68f8b0e56120c4f781870851279613789e494db2a6c64b8414833f14ac0cf912e83e3057c1a941898a4a05f4603842b03120d8c338840103e229b454d841521b2325c63d86e514a218143788f8b0e4635b47f98c1894db07c4292817d180e10ac0c4836301fe19c4357840114da1b94295856f225e13540cf886d0ce229fc3028d1a833f14ac86c8c8d082a067c4c44a6d86c603fc29286710802304443686710802303c53686050dae1bc43e687231ada17cc327847f09aa32141d78b5c94db29c417781fd14d930461b185250ce21b1c3708c0f0c024224378826f1f1645a2607c671182a29fc54ac605228129ae108889c83e314940be8c07085606241b180ff0802445c0f8844d082a00741d18a9b14d614ac4c4912f01a20242535c02706c603fc292817d0ce2428c693860518f21b5c378826f0f9a1c8c4eb8d6d0be61b343278a9708fe138c60741f18a4a062407f8363180e05f4215911721c62a6c20a80af016a325c36286c70dca07c43028ce509aa452a0f8c17d03e203fc7bc8c11050a264c7ba834f01d603bc54a8e271c76380471884a914d530460be801b004a046404881751821445e33886010dae3e043e6911722db0cc446950e38802438c31c49d79eea275c0ba516b8c0a2922871c36301fe149433886c70dca349c30286f11f16438c13791699eea459e0af89eea1c7149407f817d1fea438a693cff514e1301e20884130052009c6038285089a02d40be818a980f104c01380290822113405a818902fa008c1b5899304de301c31c84010dca1b8460d83630a4a42ac0be8671178e349c8714c0788020d8c292817d0822104c01380b506d6264c13790ab072e0e9460386e50c7e0b3c24b9165865e27ea603c401092e0d8c292826f215605f460384e321c5067e00e819ea2c714ac2b741898a4a05f4338840122c60624215910310d906260be84010822104c05780b5089a009c00e8397012604640c4826f031731244c941898a4a41fc85588170e9627bc54f818903160ea46de51638a4a05f4338840122c610ac88191650dae1bc43e68f8b0e46459c54d8415192e31ec3728d6d1fe62b528b3c52502fa119c7f98ad30a561b942b784d5115a11fa8b2c6051449458e20980270052008c60d8aa6a2c312a46e3515f90261d8c658515b84de41fa39bc3630a4a1cda859c5252165456638d87b2a2af194c17e4c3b9876200a8aac53f0db1454e1928a34a2a30b4c3214a2d8c021814516514f9f2218b28a6c6970639339633886f50e7233928a5c3b9087242bc1ff4d198ce2346289bc671226e1bd28a2c36112d51db628e899e854315fc3008ce9074e10e4321807b057a17cc3b682a0a27b1b845d25139865a234a89bc73920a144ce16980b6a2571a541f284c8a253402c18c473780fe1cda891c4d507e93516308807f1a891cde33883a90e6d19061d18640a23f1bb43978d6ca2371a4c20351178ce2084444e82fd0ca61a8423f50f18c0243c2889c6050c06289a887c6e10c71441e3708f90a2070d9451250f986c2290a87bc7631cc12f0e5e1860f0c1a29625e1ca7b0c222f0a878c6050c06295a859ca3106ca42ca86cc6e1192d431e35b807f0e8e0652859c67114622b7455c8611075201fc39bc6f50e6e10a24dacb730a42266a4d6c9ad216626ac28f89b4a16714842938ba8935b148c28e8525135941c628b9070a10726fc2938bb2a0e32d84293899aa09b083415382cf14053fc62ec8eaa9f8b08ac2e849d59aea275276ac6030c022d9a704c32f13f12ad63018601156927564ea8e0587120d3a672c48519a30e9c2a44ccb859e0a9a643c6030c022f1a61fcfe31e62374261dc739090930c6167863c98570c9457d4c23804e306e6b38548909709b442582ae9823381470881811b9518fe226863e981742ac5b583a90c1a42cc3398b44980f2d9c5cb86730c06319c37a864f0e7211fc07f8ce4980b180c89e4b5d981e135c6024b5b859e190a5a2cc8709092be634a85ca952f1abc66847e18a7e335a3cac3f5008a0ff2217c44d0c5910ae217879508561f8405a8b448fc3021c1b587950d8a008c31c844d0fc12a567bc8f8307111e562178c3f085a1522217c08706d61e5421782ac932705d47ba4795810e0dac4c9912f152a0d543ca81ec93ab27541a74a958386071c1a949e582be3dd24ebc381069d264e4c9836b010e265c4eac1cd1ee9265e1b5834e93270dac0438f750d5e0dac64680871ef2057c0ba834f06ea0e247c189932162) (q (ReplayFast.packedGroup 6 0x319e1378c66953717dc54d49c993920d8c33684010a3621b270ac37506a530d6236846f186a0d5a6edc3f9215e10e24e4c17d004600544e484110826376c70a8c0f816a14a46074e1582fa02d4013836b132609bc28d802906c619b42008e1317162d9c76a853b18ce193c79e4e138c2e306a6edc9c902fa104c0148411050a0e8c00e8027016a008c00a8ad793261b4c83049c982fa005430a8ad71392376a704c54317f538061b58615085a0ab26edc61506d6332c605c32f066222ea56bc01502fa2a6c28d84010b2e31e41b1866d0dea1d2c4048b8b1e362e0254dc52f0c2a1b948978ad7016a303a2cbc52f0c2a165c1e18a9b0d8e10e420a80af016a2b7c0488019132516867c0876305fa302c2d04d538cda354c17a886c9aa717648af8d6c9a4f447c5d04c07980e2e4a668c5870b51328e3098d9e992f1a543354c798c0245aa628c66d0dae20d426a8ff109e204d433f8ca3064a0cc447c89171176308e115914c98230cac5454c0f815e07b48974c0b874e03dc2044c078a4226a25f4cbe91366147c4e54be98a4e14845df4ad39ada30624d7cad30a3e14844d74bb796962d94293899e9697147c290899895a72edc29389c492eb1a5c809496f9f3e10ae0af8c50833f184c54d4015802a2de44b78be90c2a2d2c215897517d218544b786750dc22b7400a90b10c2a19d43708add0d5e067c4da84010ce621b45ba497597d218544b786e10cea2b4c2fb442b802a25bc5f486150cea1b8456e89750a3610ac5148365158619bc200886c97d735b47ec8cfa97d310444b780b508260e8c1d28be9071200a45f5828521b21b441a74beb889a1b8430b863897d319d435786930cd52b7e56f828496bb181454a4acf8a2a2c5255ac4251bb52a5629d880294db184c63d496f802a25bc5658b7c939f17cc7ec8480938302d4702497d859e0aba4b7c015154121e63008d6d0bb2435a401cd6d1fb244ea3b6c60f0de517ee6a988028b2f184c5364429842208344ee434ba20625ca183c363228906ae292876c82330c1c2574015802a1b0c30a84110d9e06ac30b841300520a1400e8613004e02d482e86d10bfa100408c8aab132615bc26a8b970ce2045c28b81a902be38bc4f783a90e9629641b086f48233145c08c80150bfa1b0c36786d10c2e417430a81ab082215bc26a841300520a1400e8027016a10041a586711326045c0d4815f08520d844e044299c5e0ea4520434b823200542fe86cf0da2185c82e86130c2a10442098029050a007401380b50ce2100452483610dea1d2c4c9811722ce06a208cc401002a1b4430b86150822104c01482850d920e8c05a808702310b8e1088eae8357005430a84130822185c0148285003a009c05a80af20ba1b44367899303e6045c0d541198bf62aa2043ca971c09005600a80870d5e0b8c0cf4015810e2d2c08c80870dc219d400a840105c60d2c28b8671138e25f44b789cf1fe60d843078f3886972b7443c42e3959e021e17180870dca2ad2043c11905c62e9428b8aab152a021c16790c485c7046400a82e308522a6c20a844d0c7210a454d84130a2e10044d28597069644f256fc587092d0d2e5c7867f08ce19c42008ff31fea0d2c3f282f3085a413c3b845978a2e334486544298802145c5cb8aab171e10a42cac60f149910a63388429150e0d848a042e38a2e0b8c08c8517172e16542008119002a26940478ade8b2b10042098397171e2aac29d8f890b2a10a45d245958b2a165c7564b1781ee0bf208ccb1702312d2e54d90d908292c5e3708639089a453a56ec6af1e9117ee34385fb10a60eac36d4acf8dc219d42fb8acf15a7144c299842a959f1b8443c4ab5956a2a5208ccacf02321b945698ab58a5644bc55a8ad7804610544c4801d01a23be40484ad3952a0462567c1190dca2a5431c844d1312023c28b842a956b11346224a958dca21e664b84108233046443c8c7b0a2e100454a8b931fe614ec3a5885922762e8254ac40114e219c44238a4706c21814376872f1ada2e322fdc7e3102227bc4f285fa94e32a947f9853b108e1d2c5a58ae694d71bd4412873905e611fa43cc1190a2e0b8e01182e310f127562338d1885c70b8c2154879882600a461142e386d60b8a43ac3a918f9211e33f8ff30a761cde3a588590db10e36115897885cb0d84535411982320054338840105ca145c1c68a5117260d8454a438d88ce145c338867f071a18042bf8429148e0d8488b872b85e62092214c5170ce23fcc5f58f38871b145c3388b8b14923fcc5f586051e710b9628b8a25154e2abc43c8875154a19fc7f9853b09c63fd43f3874b0fc61cbc42c87f120fe15147cf85690ace09cc0a880cb1ead06264078350810f10ac04382aa823304640c4838d17260dac28e82e4871b145c1c6842b010e0aac1678e0887570dd41a7438d88021474215808f069506261b58f790802104c1cb818917262e6c7f987e50fce1d8c397907f04de2dbc8268e608313145c1b5838d08ce2e2c0c48b64871b19c45f58ff30e963b5437a411986d6046428b82e588560b8e0438187811e0ab208cc36b1ef210042098ab507460e5c28b818715c22af456d846717d2046413784d513aa42020c3c36b030e2b4c55984670313448c08c418789c62a9c2338a9f023318041d4847d0f9e1cac397842920fe01ec13782ac802b) (ReplayFast.packedGroup 6 0x8662f986490db501ee33986d70dda3e0410c82fd053e01ec6a54a8f87461052542c0f703b2069253dc69107d5291e5d1860b1499275e617860b150d24fe1518bf0902f1abc80942d185a22f3c3088a848b2f077c66b43ab872e104a171c6f10d0e14fc65a42d18c12182c52c42a38a7644ea140c76b0fc9067e0cf860b0c0e29ea0cfcc270c1e2a120c5c68115ed021e00a86790046021c29486e50756273c89784130052009c00e83a3072e4184204836d032e303a043c18b010e2aaa0c5c18b08221134043819f0c2e0a048878ba4833f062c2098087002a067c140841108260e8c5c780af003a02541cb844d05464364367881685472a1c6148bd104220b8c29d8ab51d690a0604389cc8317021c5558087002a062c5d280150b2e185485282d10502021c1b5852f0546380420489d71ded0b462cb82d10029165e2cb8087002a24fc4f2c361149924fe200893f171e291c40489e4948f16545cb49e58ce61bc47c59094927f14545c74281804624fc1408f1e939f185c2fb49c1869a0c624c9c6130a9121b63578e8c902f13f421b451186c2292a1e2c361148d062e01186e10cf218542978add21b210540148027003a0e8c8304087802a021c059c6e109fa3d32043c0150cf21abc01180870a521b9489783ab082600a4013801d07460e5c830840906da065c36a8617181d021e1e28413072e0e941d18411089a02cc7bc80150cf210040438abd15b6180c29d880315ce328c54b85cb169e2b84547869515a211a478d8f3d0fce1d2c1ac872f10b241fc65f8f66810f02cc1e28413072e007401380290822113405780231ef210040438e13190e14440c545a18a3214545df418b97262a545d04087878a02cc00a818b08260e8c014819f190e104414280b508022acc043451187f218f42e78261201d10b610885a0810f0db433c80870ce62744693418b878a104c0148411050a009c226818a878b02cc5578015085a0b44216836d002a19cc30a80b3004610044e8886d08c611b42358415016a0f1478f899313820e241a8834f02be09bc83f88170e96175428849c18c0211b420a844d0cc6118c1b68f7908022bcc56f83751382273c4f290aa95bf0db456bd129069d264e059899314da2e6a4c9c0b30c2a100484b8992939f414c378486d93a219cc297840110da2e6c300857f15661b5c3788f8b1726273c2d0821114a12ace28a8b9293a30d8452849c18a2a2fac60c4993982a29fc5ae8c2490db0db4297861507862b7c204843903363dd2216c0150c2a02cc200842d0c0221b41b590d51d12301c33986f11f162e4c29d8d6f188e192c0af8e1520e921b6603867308020c1c436418b816a062a4bbc027003a044243cc04701a60242216c0150c2a10b486a893f06d614bc700840913ae185485289c1082a009c08845d58a8614ec60145978c2a274400a442d802a02cc2cb8b9a8313146455940b3885a104c1cb83a30052104405a80150cf21abc0c480b3085a104c1d1801d0052104422680231ef2005433c84010baa25dc4c985312172135443c8aa9152e18f42e782cf045d264e20983a3004e104405a840102ea264c5548a9715d1264e30088030a762a924bbc5d5016610b42098397074a2a9c30b84968bab02cc2168413074600740138029082202d401180150cf210040cf8285154e1754298836d2172135443c80871551175605a8ad6885b005421680250052105405a85d506d60a0416889928bab10b400a80b30c2a25dc61883b70c0219e456e836d0052105422680b50a5e3de421c8c21186a198c33485d515513146805834e986b0db4204819b06a2341c1c48697155130c65538615212d17562ea8af320163812610c36d080221e45f584d506ea12540cd835095e719a43318e26885b00542978615004610b48528af3011e386421c4af3802a008c30a842d214a3c7c297836b21aa380420489d7138210540138af293af275c0758f74885b005430a802312ee0f1478f842c878b14bc1e2442d8a5e008c6108c31085a3862618c36d0a5e185421c84090336303a1e2c08b078a10e2607c2851ee925de00a80b3075619b42008597069625dc4368aa692ef145428d897693930c9419888f8816702cc2098397074600a420880b5002a19e435789c9031314a4372912f181e10240cb836d0daa185c1428188939302cc20983a3003a009c0148411089a02d44e48023002a100466586011aa614c485c8c3518a20d848b6832f066230c445d4d538c02009c33c81751c76354c4d18a97071231241a84ccb8166104c0cf9084986b145428c8b64939f194c6b740b3816600541d586010afe100461a89ce98cf3cc435149cf8afe18044048b7f0a86273a61ac53b139d24fe2378c35127e0d5254dc6530b4102ce00a80b3075714bc30a86790dca2b7454d40b3802a18544e48e1701660eac86a8e3105560b3c8b243ab86da19b420083ab1716292463c853b06c21bc48398f8b06ea311c6b7815f0c9e319c1a943ab86da185433683c314da2b7c1988ccb0a76234c1b08605075641ca665ca47171a0d841d58d108167385c30a80151342165c059836b1996432270bc0151c2e38ec7188ead8a2a2e2a71dc515133d38c61e1814e9c2f385c1b685150d6218542008b8b078629b456f8b8d07562faa713c22d0ba938661b6909b2171385e2cb85151389))) (q (ReplayFast.packedGroup 6 0x57c1ba902c980b1f344504b2988ce1f2c3f1908d08f92b1e1b688a1914211fa558cab1158e10147a14a979f16142a542c1091f39228607b8f9c81170bb404548738fca1f347f048478d1245523e3c53f22750ebe29b8f7a85df0d8487c89e5148210140fe8a4511a603f4177408b998217f482488470d660d8487c89e50a76022c52084051fe632f440187e5149e292c3e683af194613541d38fe0811721cc30c808b21121f1a423cb29108d17ae38d85ea908f211c4508cc1179e19cc168904921361bcc429836d152e14ec2028c30908f1abc1b685fd184a14cc4508cc1209230dc3578c250a2619cc37a88470e96057c3398a97177610145b048a1998217f48248c3511422b6c16886730a2a1bd43a5868f16f242d40af86730dae1f341b684670a76301436186cf1f0a135423f8a8519ad30166028548965317f449fc68f184d228661a85150ce624fc45082d10de6214c29d8b28927f30d482485150ce60db445082d11c021bcc37a815f10a61d2c5dd893e91430db430c808b212a0ee424b8fc1211222840554c35a0920db43578c250a6614543398c350dea211c3a5815f216b14545dd8b78a167101483350ab87120d42830c01b004a4182594cbb522762ca2660cbcf14aa0f143398b8f19821bcc37a86f110a61d2c391836d14aa0d4e1a98b649c031a4c60790950052380436181fc9983412484d4bbd8a462ef2613cc2718f530ce27c83ea983b1b840fe4c05874e43744ea4bd98c3216a25dfc81d1036204479186d90dbe19246604219903a206c4088f23186632fc10c4bb58d161b625d4c6f315a7214c36c440f8896103a538c8390e5a16e22fec5fd155e17f48248aa515562a842718a7080e73f8454f87c9080a01ca538c36d20922f3c2fe8aa1213629c45568ab99aa62a7a538c613212a057c5dd87e50f9a3f8454f83a7080a328c53848478c2642522fecbcf0bfa27444234a6387ca0ff2423d0492136211c5318ba508ce19cc1b68ab909ae341c37a874b1776057c5d48ad314b92ea62028ff295a7341c3788723176a2ea46028bcc9573412484d8d070de21c8c37a874b06da2efc60e84051e7a057c5698c050ba9298e42384672092426c3398d070dea1ce44ea847f01ee2e943398d070dea1d2c23383a716de3cb40af8ab8908f41245be45fd979e298c4238bd92092426c2fe50a18b0612622fec36d214217f429d90950902057c42987e31775428627184670ce61bd44ea87390e9642361d3847f01ee2ae483fc15f17752ae61b68ab897b30f145ec4c05a0fe0f9434a85d120163dd2532c69714c92f66824909b0ce6295437a874b171e119c1b68b65080a3cb40af8f7504de30148468a6d17192ea66888581198129961f285d094c742ac5d4904914a6299485084050ce60db429d8a97197a200c1b08a6714da298a532d0ab17524124529909b06da2994202867306da43e454b4a658ce629941b0867f0a761bd483a874b06ea0d441a7815f201644043d28bd8a15741245b04ba9a092294c339909b14c22ea41b086f50de21d2c791872320922f8c1b68352a137145c84d4a5394a618443018a6494a72ebc3028a52957341fc607849700361b3c8524a31a2262ae4518505d88ce3ca260ecbbf20ba3cb460e50a5834a06a40688094a137145428c8ba8a12f192c68c5095a0fe16a2691c6770b06333a423c361078a27945208405108d2eee2338d2294ab2eec301860514a92eee5dd861114e942363398b8f17222d3c5b250898b0e1614799508193a22aba692cd250bfe1814533408b8a661864045908c9f8305c40b785870b0a3db47e08f32979f0ee45e7507f8b0e303a830c1171ead41762338be6a0a70cbc4fa4e2f8a2e38ba826cf0b1d2215847884e01804a11d47004015802a10c2824c3bd17e13fd62c085f4951b1a143418a8c9fe318a42e54bf18a62352c5f84fc18aaa3f027c4c405152d2fc67c4810b020a12642c385850b062fc47b680bf00ae0fe27d7caa509d213744754f898a62102433484989eaf0db470a83511e93071c0d24ab98c222ae279cc7e315563cb454f4f3386da00ac774c171181d3b568808a6e9d6b3ad477485651d053ad62af855d1cfd3abe7408ee70ac23bb2744c587040d38c67188323065a279a718c8f9064222ea713c6850d062bfa70cc6f11f1644042878b63080a2e1270bc4dd09d2244270ac1a5035203440f94e1393922c2c191891c9c0b2c04191891298a3314418f4e018cee1abc2c3866a9adf11ac29890489aa7101465e4d4b88d64122168c2d10c0618142ff8a5a9a4f16046608cfa93af275c30285ff1511341e68386030c0a2972683ca870c222f420f8c64b06ea17d4794826f03e128e630285ff1471332e7918480996b1a5c11585830b99321e61a8c378c0618145204c35949a18445b54c31a2762da2613c6c3080d30963098c8c9843057c1a84c1389fa0faa5f8c5310cd2161c2c290b508110d4e2028f33043217cc13783750c9e0d4c0af8f2c979f18642a44b5d8c323eba5a7c4050a3230dc37686f104de1cbc791834f06ea0862579c833106220447918c330a061202574c5dd0c692b9e5c9832516012b861de8ca295bf07541a84adb8c32304a55ac6770c322b7254bc5150de23e2c376872f0a76311c6b7815f0c9e192c2fc907504de385254ac61918a90a7e29f84dd0e01) (q (ReplayFast.packedGroup 6 0x1ea869c6011951318e2788c6298a304d45c4865906ea3142865c697045616241ef85d0a1931a6456b507f9f1600561d38615002a10c429a84010a1138061ba8ad69ab3008c0458b9b01162e4c0458ba5011638047ec837b210219bc28e86f11f1641fc6ac50c587ca0fd26acc08b1c020dec7ec857f0cde147484086f10e460db46ac8f74a173185421c504b8bc60a527ecc60f0c022a1a7c6cb031e630cac48a4ee981162e6a38cc71908b139868a98a249c73178414a4d3f960e29561958918913b3dd47ce826f01ee295214cc32712390a56307866f052a1bcc378889d103a1c8c31b828f21190a5614c881d0ffa204469f82952119305e60b908c9a030ac46804e198656243a700c08b16f90a8621884010541356613785f4985708441b08c2b1dee312e3378c4a9aab0b4c31e4ca98d463cc469f4c3389ce136449948a18f962282612c08b17252b7630a8adc98271dac2574bb585b6034c06c81a6878b3e3473042818502142a045c08b00460f145c5481b9aaa206a1e2c3c501162e3a1e2cbff07891f9e19389f88cb31a24234854319c61b721e2c08b0fce0f145b1865896cb0db40128ee896c71a4c60946598afe19bc5bf8aa516021a2423485430cb10f163f386010cde022c5bf8aa516e61a242a183c51573145c5d447e786da2bc455c836d01161f9c5b94ab986da2bc4299808b16fe2dcc489851708ce1a242a186d910a61f2c3f18d370a1603dc0af8f568fcf2dfc3f384db12251f9e3e78b648cb30b7c32c473799521b7232ccd1f17690ebe2f186d920de34fa177d08d1fb21b7a045c0230e6e022c1778b9716ce354c60e8b9885df008c39b808b17860db42a782ef172e2d9c202853b1f123564401841109a2104c22683a51c722e52177c08b00464184553802301160bbc5c08b99122a11a461286e122360eba177c08b0e6e008c5cb8d5316cd022e011873701160dec177866f17860db432c8c331f12380232cc7370046022c1bd82ef0cb20d8460e8a4e8cb3307455642ef97860bba2fcc51508571bc47c586f310a642ec215910085df19bc1b6853b157217e45278a4d144a1b842028f891006292c32c82ee8bf314ec28a866f06da17e47c486f3170a214c82545f986c22aac551857f080a3c6c3f3874b0e5e21642fc8cbf21752ae629d85150cde29045b18ab9153d380660e8ba2986730745b64c258d1214ec3eb87450fc621648808c250db9022e011873706f6022a0f8c53b0a2a0d3c7ba837502be41d43258f2881172f0c1b685151c0230cc29d86910c5e19bc1b681f11556022c1b086f30fe243742b34e018a2a14ec619866f03e22aac5c28ab986c21a242348e19085641d20f8c1f106c22ae2619ca411aa629320f8c5150cde1bcc37888531f161c8c29d857f0dbe07c436c42998afe18dc148829921a6423239bc0230d5e0db42999095033e1cdc5ffc691186529565ff908c833f067c2ff86050c0229f239bca55004638040af853b0e6e2e0252ace0102be295485c4fbf9f7e15a285cc53b0e6e291252ace0102be145429d866f14aa1bcc378885321133e2c794864b0db1295629d836114aa1cdc5514a558a760db439b8a551f3a04345b847378d121cdc880407b842201ea700c53321120dec6fa8e00a16b443484650958c2a3232846c57f0be942262998f5706da303c014802508ea1224824506186c22922682c6af1a0a303a824c66307d53f067b48df09ef71a4c1f54f4386da2bc2696c6ed0afe34b2717c32711cd38061b69061181d0a0614084ae9b4311343208414998324a42f94cbd80ba0b1a52ac4671e521f943e68a5508ce2282213c405084d312e87b86d68f9f10141d48fe11c5e1f3c0af872f22b63dd261bc72320cd30165ba8aa114860b9633782e4978743c45e1439f873e02fa5b0c66f11390ebe5c083af16052ca626684cf089e1552563c1a5034e011c08b4ab588ca3582346c68d095d022e0458ba294ab139426b8910913717fc3028a4e8df30ccc48745fd93e60ccc4864353865223e2045c45716d501ce37c8566804701cc34d85fd011614cc1dc86190046226c045c08b171e022c8248b7301162954824909b00e61a6c2fe836d08ce0d4c60288a389ce244a1a9c7e5102621541a9408b80e61a6c2fe808b0a660ee430c80230116226e55a80730d361b9a045c0730d3617f4824808b06da309c5bc408ba0920db4039869b0bfa022c3098c37212a00840af8285208e0dd429d8c271f3e226c42984050fc6311a09ec13d0ad1022e82480730d3617f41b68c2716c101ce0398b8f179e01cc04585fd114630dc039808b0a7641245fb8bd10a2a30bc22b895309ca2ca4625408b958e022c5554ac7a0922de456384e512313226429884680e701cc0458bbb954a02ae1b682fe80e72f3c03940238862008c61b407380e617f40558ba7113230da055c073197a10145b740738a76022c82480ab17762a8403984d715722ab437081fd154501ce29d851500e62ca41d3885322762ae45548ca315592eee5dd8c3716c32d846a98b7a986f0db45429089186b184c2d44bbb958e13542728bbb0dc2184c6444bbb923632f4202890c958f14ec28a8b290fe215a40ec8c3502be2eec3f287cd158d30d61b690951c02368405690aa958f119c5634c3188e219aa613c53b08ce14742718c050fca21545dd8f9f184b) (ReplayFast.packedGroup 6 0x31a40f48135193a0db40cb8f7520162bb618e86631f512af65768b4f157930963e7864d0dc7008c3718c691f32008c00a86e30a5a31a46128579032e325480e49e593ca2aaa671c519124532a633180aa95a31a1c60446ef95a2150c56886ef157930ae8408c2a98d30054628c4fb00453036056838890ab303442a8bd0985719bc5dd821114de215628c8854984b008c1b690ab15be07a46f14c21832e31aa602c0230a5a0db4607801b21492efe0cb8578977729741088abc94d715fc2f947cf9e860052055cb6f0a32314203dc2110cfe32a200ac01516f202ac03d8bc3155629345b583610752086629189d480f7086403d801516f202ac01186e506da2b7432b866f1556293417d83610c1e145c3798e011595005603d80ab002a0a868b68a24802b01ec10c8a6b054202ac1b687cf002a2bce54f83311219005628b860100461b94337852d06da2b7432b8ad706ea2b2c379836100292b2e33f8c20854302ac73080ab0c02008c1b6851705421f3c6158a9e8543119c28b86010dca14b4140836105412a5e1f284f507f529ae03d80ab0dff2b2c55042fb9dee2aaa10cc07b033e02ac10c866f155a2dec5d18a4f06c2145c233867f0afe29aa10cc07b01560db42f0819f0cde086428b846715e617843378e39144a19fc86d8dd119520bec37f4219833e2de45218219152d2bce55589e521b52a5e5bd8b790bc2301208cc5e11e4a37441ba883302320d3a479c4f5218910ce584832b123510ae6738dd084332dec10c85e10cfe37446548637051e2bca03dc07b086610ac5d2489989ea31aa215c07b085610cc44c836d1775226603d843316f910ae03d8433174a2df421580230c2a1b94357888f21023f6429684670a2e19bc378907f13a910ae5be8fd90cde008c1b68899210210ac28b84671a321bb437983a70e5e214c27a8d27218a2a0a215cb7d113242047ec842b004522762b885790a961b0c36088f31eb910ae5d3851708ce10ac27a8d1907ca0e9c1fa489994a2227434c802311322e9c28b842b2096280c27a8a96913b3f645b2802306da2e9c28b84670856227434a816f026613d41f284cb1122152c7f84a9787ca432c3ca873d1e6510ce27b802280f701ec219836d16fa2dbc3e78ba488671dd4011407b80f610ca52fca970de1140e34480e70db110ce2198ba48543084430a866f1a321bb41d38727054110ce7ec836d16fa145c5c4868919c50666344868b163d01ee0cc851700460db429686af212a01ec5bd4219977e140c10c407b8d5e0db429690950dc614b427f911900f610cc0e4855908a63c343198f1488671b8c29684ff223201ec0e481eb0ab2114c16d8ed8833310cc011819916f110ce357836d004614b484a819f14be0666612869308ce1b8c296836d223201ec29a81c9215615640af81990896142c2198c690fc9297e357836d004614b484a8b7b06da309433e868f19c6297c14a8bd699c7150c67186d902be214c08c8f7499c71a242a1846919c61b6203dc6e300f5355e0578558988f1a4c6084c259822008a610c8530db530463718d5697f7145c28c8bb297771f3c5b74ad388ce11a45ee442b974a2e8414ac5d7052901ee27f8578804701ec011842b171521562a1885493a324ec2708bfa925324a4796442b885601ec0118b96926b137449a442b8a2a274403d802308562a6e8428aa688573d0c21589d100f6008c1b68a9b151a31e434c866d14922a9c1b0867f0a76380483a442b8a2a008c63c89d10cda01ec011836d08563d0c569493589d224d2569c9d100f6008c63c866d06da2a6c215caa720c210ac5c04a9b86da309c5ba4a8da1462a9a4e8c02300f63ba2286c50d0be519663198fc680f7274432c807b2185274603d8c2493831a54335896f8b124032406c6151019215623486f521821d2c1ba8c210a151cf62c582290ba1196603d8bba8bf330cc5ea84e1124d0bae2a182ea81cf3edc257408b8ca6142a03dc0e700f6022c2fc86590a7614541b68a4d13ca183c39e465986da19bc4f285950a76145483986f5170a0dd43a58c21220117e6073807b011617e430086588ea71c743a946598a2a14ec1b686590e7b41cc7098375219117e61b686010cde17e432cc36122d917e619885f912210bae41988310fc63c8c4b7850a823309bc408908c81cf01ec07384e906f6239a073c37b1556039c08c846b0cf201ec1bd836d0a760a0434c8d0502be0bac7008f9e85d7214c3f18c47080a202454f42819822239a08cc07b06f614ec88e867f0a2a0db45508aad0f9e2a7c2998ad3002b2a8423387cb0fc6005423e40e780f60dec08c83050afe1454337836d0a7619fc551846901ce0dd41a783512016057c140811d062d039e234851506da05f419d86592176057c4298855181e209c3b581f701ce12bc175873d02d904662bf807b06f619bc1b68a8d0a762a2c28a8aa308d2046485d837506a2057c185828090fb0ad443e411990a62154413876b023107c66af883080f7356403d846b0a2a19e40458fd906f60db43378a9b0d32341476a89d10dea1d2c0f8900b13813b5657590811f12202455e4a9b81160dec326ce13155d01ee28a8d590a62022c7ec837b0cde0db455789d10dae1bc47c5853b03e209bc03d815f1daa3ca410884630c9e2a6a03dc66f0de6214c1b6835106ea430436e8a6f0c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c7c21b487d8882070443e4a718da6124a403c375042e0c623ceccfb0ecf1cb442b46fb99f641bc67645058602099215fc35f0de507fe2c0867f0cda0ca437d8a710db612040e082bf0c6e207440f88110ede419c2fa85b7057212740ff827506fe1d9c3ce41ff857207040ff8505104d1d9e82f8f68857f19fc2c086fb0db612040e083290cda0b0415f82410b72201c40890670bea07fc28286ac83ff0d040ff876721fd29c62c0867f08561a8c1208a709f3303342208fc89dd31cbc7744f8f9f1e142a696c66f1a593e4e15990329f1310648014f6d81aa15e27b4c44307260f4a3edc1bf0fb53d7606280649eab1c2417445938b26084a7a7c36d06a13d0e28f90549e7b059c8804f3985c20d6c1a34f33877a3f32724c30b06123922796cf691fc53bde330831c9dd326d413782a69dab1f2c7e14989882218544c44ec99a123eb275dc5c7046132b61b78f9c950b1a1c6564a6b8c0229aa4dac60121192036297880c86970dc454241ab835626d2183c30706953ace30d85489be318046f84eb18c363342750c3691f393a6e074906899e300a4678421584aa085274bc0512061216e0d9885a909b0c2480a478b856a427c3bd8f4e8e4b050c3928f710f160044001884c9cc732a4011476d8cde1db2730c567194e1b72723c5190dad30be34184e10d452f4e28d846701f611fc7c98fa085e71b5c3e6847f1a320bcc1d3904f10492f465e98c2f0c122f425e9c5ff0c062f4a71cc53b1ecd384e09788909c0304bc18e4af987d2188457c4ae78cc603d21e3c613078e1522067c0cf0129062628a81888c9b2b9c55242818c9a384c14049d58a2e27526f1c3870631377e2d48dd98cc20c6a568c67f15a136562e2866a9abf1a5c2e84d598096045a6abc411005935362c38c3498631a646184cef9fc22b02371cb0b0dc51ea629f87a899d30d4c673c9e719930cac45d435386660d4a439c8731fe50a7613a829c8c7f18fc0164ca98d5e0db43e74c9d9f2a18f263bcc771d92379414b8ea098ef31dc147829b1bbd31de6ec82931d3531b60e5813498d3402416a4c519f2a0b52615c0af05a930960e580ef026530861cb802a98170494004875e980b10540164bbb863a0c645dac1d102692d960568d56969f19cc8764ad18d122b42585cc0b11ce0ccc4f0463f8c7e1042411c8230639296652c89e695e32a8c19789f695db414c5504aeb863a2b76078866a957b16a42c285871f3a2a1e081802a94df0dc45784a5986ee27aa4e4cfab005924ce59f8377161502ae0b780aa913b1a6466448558a623c7c015810509251f3e2968c6c8e7f40942aa854f03a63f3a36fc6df19f614ec60c473b811e3532377c53b0a8624ca371caaf14060cb448e429996160a6450146d596620ddc57e461f826231da2b6c53b17250bbe677825f04b609246ca41eb81da19aa0ccc67f033107a60e983168337150c551416f82de13640b784e71221065e1ba86da82df2dc4270890e8233119c28b8a5e818329a453784db11c502ae5be8b8909b6247203dc4cf1032132200acc690232005433c802300f61b9456e8bc30d5e14b41b686d501561f3c3378197033605bc0f4905b0ab2113c0608dd110661ff41fa83a71be202c44f2856d14b1030601186790dca2b740b781e90d5e14b41b686d520b6156422784530a6a2d9409a81eb0bb20ff431e879507ea403c13083b1062e0c748a68f6d06ea198c3308493040e0304137821105de2a020cbc61f0233005433c802300f61b9456e80ab0f9e3144140819b02de04646e8883310623c8c371815f032e40742318f388dc7008c372852d06da0d441ba8c5f0add04662ec8118833719e4011852d06da3524235819a823319e401186e50d5e14b41b686d502de07a482d855908a6113c31e83fd1ff209842e78aa880f71b8c0558119033e01ec08c89cd015501ee198807b11a51b8e05581190bc2288a30fc9c9015515b628c90da833b150c79e41198f9e2aac0cf80ab0f9e0db408c8aac82db272414040ab802a19e401180ab18d214b41b6816d1a9211ac612819b8d323084682416d802a19e401180ab0dca2b745b28bc306da31a43e7866f02de07a409a86e3210221543778c2b0c9a030480e8c0502be32a2060c0230c5e156c1b6817d067606740cb8c0f1cc63764723802902da104c39f8eb31d621c74060841d1ea905be01186e50a5a15e2055cc690f9e005433c80230a5a0db4357819f0dc642046128b65015635242358699021610dc6828f17102e065c0cd8625113a05bc5438aeb04223aea0b7c66f1d762af45dd8211169e2a22055c7cf0dc642040cf866f06da2bb442a801515da1b8c3e79081033e31a433780230a5a0db455e8c2b015612541d38ce90e4e1bb428c8b6e81570db43e786e3033e2bb461280150cde420455e8c2b0c3e2d946348679004614b4085856d0e76057c0b78ca9015610dc34b83a719d21fec79187231a4e2e8239dc52d06da0d440d38381012a355c2b8456d8d5e008c296836d0daa2d940be833b0ada06740cb90691eea398c7238eb91d6637648058075036e05b4028844101822ed474b873b1fa23a82576c01518d2008c2968c9d19ce008c2968015184a31a4576819b1ab2357c7d44aed96ca0db41a88f750702402c09a8aec9abf122c21c4d598a5a1b0c2bc4ce7804614b400a8c2516ca) (ReplayFast.packedGroup 6 0x1c6c00d900e8e37080c1008db701ae36e4152828f07de372424c915b04a2277a2f4cdad00a236dc417900f0172035406b8db11b7206c4126906888b71d5c8b0403f871e10fc6e582151b720334319803f07a617a42268dc108b61efc7c445e981aa015c2b980b71b5a07248b0403f8b3200fc1c787ad0e0e3e248018dc1082e1ed438687b30e361fb46bb8dcb042a11346dc86330f6217a23f6c0c700c91ec62da8db500b61ed4386905f087e0154066887122fa35dc06a80b7035a071c83182b51b7517ae8ac83d4842b1c546e283f31b7a0e3c06a843f1b66456c01f8255042a36d4130900f0606006c11885b121420f544f188c30f660cc42f547158e2a0f34891471581aa015c21f8055008a1ec400683931b82372c38a844d1d7e0f3c2b980b71b5a06b40e481c71b8e36ec2ae8fed1b721fb439986a1029a1c7c2764ebf81aa10fc1ec84a10ae636b23d8cdcb01aa10fc38a83d3094212746d68dc7038a114c75f471581aa015c21f87b120be3dc43e087150fda36e48c1845e8fdb035402b8ae319f202dc2b98dc71b76070c6d680df06161f6a38ad05f0f821ecc7ef87b10e2a035421f84531b8e12742ae845f1b721a84276814d201e36b46d9823704c236d42da884d03f21fb46dd83051fdd117e066863308bd460e2ae8cf31b8d46066e283f31b7945f603c8dc11b9611342085159a2b217a2547c44b151d3cae0a286a6905f10fc6e146f79b8616c4159882f00be0af462d8c59224210fc2208dbf1b96371c02e917d1b62036c3ab8dbb0dee36b40e98f2a905f0004005882e9e570f942de8f2b026a03c4667517f95ea35da8bec5bd0b86316c62c81c91f6219aa795cf2b108143ae6d6814b21d545ee1248dc8a2f301b41ff5177921a2a7c1988b6e8dbf1b6c33f86dea2eb45ac6a28a24a23b185c167911ca2e72e2c2718b749a8b45ac1ae8a9089772c0c1bb8b36896712ec259866a898b28d41bb8a3a897f12fc2628fa69697234c48688e7122622a44878b4b1a8945c61368232a2df20dc0898302a2db2c041bb8b348b7715f42dd4fcf96fa26a407f8aae94c329847e74a29826225b634c84cc92d345b4514896d01fa25a2514c0f901f628a28b6c8d7114a03fc466516b86c20d6c51d50238a6610c2714d0231209107e8b58e29083e370a8b5c425083237023d0c0c70f42116a80bc14302513a662288ebb0b8e00a405f4e49836212840944d97887e405a22dc41908b5356e6ad8e9904be36326adc25304aa365a4dcce491ab525ee45789b901fa25ea8b4d1691175310e2338c430a1145a64fc81df12b5459e4f0842913f5325e2358c9685e71194179516588ca136423f418188ce03ec23f417f82fe06027eec4fb18d532661de8c9918b93d061de8d4a81c303340704d7d874e352a660c4050c0633042844d7b8c3a3d020b1c22b04d505860b081631fb935e66bd91651af20a3c6be516585260a5c6c8515f8d8e101a8adcdb30b3236f28aac63d1ffa18e26ccd05f07a9363e3c78f389af735ec6c7829b1b31454e36386d116b5453e3308ff0a297186424b4c8d8c2e32325aec52f07862d728a2c6030a4e1bca633cc671be144f64df851d139526de290851d136d44a621c8435074e10046494e3b8a3638ea049c2ad01a6024a88ec36f054d44661b285210de53f161d48df08d9315840da81e68cb711442b946578cb6195c1f28fc48d831b0436486428f4f40143d34263846a098a88bc6071a6315f46984fc18c023f02637cbe109d224aa49ec4e309ce24f24a0c4e309ce2502365c6cb0d821b24637511395c618e2637d07718de31aa286c603080a146428650678d160ddc1af8d28923f236c03f891e9f9b3f34833510f83aa1542774c2bd1dd144360f5802aa20719e418c831d03a22bac7468134853b0d7414e4c7d98fa42fa880c047013143fe30d8c7aa1f3186c2d450f78a5e0f0c21b4ced913a00aa571c45319e92b7e30986389533073c56f4a2f945e2a6413a8ae281cf1a2407386dc980b119434490bb0a7e135c07340cf8a6233b2020c041019d0e5e6028397005943c66a4852909de012c21b50ed88a618a2871c6710ce623a286fc5310811088e15d8222a1bb16d482745d18d2a1cf42e8802aa1b32ce41bb8b04817702ec03250d78366032c1be4ebd9d7a096c12a82491d293af686b823b049a3af286bcea304823a6286ac22b04c9422629d8f2321113c1e29784949df719c429286f29d8717847e04e0b9e0e3b0c2da8efa8303371470181811c15430601990c0a19300cc17450c583d60442860c24f00c1428e27d901ca12b0b9c1a3508d83a604e283fc77b0f3103860fd828f01c141ce0d89147024541a603b82b1051e3f2282dc2b105913ad61f985789d5f3ad47574e15840208ba0d2ce15038a0692636c0ef18d9045e0218116a0ab03540f9505388920e7405f42158b6a08541ea504f93220f543cfc00d00261e7a825c53f0bdb24440ef899c8b7717642dd45938bda164a819c0e9026d40c657d8325153d116e21e845a90530bfc36886c7105216a2806c5290dca2c3a7fcc0fb09093fce2c18ff185fe1b442d445d18b120f9c2e84fd18cde2bdc324887a9a3f347c36e4a6194c2236c27188d69f9f29a453c84e511c5298627484e714c103067da80c08fd30c2442687e9066d3f3620c86349f572a1418486fa99db)) (q (ReplayFast.packedGroup 6 0x16c405688430f86371c0e981c91b5a36c411e84a11c92403c39980450f6a40ac6de47c39d7636fc1178447093a1f0c45f81311b59210e6e281d103aa36b42658dc7093e22fa3e1c49f035a08c41178ebb0b620c146df875d82521ccc3da871a8e8707140ad8db08e8305246d6471b89520f62383c703204e15da382c30b1b75116e6e4823d9aee097c6dd830b1b9635dc06181ad1b6600cc3d780611b5e1c0c38281cf204e1c1c6e390170246126c254849f002236fc6e285c707da414c6de8dc11f12370a010c2011b6e36cc010871b0b8e08f422d8dbe8e3708046db8db3093600a401086c91b7e12a42508dc71b8a114c3ab900319fe036a38ac2011b6e36cc24d80290042372c2f487571b8e12a46df85c70d93114405f45e99b960ac46dc823d200516ce06b82610462403c6e48045214201148ad8db31b5a00fc6d88261028a0954461457381b215ca2b1cdcb00661fb43819005089a114c6e08dc71ed212a424d8dad18da12ae2838dae84fb031c0ab86c881cb09f46dd8dcb0b6212ac6da811d01ca36e413082311a2a006c2f440e5887e158c01f8db100ae03943e187570b23371c6e4856108bd158e2d884ab1b6a00fc6d880cb0362015406b8db920d236dc0378d1489571ec40fc822101ca1d7213ecdc303c609546e441e380aa00fc6d881b1028a10fc06587151b6a0c2c1ba80e504fa1cc481c87170e9a3fbc19c833503ce078c6db82f50ac2158c10084a502be3eb2252c19319961d0213ec03f1b6206c402a8129024612a400480df1b8e01f40e782b51b72372c06b827c81cb00fc6d880cb087e05140d88c571ee21c3c388812902461a9c0f381e3066a12ac252801101ca158c1b181930e861d1c3b886b71b9216cc2c886310bd51c5618581f904760aec10e875d21323dc48318009024503161858dac807f372432d803f1b8a1c54062865b9b920b1e12a8db2818b0354062865b1b9503160628dc7089e015c06a8cf2818b36b46e5821510861cc438b80c50e363aea062c215058e36ec6e482611b720c2c0628dc5029a1e8a421c2c71b76035402b8451016e070c06f830b108533de1f88dbe8e2b370c38a8dbe842b372c6da82151b7233dc6e48245007e371438a8dc2807f37246e183f11b6600fc6df42159b6a37246e1821519ef33dc6df42c7a052035480782371b6637241638dbf1b8600fe01f8715230140a66e480451b7a36cc16382551b7e00fc6e142c780ae03540e382c6858711446e540c5837a0ad41f88d77018a01c40a482591b6a4104040877b06fe0b0c164833b051a18bc79a8db700ee410c21d8dcb0b8e18aa67bc45101aa015c67b8dbb016e15cc15d81c9038636b46e3830f01be210c3988fdf205236ca421c843231b0fc46e2518b8b6a36fc163c2c71b9503360668dc2a31315646e34f01837a01441878f0120c6421c84c800f04493c06004800b1e0146160d881b3198f36b44efc3111b7508f603b85c71b7e01546e480b9015e02b411e8d7701aa1ca46e18db11b7210fc31982b1051e09447e382c5036a1df46e3871d13be365c6e2423d9b9202e4019825700ca1c0c385823d0ef636e4158828f058a222e3198dc2847b370c11e843f219236fa11ec0d91b62370c05c80ad204e401401985b100ee316c62c823d1b7e222c3c2849b0022331c05182b91b76372c2df85c521de36b40a184a90246371c1829064a1df0c4456e813a998f013c3cd875f1b5a06bc0d98daf1b760c44663423d9b8600cc3f685b10e06404411e8db52193171c6e5423d83f60adc11e821ea007035c6bb803301b236c46e180b90362050c8018db5219210f421f91851b8236fc118823520a608dc182849b00c23f9c80b50c98172035c6bb80d91b62400c6da8143036200cc03b80af18b631648648dbf231208c411a8237060a01843cd87030572409c6dd81290626126c1cf50c981b236c406b8d770286370c05c80af015a1c9425490c90936371c386871d1b961fd431790ef0aad462605c80d71aee03646d88029028606c402780af017e126c86487032116409c7f78129230f36ec1828c0ca30b316c62c843d087e11046e08dbf1b8e12fc829500383620adc03847ad828604cc6d641bb893612a43d641a3837e06ec0da8dad1b5e068c6d84ebf98b631640128ebf0cd6227434a82349d7f0374012811d039a126c02d86610b7e08c411a8237060a3afc0938f710e12400c7c191839f2a1d5a801c1cd08a202dc80180b922fd3afe6d68145029236c46bb8ebf01aa0b1c269517da00a409c8be8305062236b40a48128a2fb16ac1808dbf0b620f628b0c30506223d146d651599b8a0fac0ae86a1119523066e48633057a076406d806f07e237142b2815b04b62302891c4c71b8d0e462208390a1af01c46da500381ae36e47fe825b1b913ff606a8db11b86035c6dc806f07e237246e28633028e1594460c8c911821b9432186cf18d5302e3e087bd2072302a446c7b111191ca602b87289e570c141888f2b1b593fbe03b82b920c53d868608db28f7f05743df4ebf80ae03540e48f611b95277e0d681b1035e36b46d784b901de04d23dfd1151b891ec62da8dc8855b08041528dc3087e01546e48215055a36c23d6c13b1b590ab610082a501ae370c6db807700b640647fe862f055a1b1c1b58f631b8e0e1c2018dbb0e3a0ae486b471b9b66) (q (ReplayFast.packedGroup 6 0x36e40d68d7703ca345418082371b660854182906d041203646d8421588a2158c6df42098e121c4438781bd028609dc13e8339066a079c29082f5094907962d885c70f0a36fa0d6c2010b65060e0de8051018e050c0b081650e06422c8029027202e048c24d80111b963a646df843f0f0a3fbc2d88d151b6d059606382e882c300cc6d9415984863d72092c7b51b7a031c0658dbf087e365c1c788050c5e0f5424e8dcb0b621fd46e340e588be3722065c565018e3724319820908c103260638dc1083e10f422c40c388a2003c394409f81860564174402180ee0a3c7e3400f9b86031c0108db5001e11046e3809f1aee05a4064409f81ca36fc8c680211b6a370c00784411b8e07546dd81d31b5a0c3c0e48db1039e037c0638565028e41ca007cdc3018e06b40658db1001e36ec0e881cd03aa36b46d780df1b8e15840a2809f1b8a127c0f2812503061ccc38e871f0806116427684eb0c123bec565409f82c235dc0728cf6801f370c063816502c235dc04f80cb1b6203946df80211b6a014c0d682bb00fa1c3c0078dad03a6371c2b081e707e21d0c6e2400f804236d40298dc3018e027c0d682bb20c642640728dbf061e089400783f11d2e072e0a38dc4813f370c06380e51b7e00846da8075013e36bc0e581cd039e36b46dd8dc71e02127c8c64161819636c46e180c7004236d40b08075000200246d781cb039a36b46dd8143205e21220b0cdc3018e05940108db5035a37241259121057636ec0e881cd02c236b46d7820f95ea1c0c81387de8197370c06380211b6a06b410a81c5038e35dc6d690a91b75031e06380cb00cd05962d880b502c9082620b84d082cb18b46e540e59b8600846da843f01ca36b40e881c51b7636c415d80cb02ca35dc3d886eb02d3092c6e441659b8610fc0728dad039636bc03a81ad004236d402981c51b62032c0e88dbb0576418c82f81d31b8e02d41c8862f030a371424e83d90b6218ac6e540e59b8610fc0108db500a606b40728dc502ca36c406581690952371c0ea81cf1b7636bc06f82bb061e01d48318e9720be050c6bb818587e637243e88dbc82d306146e181651b6205a46dd81d51b8e158421f80cb016a372c1ec905f0f823dda0c2c0210f6236d20b4cdc302ca36c421f80cb004236d415d87b11e0105966e1843f004236d410a81c30392071c6bb8daf1b8e36ec06384a90f1903966e1843f004236d425080e51b6208540e181c71aee36bc6dd80c70f1903966e181ad019615940a39147028e00846da8e49041203920b0c1c703a236c40a18dac8253342414540c9804236d40d681d303aa07246d680c91b7503961878dba819340d46d84021804203246d8803f038a1d046bb40c9804206140d681d901ca35dc13081451b9236e46d680c903a2072c0e98dbb1b5e371c03a8dc308821584319878b112a224c89786e50d9e190a072c157004306140b0902702ca36e41308dc91aee008411e80e51b76371c384870f025222fc6d84129838a03140944165819a0592033cdb1007e35da010c161204e019c0d681d1039a08246d680df1b7e04946e5802119b105960b09027035a05943bb877921161c3c0728d77007e36c46d981e7041e36fc0b4828d051e402c6db420f807e36c41048dbb041e371c2b08dc2841f074c0e78dad01be15da0b4c03f057a019c62d8c59219202d411a830100520a9405f83f107de12fc6398e3311ad05960b282bd04da06120b2c161204e019c32d803f1b6236cc6e581651b6e08042d58dbf041236ec0b4828d050908260d681d1039a07546d680df1faa371a0b0c067030a196c381877301ca35dc01f82611b6236e46d98161060236dc0b2c2b1051e05920b0c65b030a37241308db9007e36c4064822911160b2c82d828d050a36da072c65b105a36ca033c0e51aee196c6d9803300ce1c0c0728db31b9208f46e38d7700660c1432d9027025236c44619006825307140e18dad0d4e36ba072c18504560c1432d826102c236b46e481ad01ca126c09487310e2e0ce43d18dc5122e17742ec891b122a0fcc4c940e59b7203946d781cf1b8e2444254849f231a36fa072cdb30d4e1cc438b87a31b8a0fc41f98dbf1b8636f48ad838f01ca116a0b0c185060608ac182803f1b6209846dc80c91b66196c0d680b518b631640e881cb062a04c46dd8daf03422184473891111520e7c4328917056a36fc1e883cf206e216c104820f02c1061632d80ad0686072c0e981c51b5e06846e38db10eba35dc3e18131201e006c1188303117616c4056900f008a36f40ad8dc507e2370c6df8dc9214210fc2b0838f22b628742f58a1712ca278c27d86310306061489b8a108ebb0d0c0e28db102ae196c45d43439b9636b432d83430eba33cc75dc1491aed33ce6d6803f108705146d8445b8c6610fc2f54343815a006c8078dad1aee0d0c22d8dac8687052432d83430eba372a1a1cdb1038e36ec0e18daf0cb608046db8357068627aa22dcd770cb6030c0a18dcb0eba36cc01980610e06409c22d81ad039a008406f81248f8702b47d942d985b236e23aec2311b923aec6df822f060a16c40d687c3108635dc11e8dc7088e33cc6d684a90eb933ce0e28db101862bd4461c7090e1e22fe13e8dc2847b074c0ea81c91b5a08f46d848439b920fcc850915b11851f0e75d8dbf046237246e2822f060a) (ReplayFast.packedGroup 6 0x371c03480dd1b96072c15288431d2d019e0388dc700ce36bc07980ef1b5a01a406e801f004a003c62d8c5904ee01f46e582150396114c11a80b7060a421c0de8dbb1d7e2d92041c14915e901f66e580ef1b5a020c08f812100e2371c13b809b1b7e014403480dd0396114c03e8f710255020e13b80671b5e03cc0778dad00d203740128c5b18b2020c6bb803f1b6206c46e58215039608d41828e968107026c6df80ef1b5a126c6e180711b8e09dc03480dd004a05ac04181b11b62126c04d8dbf01de36b42508dc5062b372c152c45319fd08962258f5882d701c46e38027001e01e40008dc105d2112c206870d0aa2105c38e910a8107014474b837d02d60c143da8007046a16c43c2407180ce36bc079802518b631640388db501060c14152408380e236d404180ef1b5a06fc04d8dbf0952019c6d7806901ba09dc8438077043b36dc062c34d143d020e13b8dbb013636fc06e80ef1b5a03140df84a900d2421c0e58dca80e3372c0388db901de36b40df809b1b7e12a40338daf00d2037400782770396421c0418305061e36c46dd80d9070605c40f641cb804e01e419c408384ee03bc6d681bf013636fc254806901ba0612038c0ef1b5a06fc04d8dbf095201a406e80cd00e235dc01f8db1010606160a28cd2824b06146e24083804a01dc6db828b00ce36bc04d8dbf01de36b406e833b069a36ec18787db01062222038c0cd01de36b403481bf00e103264c8879f07b5019e04d8dbf01de36b4028806900ea06dc0338db9019203342d88125220a371a092c0671b72007c00780cd024a02dc077815f01ea11cc5b2406780ce36d40778dad036e01a40078277024a1ca40388d76824b372c0778dad036e01d404d8dbf00a201a421d844d08a60df46e08dc70f6a0e4c25483d2819303bc6d680671b6a0c3404d8dbf105e36e40648dbb019a372c0778dad036e01d404d8dbf00d2037400f90870952460c6e340c9819a372c0338db501de36b404d8dbf003e003c064878d093612a46e3835716ca02da033c2771b9601d40778dad036e01a40288067019201f47b8809b1b7e03740128235060a0492064c09b0629019e0af809b1b7e03bc00f8025001e09dc0e58db9019208bc18280f508e6019c21d8447016e2d946e3406781de36b40db807500d2037474b9043028a019a064cdc30456032413b85b101de36b40db8075013636fc0288069087e0df43da871b20ca371a0e5c0251b86072c11782611b66372c0088d76839701d40778dad036e01a4064827700a2026c6df8dc3087e01f47b880dd001e0c148b08f2b0fb612846d88dc71b8a03642b581f2819336ec04d8dbf105e03bc04d815f019209dc6d681b700ea36fc028806901ba01f47b880c5024b1f6c6e384530255032657385cb0cd203d204dc09b01de36b406490c90249049e1a68db6824b026c18280ef1b5a009411a80c9861a36d204dc2c301de049c7b88709019235dc04d8db5024a36e40e5814b07da0d0c6de41cb819a3d82092c025001e0894836409b819235dc0938f710e121cc47ef806902b2072c6dc809b079d032609387330e3a00fc1f783f11b62370c6de8dc50aca03240928db90186372a0e5c06902d20016002806482b3090c0ac8005800a0872093c0ef1b5a009c62d8c59039606fc0d881b71b8e36c46d7803f01e635dc1e880ef1b5a037424d84b70296049a1e8c0bf1082372a0e5c0ef1b5a03740918ebb007e0fc40e58db0879f03bc6d6806901ba007c00780b70e5202e406c8d771b62050c0d881231d2e3dc40008f54844b372c2e38224818b03bc062423d8b8e08f21a1c8711b9108f611a80bf060a126c7a241af8eae372a077cdcb079e03c40138c5b18b218b42d888411b7e0d0c1e8801f001e0f3c05b80b9047a36d40778daf00d2110c82781af1b6200fc3758d7687a30f3c11e8db5049637221e7c0ef1b5e372c1abc453089a371c2838dc0868710546e0424b801e09141258db90e5235da19ccfd71b810c564178dbe857b11046e1423d84ee0c546df805501de36bc15e83111b7606e4182807500d2370c21f909f010206e403480250d560dfc11e8db6862b0af40788c5b18b20c54335812f004e17043648dca866b17042e4866a857b316462d80f1004a0a9611a82151b9509de0638dc2847b0cec145412b801e1f6c091812b1b8e126c25085571b8a15ac421406980d2372a0f2c2a5025501a603480dd004a07942288453089a36fc6e38dc104ee08d4182823d1b5a12a43ed82a59ee63da211ec02500d209dc11a8c5b18b203bc0788315062236ec764823c850b03bc18881b284ef07942268dc108a6371c0348c5b18b2141c10a80f31b5d089631382d3046107960348c5b18b2079431682158b7e36520f2c027001e03cc23984151b5e3704283918883673e94805835680d3007c012800f1b6a0acc15b8dcb1b7236dc034828521e618a2034cdb5057636ec00783871b9611346e084531b8e0adc6db82bb1b760d342554011806608dc063800f042a019483687030e1203641699005204e1c3c6d8815700d236b40d6801103ca18aa034cdb102ae031c00782251b7606cc13e806903ce371c6e2855b0972155a11ec2b91b6d08961888c0c835b36c40d88577230e048a071c1bd211601440638fef1b6e1c0c802811d001e0024008800301c61d7c15d82b51b6a)))) (q (q (ReplayFast.packedGroup 6 0x34005800f0b6a372c65e8dbe8017002c0028d7700ce01646d6814910d5019e005805b00b24534005805b000a35dc6da80591b5a0524186885e8017002c6e540538f6a1c343f6400d9b6a05ac6d9800d041236fa01fcfa7046100360028d770ac6370a005c0051aee003c6e180b7018e11442268dbf1b820b1c0b0889e800b003c02b8dcb000a002c0068db902e6188405b400d9b86002c00285b1018636fc6e58057001e10fc05b844d00ce37043e083931b31002e6e480d71b72096c0028dcb001636d42e285bf1b92035c6dc8dc30c66030c6df843f0b6200fc6d8800f18b631640068dad0276117c3e087c520be1dec1ec8799093643bc6dd400d801636d46e480d71b72370c31980c31b7e10fc05c80050b62015401f8db100ae007c0d8805308be1f043e287bd20be1dec1ea809b07b21e6400683931b7a36ec3af8dc1008a1c546104053800a372c6e180d71b7202e42d880c31b7e372401f8db10ab615846e38053056a40946dd4053836210fc02a8053200a1d7c00683d480a718cc79b400b818636fc6e48dc3087e035c6dc80b9015e00142d8803f1b62092c159800b00a500160618dbf1b9200fc6d881251b6a16d400280af0172035c1258db91b86014c159843f001704ec431904e800b030c6df8dc9024a36d42da8dcb007e36c402b800f001600146dc81bb1b8602dc6e0843f08a60e4c6e383d51e8e100a002cdb50186372402b800f048a02dc0028dc28017030c6df8dc9024a36d42da800b0c5e05cc6dc824513f905ce00582dc824b030c6df800b1b9200fc6d88057001e08cc68a8231230a36dc6d98125016e370c15681730c5e18cc16c4173807e36c46e58dc308a6371c0638077018636fc02a800b07220ac46158db8824b01dc0618dbf00aa372405c80d71b72370c158828f04a210fc32c40c39b96030c6dc81251b8600fc4608db0828f448c6d641259b96114402b800f016d032e14782c4801709dc0058db91b6609846da81f901ae08dc6e48057001e1ca421d80cb05760adc6e58dbb1b6e030c0dd8453231636fc6e08dc707260f543d98fdf04420c1428389e91b5d032e6e4800f001636e4394843b04c236d411b803f1b62372c06184531b7e371c2da81b5209d002e0058dc2814304940b9400b846e00fc6d8800b1b6a02846d681b1028a051c0658dbe828f372431980cd007e36c40a381e70e9a1d4481c877b20b61e641658db71b760a346e582010b56330c7958dae828f00fc6d885652319032e01f8db1014236b40a281b11b66033411b8dc900ae078c6e58dbb019615846e3806f0ead032e21f81e70ea6117a050c03f1b62002c6da8dc90c6608dc00f800f027604cc8c283111b760ad43cc81a30efa36fc38e843f08bd002e6e48633046e00fc6d8801f001e0acc0058dad0276014c6df80a10efa1c74201883f1b8d028606682c880a70acc21f85b508be1f0482f90990fed002e15980cd046e372401f8db10362002c6df843f21b9002e0fb8237231a002c01f8db103620acc0298dc90c66033402b83911b8e3ff4050843d1b9637043ab80cb1b7641fc3e240a18566014c7f5400b807e36c40d882b300a603346e480790142002c6e0839d08920fc46e2814708be1f04605909909361f6410f41f7807e36c40d88dc9001e156c2b085651b8e37140fb8079014237042258551093612dc3c38dbe83ef00fc6d885651b8a06c415980531b9218cc066823707e20b246df87b90ee506ee2268728834736c4063801f001e04d425e84c71b8a371c2b8815b088221a44339000827700fc6d8801f0ac2159409d409b887e0aa2033c03f1b6210fc2298590800b36fc6da82b3018e10ec6e5844d08a637046e380050f62413a002c01f001e06d40df8db11b5a00fc0338d771ed21ecc3da8fdf0e1a026c00240219b9611346e084531b8e0e4c03c81f700aa031c21d801f001e315c10b82011b6636dc158828f0346008484f90631a0218cc3b4905f04f60f4c1ea85f10376129c25184a90d5a36b41a089de8347068c12bc1bf0382331a104c2c302d50616227816b030a3714227805b001e02dc0e5c05f1b91061622783ed096e36f482980351b8237240b58db904ba18cc3d0416b801e0044836412586762222008c0d91b62055c6d98dc3024a08cc0088dca824b37246e180d91b620c146d980b9003e095c57a87090e1e1c440928dad0f4609f409dcdc5025744546e341258172370c6d9825715ea1c0c81380d91b620c1401990030d4e36dc6d782091a2a08046dd82cd1985017e6dc825d013e1c24388805f02ba45c418287a2813f36cc01980b9013e01946d8824f01b236e208fc01f001e126c2508dad062204ea077c2430566033400f800f2116426457a81590296026e182813280fb090c06686f680e336b40de90ea80d3057457a4067803e003c400401f813636fc4178dc31b96072c13b807d01de36b403480dd003e36c40d88184803f026c6df80671b6a007c6e580711b8e2b8c6dc811f007e35dc3d88f92823f372c0338db500e2371c00f811f1b6200fc5718d77048636e208fcdcb039609dc03e80671b6a026c6df80ef1b5a014403480dd03621c9466990631aee051c82f812480fb09dc04d8dbf01de36b42508dc5093601c46e3807d03620c546d8407d81de36b40338db5061a026c6df80ef1b5a12846e2849b00e2) (q (ReplayFast.packedGroup 6 0x83a004c65b0002000c06c8db9056a36ec1588db71b960acc6da80a70146001c6d680051aee00246df800b0e0645f424d811f095237141528dc68017000c0028d77000e36b405c80828013000415a8dbb056236dc6e582b31b6a029c05180071b5a000c05c80af000a35dc62d8c590b8e16ac189839f0292126c7b0917d0e05000600080a5000e36b400180b9000a35dc6e190d7105e36fc0028d770882371c6e585c70309000632d80071b5a00146bb814900120174385877b000e36b40db8daf001600d46da8001002636e46d9821d000602e4006862f199a372a004c00b002200060038dad000602e40028d77001e01dc03a809d000200246db8daf00c20d34381902718e2048a01ac0051aee001c6d6814922f6002c0038dad001e00d402981b7037e36bc6e3805d0e0640448328305070e1aa4093405d800602e4002917e80a745ec008c011000500d60038dad000602e40028d7700ee01d404e8db71b5e3f6c7f44013800e36b400180d91b6206c4008c0b9000a35dc02786e88017001c6d68003017200146bb8dbb037a00446dc80d91b62050c0058db502d2174a005c0071b5a00146bb8003002236e406c8db10286002c6dd80b91b6600cc009879b00c200243834013800a35dc6d980330006001c6d680d91b62050c6e181bd0172013c11b8e151b6e3fbc8458164802300146bb8011049e36ca008c0051aee05840038dad1b7606f40028d77009e000c05c8ff71b6636ec0028d77000e36b40a480051aee00240038dad037a000c05c830b00a5002e6dd800b1b6a004c01a8dbd00f237040018db30012000418280071b5a06f405c80051aee00446dc80db00a6052c02e8703204e3c7424d83ed1b7e1f6c6e3856b044901760028d77049e000c05c806480a7048c7f390c08023001c6d68003000a35dc06c80111b6208ac0a1825310b900d6009800900020c140038dad037a000c05c80051aee00d46dc80d91b62050c68982e8806b004c03a8daf00120c140038dad037a000c0028d77003e003c01a8cdf1b62050c09190cf0e6205f404080a0806b0c140038dad000a35dc01a90270292048a01ac0051aee1c0c12c80348027370c0038dad037a00146bb83050026410c6dc4013800600146bb80071b5a0c1406c80111b6208ac0c1400b800e085c18b400780be002c8088003000e019c05c80051aee316c62c8013060a1a640298db500ba08dc16686a91b6e3df4335888d098636fa02ec0531b6a00146bb824700b9017e6e18067087e11048918dbe80bb014c6da8013060a002c80880030d5236dc02e805f1b76088c2d88f951b95017e0338003000e03646d8834d1d42068437184f722d101760298db5001640440098305000636cc80a90091b75014e0338003000e00146bb8c5b18b200446e585c7042a12d41fe4013801e007c099400b8006001c06c8db100ce02e40028d77003e003c62d8c590e06002c6da80110d2a004c6e284b51f4e014c11787ad00d1014e00180071b8603646d880670026371425c8dc70ac2002c6da8749017200146bb8157230a079a009c003000a35dc381809e80171c0c0028d77048e000c00380d91b6202e40028d7702ae2bd2003c067000e36fc2638dc7097a37140028d771b7201746da80ef0f82370c220855d01c9001e6dc805d1b6a0acc0028d770486019c24d80070e06401480887b1043e004c1eb4007803e003c09980051aee36e402e8db50486019c24d800301720c140038dc70972002a003c2b3000a35dc1218003088e014c0da8db119be1fb40ac8007107a1d82029c0030172014a02ecdb900ce126c00180b9000a35dc027801f001e04cc1888dbb056a09640388dbf00ba1c0c7b087bf02ae371c6d8844704ae337c3ee80010fd901760388dbf000a35dc6dc800f003e04cc12c83111b760ad4033849b000602e402790051b92017402f8dc5222a371c223825720890176007801f0266019c34c849b000a35dc2d8822b00ba04ac8ac4071800a35dc033800318b6316425e84c31b8a0cd40e54069846e2bd202ec447200a0f62010c4dd09c62dc2001c01f001e00846df807100ba113c6e381bf1b5a000c09a405d804236fc007805d016d019e00f800f0269002e0348dc4800701f46dd8071004236fc02e80031b5a06fc0d78dc68007370c03380211b7e000c6da800b000a35dc25e84c71b8a371c2ae80ef0f82039203ec071004236fc0de81c1028d01c603380211b7e017400580031b6a0acc0028d77019a013c007807120c601e46e08449016d01c60028d770016000c6da82431b86422c01a8dbd004236fc1f680ee806b00d43f64067857a371c00580031b6a0acc06680051aee090c061806700e236ec0108dbf00ba06ba033c067004236fc25b8dc3000a35dc05280211b7e002c0018db5087a370403e9052818700846df801f001e04d42638067857a371a029c7b1019100866e1800b000636d415980051aee090c066843f0f621baa001cdc300b6002c06680051aee013c0078dc904ba18cc05b843b00ce0b0c6df8dcb0042114c22682351b8e3704182825700f2000c6d683110f1636ea001c4a903ca3da4001805280cf372403383e31b7d019e2d8843b000a35dc0058633001e372c229844d1b8e37046a8905f0f82117c201855b03e636c2006c2b10195002e6dc8dc9000a35dc00585b1058e) (ReplayFast.packedGroup 6 0x5c11e86c70da60af408880e90ade152c2a68d0d06d60e1c01289771ae6035467a83d308d6156c36881a3009e0164782806190123dba02cc62b00b2072a027c0b9199a10040308075009e37cc6e78df91bca37b466e80511fd9013e02780a710a2036420e87190efd036677382b51dad013e030804f087a3c32030c1b9036e394a02cc6cd0d7e2104315404f80ea013c6d38d831b3a36a420e80510c661172027c075009e00bc1e88ed71e1609747e44055875e13d41b9836f0da61b1c08a83cf0a9a152c03084c7048638942bc805506d60dcc0bb8e0300b20a340f68f651a1a0e1c71680b901b235fc68b8001087e387401781b9056a0f4413883d71c55090e1b5837306de08f40ec8340847b1b4c363857880c30dac1b983cf0a9a13d436986c700c24024068c1ed0af101861b58373079e15340bb854b06de04541d784f509361b4c363828d0af207640f680b901aa034406c8d170682380c6fe8e1d1afe000411e802f1c360c3c1218f45204e01821a0c341073a03e41a2439d91ce2f4c550434187aa0d04472423d8d9a1afc7018dfd1c3a38b46bf80010372014415a802f07a238ac1eb82710efe38dc21f87131c4a40e425f839d04790f5e20b84251ede388a1e8c41d07a10f5607c80fb15250f4e2358ca087a310f413843cf89ea0e921d7c4f506e60dbc36382f9990a0e420eec3751b1d076e1c88b4f06b20ebc5be8fcf1ea2225c48e851702ce119c0c08bd318821f243e981db03ba3e2c3c787470eb2143c2858f3904fa0614222837908420be21d7c391169e0d6433f833110c2243c482851702ce119c07f847f18821f243e98f231f161e3c3a387590a1e142c2a28f391f4209f40c2854706f2108401c80bd04e10e9636986c70add0d5e36386d106ad0e7e7918cfa872b19c43398aa087272ebc2ff8bb0872325cc454833113510e0e1be860706210df65008aad065a246a1abd0f30c750d1607f890e868744d45c743418682263c07e88a6868303fc07c890686732c943008b2c866b2e643008ba2862b0c544a3860112a10c860468110862b181c2ff894484a309445c743138d8e07f2188caa7122a0cb44fd430d95362e6a175d08517350806306820083230d8c0c841818a2e06020dac68703690ba61908e2e85bb145c62142d98cf2325a165c5ff0be90a76302829c85931a042dd40158b1e005213ec52504f90b1e21f880481471a5405142c5851a3512161c23b10990af623590f0856f0dc455e42b38ce21952158c61721e90ab630090b48553114c39f42a58c020eba149c60d18950a3e33690da84fb0d8c5a4427b8cf63a2a13bc601182d0406295810084af1b948b142519232077c4d2424f8a3e0ea42718c7c849710048114249842e1e92122c53f1cc108ce0a08e42845f0e9c7f142258cee353a111c6810bb2183c57b422187fe0e541fe421f8b0643b42e5421d845a081a107c671188107c60f886a28413146c0b38a5e8403148c43a409d8ce202720fcc3e50d2a11ac26441f78dca14ac2ba41e78bfe10aa0c8c0ff0a4a06420f1c59f0f0606120e5c695099d06fe3008594836b16042dc41b194da18b20d7c6d31f3906b640d86348347444c321407780ee423a0d0c4cf01d201ea0c2c2e106b60bf20c1c5210b2d00fe01f831c82fb11e4412417b85ce209a0bac55d22750466339851d09ca03f408c86730a3a03f43c041198ca63102009c4d7002503be08c80ee82e708b418e416b81f203f44cd416992ee16347bf801b022105964b68d75025e33aa045cf9f10a61e443f1808b068d05864b5835d131505662259124829719c45a2414780360094089414392f6050c07d80ff11e1050e49580f9158904ee13a8052826703b45a9412b8dc213ca093c35f189e3e82092c0eb02e9048e29d8fbe823f15a48988508823309246ad40ef9ab6091c11d8d9281cb138c57b40e3874a104a06fc6150dca3cba06dc6011a59033630b897c8197334460d40c98a92031e3688f9c81870ea47f140bb87ca2d52052c64b0a4a3102051c58907ce172a050c37b2011027e89f8438813b149407d8c408107020c07d80fd12fd020e4de80f9159102065448a7908ae297203ccfe500f2139c2748bd480fb24f463740038006379c6ee828f1bc101e67f28c031fca13945ee407180e2250c49884d7127101c60388c33124d01c6271892480d301a472181491b1501a60ab81451b09019e630914280cb181c2eb857d0c6a358c2ce40618e0602ea02fc3a718cd01761b781031f39014e2ff8ff4806b0edc783403388d20baa00fc27505ce0ddc1ae8344802711941d4852308f9004689e85250a422f9a007c5170a2a2f9a006c6c50d8610c2005c6710231002630e873a800f198418c400591f20ddc482400380063b2c14b8ea280070a6c1498e9c8003001c6d680110e0a002c6da865b000e36b40028d77001236c40a18001000602e400f800f1b6600cc2f480611b6e1c0c813800d01be06b2008c00b1b6a00040038dad000600446db85e91b6500460088dbb0cb6001c6d680051aee00246d88143000602e400f800f001a36bc0b087ae8023000c6e1865b000e36b40028d77001236c40a18001014e028c05c81611b96018438180e30b45002e000801f001e0aec15b8dbb1b6e002c6d7800d869a05ea005c0071b5a000c32d80051aee00246d881430172))) (q (ReplayFast.packedGroup 6 0x3f0a1edc4a91cbd0f661898e5287af15f42eb859c81bf0da406f43d58a523f721e8c66f22910f3e4b8836314650ebe2908af681e703cc85243ad877a13f47c286c30d8a326a12ec25d0c690e96330866309fa169a1cec52501f645921c7cdf1192229aa1b5c6331db109c629d827086af3a4c2b28f0e81372e4429b8b868077109401d838f01361e9c1d643458bc6280a1a0c66f0ce22fba197c61720ed0ad634d85e105690c8627d8529092901e66188cec80e301e40384313862612a424f8ee086273b8c2508eec861f2c0c5cd832913f50be64ad8981065226a2175c61d03e90ae626c84e314290ad65cc8ba70bca2802159c0e9207a04d20e4c579039215ba13fca9f06c6266213ec91b06622ab2138c5431599097621184190be5090e8498a3d00a5084e1098e8f0aba413211ec05700864432109c55f2099011602283ca83f7420c29285231365078e04188b301fe23d20f0c1e103c6240c26c88fc83c7136c2738b1e83c323ec58984e116310776372852b0c8610d4069817683b7186c2a48eb11acd064629183a91876030a0c2c49d093e393a0bbc435190610c20b5c16b178e184453f416b8c1e183452e41119fb229fc3028c2881f3183c3068a4080ef1fbc2b3403988de0c8200bd0f70cd22a52005c039002e1b1c00581fd172501d6167816a801700e4189800b16fa1b4c7a0803906262e6c0058b7d00ea183407c4075862600e403b8ba700162df436980751742318c07b81770bb604420bbc07500722e842be828d1ea205dc0f1820d0223454c50140778072002c1898b7d00ea2e843698373002e38ec0bb867306b201dc5cd85d71afa445a03bc6d30072002c1898f4116f9002e363800b09aa321427280391239002e0bb8039002e0dcc1b7828d00160c4c7a881671351002e71d86c703fa119c23b867306b23d444d488971f9e044469c800b1e72449c3e487d305723e2c3a387590a1627bc0c881850a7214f42f781e103f601da0dec1df037905de1898176837b13945e941b98cde3f020bbc36f00722aba04fc6d30da2027a0b5c6c7191501d601c836f062601d455740d98f221f8c1a386531e5101d600b803906e60c4c603807506de1b441ac828d0ce63d445c9816701b23f3c5be84670ada41743f2874b1f021f340c2848318f61bd42cd8b9a82231e4c3cb87cd0e6a1d2c69c81910abe4172005c46702ce002c620855f024d036601c8313051a3d4403a8167002e2e4c1b98c070da2044406c8ba4822319cc1ac90890de103e64048b6e81b318043018b9b16de160c62a40758d8e0dbc1b980391352446c4c08973064622a2030cb030c1a2bea01cc039002e0dcc0bb80d90d360dbc369835900c20a044048d4b18c60efc71d869b0cda0e44842811122ee059c074860d18ea0774378406183720364198890f01b20dcc34d836f06d60a3427181da80731b4c06c8f41002e0dcc71d81b902ee0b8403a8359051a01840b3803880c30dcc368899b00c2119c0b54039866200e43c987cd01f2243a01cc331065e163c170866d068e449c15c890f08ce138c07c8c410fa61f343a387e513de1d640c985ef030a00e410941b981b2005c861417786d609fc06cc0d906de005c03a836b02ee2a4455284e903be3e843a387f9190105de1b788e681f3138c69c40d986de0dcc4b94075802e0dcc1b780d901f205dc03a897282ef055447684e311d101d603a815106de0364473407581f20dbc06c839d00e905ae2a48c7b0b520e9c4d1857b0d020aca06cc37318ca036407cc6d301ee318a06cc373017305ac48740a78d8e1b44321408b97ea180c5d8407586d60dcc1b7898b152203e44824061933e138c4cd40598a9a28a2028c5ff0c062aea00bc061002e01446a482bd06e60dbc36686bf00b101861b784f70501016644e8110802f0dbc1b984f7002e015628d8390802f005c02886d306de0dcc6a48f4102d1005e028801709aa0f4c2bd805506e613dc1d38d49051a160c030801709aa198478b8d49057a11ac02c40618ce60d640308ba717462e643508fc080c30bac33980f706b2181c37687270b3a17847a889a9123a056c093405586b21afc366836f06e6005c26a805109ee0f4c1d38973155e146c336807500c2160c02a8aab20f22a9c7618aac80c30d6435f86cd06de0dcc028801709aa0f4c1b584f7152201d455786a10cda25cc0b3851b10ee0e9c6a482bd155201845569117154e30e407586251ce101d66a482bd0222227414040619a920af41b9836f1796198400b84d508d61b1c36884cd0a9a152c58d405586de1afc3668373002e135402888771a920af4235869500aa01664b780e9099a22442a6854b0b7a0d5a02ac6951a920af48624051802e13541d2801706e60dbc1b5828d0a6a0144550890f09ee0cc45be405189aa1b1c17c86c706b2014448284e703fa3d42028c4670a2e19c40b3850b0fca1fac7c087cd0e8e1d6c27b80510cfe139c045800b11ce0de417080ff04fa449c17e8771090600ec197859280a33f3c48e815b1f41013e292816708ce3e3c84a402f93160ddc4c0401786e60dbc1b586d30d8e0a3427a8055057a3524088801712ee009407480eb009e38fc02883d3057a15bc2bc8e6d0a9a152c6b98d0d070e33d405c80d51ba639a47338d87056a06f401783d100c239aa027c373051a0dbc27a80551a92) (q (ReplayFast.packedGroup 6 0x10c24a40c780861242051ced510a5027e31083e3013e038c2e5409f8c42457203cca0d09ba283a035c163056a01ac3108c4905fe2c2a035c0a300f2153c035407987ca027c116806b0146058c34b82b5018e172c585867b204a155405681d3024a44241588079201e0e5c1fc412587ca1a5c2e5822d21a2156403c84b10f29031e04f82b50b7e17ca04fc06b0146027c88781e90aad027e34b83e51abe0c741f2812f09721e54283406b8146058c34b82b50d36031c280806b0c420f8c2e780850b9501ae051869b018e140415a81630d2e105c33d8125045a02141bd806b1d320ff41fa87950d4a403c80480d7072e15641cd8f5f008a027c7ce406b856a1a5c0b190fb189218f42e583df00d619ec158843480d719ec16a806b086b00ac0f58f9c824b1a5c4bc81252012208a158c01b0561049615a80a30d36031c20b812502c6140433d84350d2e1abc2d3406b80d612d41ff44358d2e19942c485bd07fa0fd43ca86a5008a403c30a80d70c861b146d08434824b0ad434b841702c6031c05185cd189218f4092831d0703162c2389109025a0ac428341258d2e1734334863d189219ec31383810896128c0928d04896b012c7ce40858b8216fc1fe8795010a18f209fcf131b56397c71b813f0ddd0ac61b78f9d008e0ac223ac381016d031e15a8163018e11d411684170bf616fc2678633096a31d417f83870da21b1c1b791090c8518ce13d86318d7e0bfa2fdcc4905fd156686886c10429133e1f2912b0cba199c3ca807888eb058c06383e50d2e357c334861f1bc5031e1bd8b0a81470ad434b8163014617ec20b80c7099e16fc3108e990ab23e6c318867b08e91566310836915321562267c0c70d2e133c7cd8318818f105c15a862f056a058c05185fb082e031c1bd85bf1d32188433d8697207e18c423ac21508ea0c6a318c397005a0fe43528988894f007425340c7856a058c05185fb082e188434b84cf018e18be89785738da60bfa063c6e5207e0c7c2b98e9b018e190a267c2b502c6028c20b869706d2189c1c084ce8c4f0c7c636902c88eb111c07880ad08ea00741cc8cfc8bf70ad42f9cc4905fe105a2f8c4470635133e18e8471826a03a47ce40a387ca13d41fe83f5099e1e540fb80450472403c23880a301ae429c27945d38cd216242c984928ba318540ee45c98dca02dc7fd863c8b27043c2e944ad8dca02bc8aa41b38632117c0d9444b8702128c011441782c62c2a154c6e51055099e2258cc483ef1b9430a82570346164a0b1c2b502c608ac05d85cf03ee099c05b850b0ba1099e2a682a883ef168c334822b0b9e0f947c1861f09d6142c036826682c70ad42e4822b0b66173c1978163155628b420b8aa3154e239c256830703ee25cc04e8aa0895b2a8c11585cf082e0cbc37285090942005429a83d5154211942568f9b000d105e0fb841711d2138455f441789b2139c475432f859e0cba0fbc6e5083202a41ea4163856a08ac2e785c90d2e19b41c683750be2058c16784a50a160e040ea916b03ee44bc5e18513082d17c603788228b9f18841f185ce8b9317c42d985c88b630dec2d845c984562a8c7d785c88be317c419889108be3430c11584dd0b9117ae2d186650cd20f9432b8e130f2a13ca0bcc0eb02f1172634b85c88b570cc44a642b58b5617642f08b9f0b5617ac15a45ef866224ba2f5c5ab0bc2288c55685b386f616ca256c67f1abe0f342568fb7090117a62a18cca8ba7041c015409d88ca02722e8c06f02c517262a1846906320c741ba811d01cd171e41b8a9a8b8b01b413445bb86ea09bc4cb45ab8b560dec54d45ab9732179c4fd85ab0b6708ac34b85b1a17a0c622d5cb990bba2e522d3caeb1775168e1158a648b3f26dc29289c48b3b1494107459b8d9e10da2cbc0eb02251656070863481b30d7c1bb8e390a76059c06c885287a713bc1e945938dca14ac2bc459186ba1db22bbc275055915b629d8fca8ac7059c28d85628ad709d44da45638de21e3c86641d383a6073c0d9831e80cf01fc033455f891232522aec16708d224a469a45518ff61c8c4da454788d613ca29ec2cd016d07160e28138830f0dcc0c341a598da069229cc227005507360e68f488a1f187422c4125824a3a8202bc05721d101e602b807883b7015c0ed41a380ae068a285c057226504ce02b81328a13015c77c450780ae25ba279c0571381059602b816489db015c61c40cf80ae033a275c0570ba1133e02b86ca8993015c57140cb80ae032a15bc057056d131e02b8c20897f015c42a44bd80ae205a25bc05712e912ae02b90128953015c6b344a780ae33c2252c05719f1128e02b90f28943015c5e0447f80ae3d8a05bc057016d00ae02b802a88fb015c78f40df8cf6037a230cfbb0029117e636831a88bb178435a83a90402192432585fb2075116e29183a9049e192432585fb1fc5080610090be830f18740c344598dfa181c7748636871f10141c7444f8c2a07d2225c05702122a1a224c0e90269111e56e8134888b1194107444388ca05ea027c35f009d110627380fb032110fe23284ae887b3bd476085b51dc910ee2918af686270c4c72a442386e6023c30e82ae849f183412743e78a4a0f9a210c60d0afa3cb202dc2411b21015e02d805704d203bc43744198a522c3a20bc6f3159510362ff86348807146c15f43e789b2) (ReplayFast.packedGroup 6 0xc1c08a83910a4e1324000841f097201fc42984810a8628ac19888d882e31b9430984f508e604bc4b6854b225903761b887ce81a700dc309840f008231146289076818b13d45314087803212b203ac10521bd010601b84bd0081018e27884b50999010601b8613056a032c0138cd1179e021c1338041059e01d415386430d8a0a2c0b88f5701d2009c20980dd00c619fc34d82cf00e214042a7909b0c2615241d390f9060a19b48bb80851bb209b40628e5d1e0639bc75c837507de06dc36e8f091dfa214c20d81e50f961bcc7e182f51541018e167863d036211442298f82808300dc3098cd10196009c043826700c600dc30980cb004e1a6c5e7854f0826103c2808071003202148bb8f031e1210746fb8041072d018e0438037179e008c34c8613019604bc18e8c75003211cc81f84bf070e40247cd861f00c602546248adf0d8a069a043c40f056a00dc5e78613010e02662a482cf00ea034c15740878d4200dc30980cb081e021c17f830306f6453c36380e906360e1c05a912c810f021c01b861301962f3c00c8099060e045434d850103de26b41c8917702fe057c4c983a7099e2a841f3861114490f9e33686d70f9a052c1f380fb11d5133e1988b4a810f00dc30980cb0d3204bc0438c75063a0bfc1bd8f9b1892018c7c14087806e184c0658019004e04bc08a869b179e103c23980f5097e021c1838099135a19b48bb8c7506ea132420f84b910a61b7a264c143086a24b225fd02118e912f61de8992872f02540578220856b00dc2078b0b0c2615241e08d4d0b52184c1cb82b489731f2c379848514a512de097803e896b075459444b18b0e08c400340d3a1ce034c64e440f94da00da010c0210bf1031630990f9059e01d41538dd9018a0992043c40f010d12b62a485a9079213b2251c33312b50e5e27680e9025a3a841188387000d0ad6330831d19a208c20fbcf7f03d5027e30a88ef03b900de0fb8037072e027a01bc1f7006e027c53785d9018f245c1988aa8813f07dc063809f006e0ad4225c5290dca0f5427d81c9216e142c16ec62d0c7907de0fb844b0b8d07de22582b5018e027c19784a303ee1a6c5ba89a1149202ac48a8b6717020d94308809c83ef07dc30a81dd09aa10045ba89a1122a2e0407d854305b9128e22582b5018e027c19784f503ee1242249c899099215ba248c66d16ea2684524891516ce139c29280fb06ca184468d448989122f5c270892a889700dc22585d9122e0cc441b8aa88913139c26c89368897176415a80c7013e0cbc01b8b771346292c307836508962e0c26c809d122d112e01b85d9056a031c04f832f14960d94307852509ea07dc48b8b6909ce03ec223c3a9029510d63018405223d10be1548615085e077220bca4906ba2cda208c8f11ffe23721f1c51d0a3e2eb21c0d0531bb50b661b180ff041d058e27484dd126d031e0b18b8b05b2058c48a80c717020e041cbd08514de2a9a1c0c53f09d226847d185e90fdd031e063853118c6043454d40c790122d9c278846b122a13a40f789a10662077c5538fff149201fc06342d982c62e2c16c816316ea42145538369184d0b660b1917302c62e2c0b1866d122a2cdc5ba83310a3a2a9c7ff8a4906ba0b6466280f708ce310418fcc79172d0b6659b8b75122a06f44d042b3876212fa0b1c163006e176448b833106f62aa20b9c37518bd058e2ec8037171a05cc0b141e98c1e44620b9c5d9006e19b448b84e902e62e0c29f833115523ffc5378a4b13460584307818282e7245c27484f1101211ac5b4833115523ffc5378a4b03de268c03f81df018f375c063809882c7176401b807d0bb200dc336891716722ddc28e81bd13460cc45548fff198a292c07b860f06ba346a04fc037013e2e542ef89fa82c305841af83651475027e2ec85e513f90216377833104e101ae31085ca806f105c0358163056a00dc042810f020e141c04f817305660f9427883f4813f05cc1f284f105b22be41cb83f4810b00dc03581630d2e0ad4042817308d613c404f41738a9e0f5405486210959021601b806b0cd20214851849109e2153a042c06b0cd2428c33280370cf20efc25b854f07ca13c47094037856a058c0358417010a07a41598697021e041c2838173201e0fe47bc803682e71a5c035841703d2043c0838507010a19e405690090d5e21b40e9844702e500de33c900f07fe0fe4244866b21f6018c01b42b38d2e043c08385070cf20ec41db848b0b260eac33584bd045a4024807803683d3105c15a808502c63a846568c69063d027e33c866b0d7a124a042c06b0cf2058c34b82b5010a0acc04f8489091e123433586bb21fa00b47bc81e90821027e0358163056a027c30a852f101a0edc21c86a505ab3de41fc409f8d2e01ac20b82b3010a13c415a809f195a0b5418fc0a71f390b5634b806b0cf210440168163221217c2159c41700d6162c2c48593056a25e42df8c491f39021603581f9010a105c0b18697056a0b540878381091611f41ff822d05660c7a1c0c6791f5219ac04f8d5685ab1a5c035841703f2021415a8679006a027c208802d0cd60e0416a847c870306bc0924085882e01ac0b18697056a162c04285d30c4e0c7c36786c50da60e0432142d5845a440a158c9630bca27120f4c3f90d4a10e2063c3bf018e0ffa0e9c67908fa333a092c3bf07fe))))) (q (q (q (ReplayFast.packedGroup 6 0x74e4c0852515f904961f4851305b2074c57082d505620f547c38124856326bc2f282b10a42147c4ae42b1935e1794158852714110b5630a82d483a70fa400082f915b6074a17cc3e900021a6c17c830f0a4a17944fa41d383a60ca40d843e994da0fa2207c32b13010f3e1e78a4283971a541f2873d181e30940e58c0109950fa616c837b02c2000433681bf0de21e3c39183e9037e2bbc5818b07146a15fc13a85f487d30cac1f3c91911a6007c48243e38656243c489891911a6357448243cf9662007c5bc431f965e007c5b541bf837e0c7a092c67b09f60f54294806b20ee18f409287ab020e1aec1fe83ff0b86122c25543c99306147c4c3406b8dca0f5480685290392428c6a480a91f62198c334806a85ab0edc4068439215e0b520e9c1d3161a149c4c241d38a4a148c4c141b183a614940d843b5936e167c5ef41db876e076c40643b3a23a0b3c28243a38d061a1458e43978c22180c54043938656245a04cc6170131073e6828c25099a072c0e783e90aa90d2633c854685b300040b642b994922e5c13a8b36856b293c1ae8b3c855f149416c426786ca2772116c35f06ba255a0f2c6e520d505e61da914a81a707ac089408b86b627aa028c051155500de1c98609011500c609780ca800300dc000803101a607941de80c902f20abc01b80d3077a0324116421988fa10da0cbc51f109e211a069c1e50062000401b82b50bba034c0cb8ff316ed065e0bc8ac481a70ad42ee80d3006e139c10c8fff06f620dc7f98161032e099a10cc1e5056a177410c8aa8856b00045bd800101a600dc01884e7045a3ffc1bd8303106e0bfc7f88f210da21b1c3698553074e012c08980e91bb2028416d903f04da3ad423381ab179e0b4468c422d8002079455640d380020864069892f0bba24aa069c21903ca034c11685dd11e212244a589371ffe0dec18188370bfe119407b88af02c216720f2c33103ca08642ee8916845b000448d421f9746180c5b642198062000401b81798d2e08ac65a83491f71034e0188001006e017431280d3045a08642ee81790572139c10f835909ea040417f8aab156e101478284d120ae0ad215cc0370062017410c85dd16ed087e01b80310002017431280d3045a08642ee817909ce13d4080821f1552099e18182ff01ee145c3688ce482f3252c47884111ffe0dec1818837050e2424457817904ea059c7324219806e0004018822d01a60174312826706b21acc17f8aab15ca2b2447a84e709ea040410c88031e0a14d426882b588260e8c6ba426780022dec28b80370062034c000822d00ba2e7c27a81010cda0ad47ff8266856b19b41688ba3149e1bc439185811ada34ac10c827506f62cf2157c5dd155108b60f280370062017415741978bfe182c54040f192a2181447040d3806e00c402e86990cda2f3c06985dd01e2087c15a822d05fe0d6436886f101963c8c097831b0d3a065a116cbcf04590ad601b803100ba034c157c5dd0662245a10fc5ff0c122f22078c3e31772148c5f040d3806e2f3c000866d01e2087c0698fff05fe0c0c16883590da203dc37a85490e720e9c2428b7a81a7000401b8bcf01a6186c2a483a703ca2b2456c821910e5099e55d8435155507960008a2281a7000401b8bcf01e200c4069805d0cda0b445118aab14662b940f286d104ce0d741b28a9d004625fa133c57b0de234ac791872304ea349c54e41e595b228cc5648bcf05a203c42a483a703ca008c54e821906ba45020f2cac903c625fc1b2814a81e303c45f2851f176103c628e8bbc81a700dc5e780010062017434c867721f216a424c82d10d761b441d382ff0cd6426c23180d30bba01f407881e5045b2b545558d53156d07961b08d19066224aa078ca4114e6354c54040d3806e19dc2d486bb0d3212641d9866b08c600c444e84a9044e2f3c84d84130da20bfc1d3800121f20b4402e862501e2130c0698e0b0432079410fc94117ca13a449742199576101455541e583ca34642f741e586c20d6c1e78023147d03c601b84990cee16a435d889d095200c41138699063901762c185a2806300dc018805d00f30ef427d81b680bb000402e807901e101765858001006e1a5c0f286bb0da2348c02e867721423e741cd8f5e83cb31ec01b4101877204040edcf7907e9074e502852712bd06c6291895c806300040188079036106de24c85490cd2166a0d8c001006203c60788a008193126406481718b0a161c2c9413f8cc219943348677007e03a409a81d1096103c62ee89fc81a716ac57240798bce177c5cf4031806e160c01883bd093100c6000803701a60f04018900f07de02bc314901a80631a6c01b800100ba140403c85830d2e19dc01885a7006e19dc06983c10b060ecc000805d00f21a6c2808031199e0ff434b822d1d3200ac0f580f10a9e04fa03ccbdb0bce0ae403c40d3a14200da02ec5830d2e0f947dc822d093212a410f8f828083160c1e481d2800300dc3098041193200040ed801901a60174656836f1015034e0208001065e2c2a000c0370c2601043728c4519a2032c0138a6d0002099c17f912d0da6114c85b8574800300dc020861301a6032c53686a10c26326437f869b02e2006483b82d3188a1b9433b912d089a04044e4809522ee00043e7835913260e9c10c869b22ee05fe51886031399000634d91770cda) (q (ReplayFast.packedGroup 6 0x37e25d860f098901d60fc8c5c808b042433d81af0452072c35780df008a2f0c18786af02de01d42309070808b06bc08482290089072e1148109035e1b94016804503b60aa40b7862103961c0429a85090561076e5e1830f1c4e00b40b786a310661e440ed83c8861f00b40b7830e83b70f3c29181da808b1b941f284f507ea0ff4022806f0c2a14ac12b81c908fd0be633d846b1a920af408384f2845306bc08483e7039d076e18f8a40839f29bc05441cb805a073a054c5290dca13ec1ea856f216e02a20d7c1af0396076c01182b083b7072c0d783e30969072e34d81af03b60da424a802309aa072c03841db892a1a6c8b98a610c1e112a0d7c1af14de38ea0e7c1bf061d06be1bd81cf021200b4336849509aa12e40ed86ed0a161c9c5838df1074e06bc087810705f2141c11441cf839e12560df8471805a0a3a0e7c46b0d2a042433d84d503b611c41b481ce83b713540ed8bc288e31354016866d0dda142c3938b07160637c41d384d0821316cc08443ff805a2bda084c10908650b2e5f18521137505667bc815909a504262d98108826b1a5c1158319063a074409a847083c308ac2d8413586d20e1a084c495026a1a6c165810907fe078400a8b0287ff05bc00a8f308213042401142cb826a067c11b802d0d36144416581e107fe131479243ff805a2c1c713869b03c21a8c419881115de15ac58142cb94aa389c016816f0d4620c479182cb07fd144609a8511079204d428885171c31144609a819f0896142c2888b06896b145c567442b896a243a165c6850d4620e437e88331022434c2bf8f2508560b2c1bb8594892b0dec09a82b10929151e2348b70892b125409a819f005a1a6c2858b070a22389c0f08af68a2300b433688f3074e3f04581450b8cda1bc43c7850586560f7a24ac135033e06ac225c66d0de620cc01683e308963742187ce2715ed04d6537837b026a0c3c62e83210cd211bc236810f045200aa187c1f90b1608a20fcc3bf0762164c23e90a2826b0c3c34b822b03f20c6418e84f103a204d40838302861f00b4187819f0956389c71d8af6861f13540fc830e845308a4143820683f31a5c1158319063a07447e991030b1607e423886d30ba507e605d90ed03f10c3e0cf84c909aa0c3c1d381af05f30be42c941af835e1252275c32b123224344828d3511a513461f2869508d60684639430f89aa134418784ab09710c3e33684eb061e3b0c59084e9120113ae336832b176e3b0c48c44d19f5200d42368592845b08b44ac836513b5133e4f0836113b90dae1b58f0c81e71b3c35d866b03d603ca266c35b1671132e2888aa8899308a413284c384d201bc16d44bf804645d2258d061154d0b665ce8aac805b0b6400084b1005a17745828ff3000200b42f084b116050f9e29483e6897324d44e8410d8a620432258c02d0962178479844b589c6228a258c2d9005a17747f9839281930ef406444ad826e40cc237901c805b00b40008b09065600b448d44ab88d613c41f3869507ca1b4c0d08f9c847311a42a1820880f713c40fc40458472031427a869507ca01ec022444b8896138c27488fa892312444dd8523136112462928527175d12261af856287472aa41b189a283af0e140f781d685f70b3c17d402d85b23ffc016439987ca13aa1c5c53b1c1101ee1cc807a819b0dcc04480cc85f7185c42542dda1fe2f3c04c42d59ffe05b2135d17104d50ade03f816719b5021e0658019056e05b203ac5170a322eaa035c681074500b616e8489005a184c79983bd010e19a403a84ec805b122433b82dd0c26398c035800105f61b94622912d016a11341c5802d05a90bee24482dd0c260bec1a5c34b056d112e47f84e71629104629d8bfc85f7122433b82dd0c26398c8ba844b000201ac84d866d08220bec21a903088972f3c244410d821a318a20fc07d0bb245ca209c615111e44b431c80b5089a0e2c01643978bb2436216ec06b072e1b9416e8613188a44b422980b51f2a0b640f6862e87d3314462242dd872e01ac1f4844b07aa42dc7c382dc87d301ac1cb842f07d241c420943e987d21764248441380d6104c000866d06f6107c2ec8f31097628dc6888b2289172ddc2738916882701ac2094397872e12241de80c905b1122603584518002107c2ec8f8c883f00041c98b0488373e546aa44138002104a1c0c615101214bc1db83811019099e133895a872f0e5c20d837b060d10761b48c0f01d63a8220dc41b135a1a6c1cb806b000219b41bd8c870c9a1044151c6f310a60a8a20dc397179e01ac000837b08272a342ec8411960a0c9455443e993460d94525439787d226b4000806b072e0f8c0b08001190e19b45838a351a5e2bba1cbc9ad02c22da41cb866d0de6214c33f90d90db50fa65e781ab000206fc0b0867f0cda1bcc42983e90bb20ffe25d86da87d300040df816100d619fc33690d90ada2e321f3c69507ca13c423581a118c50b5616a87ce87bf0f9c47c43c98a2e2bf217cc3df07e90b561b8816c80d701ac41b82d8821313d434a83e50e7a0dc47ce810902660682092caef06ba28d206dc27501b501ae16c867b07d2144c09282f905aa1b9480684fb07aa01ac0e481a303da42dc2e486bb00de0ffc1fe848b10810b561f4851305f20b545db430f879214842938b1085f30fa400082b183a60cac4548525121d) (ReplayFast.packedGroup 6 0x14fc28142578dca31ac0e483a083171ad40c5851b1355093e2948ca10dca40341fa81c91f6108a628c851b1331089628b895e8447146c4cd41f7876e134a052c0a515ed078e34184dd15ed077621584e909ce2dca045c08b13c1074e2258a8a82fb19b40be8af6839f0b2c28e8525138d06fe41a84948317180c7234187a2222ab20b8d0e51549026687f809882db09d4599409f88ce151a00fcd3f013e23e404f801f09ce2bf400f84e909c2027c0b68aff03162c020b6c01f09d2138404f802d15fe2c0458183d310120e9c1c78afa824b14d412b409f824a0cac04f82d511a6243c45483c90c0a14940b6837b0a15049641b816c8207181430188d4813f027c064816c813f0cac16a802d122a06fc092809f07a60e9c6f887fb06520c94791878f0e4622ec47383df008a0da46938916813f049416a832b11a605b404f8a6f020622a448b851b02da0a540e78432824b0b5419588d3003e00b4336891309ba2444404890d0a3e0b944738a6f07921bb4397837b09d5007e09288f9024a007c19989e6824b007c04f40b998ca02e2086c10b020a13b206ec14f098e002204fc329199101ae21491670416289200fc01f160e007c016809f00d6037451c810d02da011418f8187160a05c434081d315ed037604f80dd00d60434092801f005a05b40228186831714a47a041878cda260418f8afb160a45144198eaa824b184c0ee82a902f23f5a086c01f00d6027c0b68045146a2c0c4c0831f160a146c111406b805a007c0fb816d008a01ac005810d0c362c1458490930bfe090c41c826f0dfa3594153410d803e07dc0b6804500d600b419c800b16062c14584857f0d02424c63388331072116440886fd0c3a097457d40dd813e007c01682d502da011451a8b0113020c7c58286050a42062a04fc01f00d600b40b68045021a027c06e8dd110661f2c0928a3516122c141ce8aee81bb027c00f8237005a0a346e8883910621bf4791887f1106037458441259416107457e409f821a14b40b6837100d600b4372809f044a13d46b5409f803e01ac0b6810d013e1b945058afd008a2c143408b03005a08042098afa813f05b40868125003e005404f8b02824b1b94296867b1f760ff4167861708460e1431f410d82da011400f802d021a093c0c38023147204945808afd160a1a040724187849e043400f816d008a00b41148b09160a1a0412181e304de061a127c16d049e184c1a5424f803e07dc0118125021a05b40228a3516022bf45828b030a3a088a0fbc16d008a0eca0f1cb0115fa2c0c1278afa821b05b4086806a81bb17fc0f38f25090221f431a401f803e295204fc61319a20372043c1f70225007e04382d50d0a027c00f83e311360ac41ff408780d6027c1c9816d05aa12fc0168685003e0f8c0438af6813f0e4c0b68045076630d4332857b003e1a1401684bd03c61ac40d590710d4628f404f41e3803e05b41c98993074e01141d98685097a0f8c01686a315ee20cc30287cb1486234c7fc896a8107078c041892e810f144c7a0401f805a1a1404386a310623c8c41988110f961e441c9816d008a0dc4537822905220f3c20e801f0bfe145c57b401f949e007c59e43cf879e2ddc6928d26852300b434286a310661f2c3c882910a0a107675080f71a710a465218b7b16ee079c1488242875f290c5bd8b7702762cc2043c3930c26021a1cec27504850e4e798839d05aa0e4c01683ae88071b9420d84f5113207240f643af8c0211dc19582b107920a3a1cecf3105aa1a1400a832b11a62414002857686bb29041ae8b2e872738640b68fff0d0a01ac01681bf06563cc453784d107920e4c02f83d287270ebc489406b80d62c1c0358a548453186c1a540dd883a032a04fc61501ba027a0bdc6130aa501ae713806b005a1a8c41987cb1c4e05b4081817b15fa23e457f839d106e13420bdc66d07260cac2c0890f122211940bd837b1209037633d80dc80d7110c035802d0d4620cc114816d01922c1c0b68a6f09a219b4581860106f6100c57744d398ba1b1c4c68a8f083108a6221806b005a1a8c41a88330cda05b419583931232160411480c91e6108a653788a90ffa18046f883a706f608a448286d702f614842318c5d1225134620788a8897f0b440b8ca9502e22d7225ad0ad1715126625f830688b7138c22d41ff8bfe07fa1ebc60707ad05e62c28178868319b41a044958cde1b5a08fc515023d029632280a48247145409140e58a3a0392230c519198108ee11d87e883ff177c0ff42938a460a4a19cc3390c0e17fc591444b86c228d2221c04502d90d0e1288601215a0d0a20bc04708710ff637289ce808b01141ac82fe87cf290c1ae8b3087c70cac1e4c8a906ca234a18fc98106ca28d2187caef06be2602114c8a906be24120edcb8f16f232bc5c24103808a0d640168fff06f60584114810303b60c3a081c69704563e7418c831d02062ed2187c1610d6a389c35188330f960c3c20b858309320e9c537831f06ba2cc47e18b32863f290c7e18a44861f389c3518833024a058435a83590afe29bc18f835d16620c3c599431f8cda290c522844314750c3e23288a0845329341ae8b3a83f329341b289a483b71a6c0ed8a6f0155076e0ed835f203e138445441db920a138459941cb9226147448741af8736042602583ca808b3ffc7f985b30089))) (q (ReplayFast.packedGroup 6 0x112c81940d985fe1b1c7c8808106d20e141b783710da61b441ac8ae10956007c49981bf08fe03642aa83b717d21bcc4298508837f41dc27d825681b30c0c17f86c70da60da41b7808109562b847c883710da2043c8a880912172031681983248103020417f83710da61b1c06c80c5037e07240a38302839301bc2a341bf818a0bfc36386d306e2020406c806f0eea0da41c2836f09f60edc1de834b003e18944998d431de236940ae8ce30595031617f86c70da60dc404080d900de0dbc1b48775003e24cc1c2826904da3cd416d8f4b199a15d406284c7211a055a037c06f07e6034206cc08105fe036418181998d8e3d3427e8f9106e2051c1ae40d985fe0da41c2836f06e20d6406c8199003e18944eb89331a860e820ccc0d905fe0dc40f7808106d20e141b78359076e0ef41a58191003e189420e84bf1d0d06461cb8933000a2edc25d81bf065637442748b0081b30bfc3688c7b01b20bfc1b8801f00220da41b789d7070a02040c881ef06b20d0420984d30d2a0f9439e83030096044c09981a101d20fcc0ab419186d210ca06cc08105fe0da41c2836f06e20d641db83bd09560d2c00f893317d211fc269402f805e1b541bb809d0009020617f836f0da2154c0cf836901021b1c7a684fd09aa0dc43ba81ef1f2207f41c286d306b20c0c07b814720660a242a390af087226b40c8847f0de6214c20780d8829305240a881451bf5052670381411c81020617f86d10aa60da41c2836f06e21b4c1ac80810332007c312819f1266350c0a490af03ea07240fd851105cd072600f8933070a13ec6a584ad09a20e720a4c30305fe0da400f8933033218943688553070a0dbc1b886d30292051c1448263098a131c11f815681a30724068419986060bfc1b4801f12660dbc3688553033e02041b886d306b206641a082a7215e01b47a981f5022607ec07684d309ea188a153c01f12660e1454b826904da3cd41e78f4b05b61ffc0ab8562833313ec153408185fe1b442a98369070a0dbc1b886d306b2020400f8625033e24cc6a183a11a960c0c1b4801f12660e141b78371020e04dc0f78e591d0e05140cc85568743007c499801107ce1bcc68783a08293352c0a4894f0d0e155a0a6c15b029a3902244c1ef00e20f8e1f18d210765110e244800481030c0c17f86d10aa60dbc1b883690da60d6400f819f12660204153834100221bcc429855900da3d4c08980ed0c4613aa153c4c90431020617f8369003e24cc1b786d10aa6067c1c283710da60d6422183410022142c37988530ab242bc7a981ef0826051c21c841105122dbc04082a7075215722acc01f12660fe41f2850888870bfc1b4801f12660dbc3688553033e0e141b886d306b213c4819847f088642bc21c8be90ab1110e221856104d90866087821882a7190401541499b4a05240a990331c41158e66684c68ac321e421c44b38b1a12ca1f3cbf707ce2fcc6888a68829339640a48da48abb3b3c75382971bd5156649984d28aaf254c48589490aee238a1d0cb59150630b460c8d5d16550ac65fb82b1168d0d761f98546856b0e8476985571a8e23520c8c34b09761b5486c83770afa11140c885d705690646222819106b9155e6f78eeb084a3b7a285cb57164e29fc5f7850b182915563588fd905cd0dde57f837716650a9e5f38bf908ae2eca049c093054d0b9e00f893305cd152e28b851b137d088e28b82228a23007c33789330de23c8c67d85108a8f08d41344511803e2e82284c5d503321b72173cb57164e30a417385088a173574614450996ae342c53f45058ac23a12279c4d513522df404e8b8889d7066436d44d3833234a2268c6251de2053472c44c792a6242c65d88e2898b3d2c13643938dde41d430784b5072624ea06cc00501b2131447b40d9800a0e140f7854f0dde03647418ed104ea0942262c6ef1ecd11fe0f7847e881f153c207436591ae236c65288d883af0d944d4404f80220d040eb8535009e183c83a44bf876612560ef8b928827007c0088412891324cc36a84e702c200bc26284bb12660e5c36a860f0a4a120607d80a488ff19bc25a8cd488970f941fc4263815a098a03ac47d00e90e5e25d83971265110e1c281ef003e10744998156864b153c0f78385003e2f0c20e89330baa0e8469e8edd1d5216641924433803e24ca215c42b1ca605246d1442b829a05746c04429803e0e7220ec01f17d2104e485890305ce104a095c38503de04dc40c812b12663abc5c94413803e0014471890b1292254c3378d0a882339440a28e7e881f0e8404d8e55028a3a0a0abc40f02ae05146c0440f9c8205246c443ff8cde21ea1f1cd2111510f7e29d8912879f02b416d43b3881e26a2131c2db04c50e8672b81451d090e764a988b51272242c4a489230aba238a19cc467041d013e0278bee837b23844b88a3f14ce06f453b409b8672026a0d6c68703590e4e1c5873686d7253c5f984e518310d2e1a5860b0c12181c52b434b869629f43088bc4869718343078a5a867314ec20885d71c110ca64ec8bf916be25540de8c1e81b3233c45288d101b2236a192c9d316ae1224593413f8b0604fa12cc47f0ae102f605e90008473254430588de804f0d7c11c401d804e0074089424784b2094c1238e9485ab0dac78a42cb916a240c833890a856309d4534404f93a62d5c0278b268523) (q (ReplayFast.packedGroup 6 0x1b1c35f827b047a008427a856f0a9a3ec41fb406f860600bc00382ff0da233442a980cb025e03b463a83ed1f363e0a01dc007007615cc6a5403b89e200bc2358199021e041c1d8803a808b0ef40db4007805e001c009d11b0d8e0bfa003c01b000e07ec7ff8d0702c20bfc0378b9b068201140d785d50de61bd442987392276004a022c01b1ffe001c022806f805e0bfc36986c70da2001c00d8fff060603dc0658553004a03a48a78283063640241c380b50c5a312404082db00de09b203ac5290321001e181801b1ffe341c88080f705fe001c0d78020800f00bc181810f00363ffc0988091000e01d2098c2ff0da2041c065404582c207ec02240f98d8e446a06cc66f0f7502be5b7829316f9004e6048bf3179a004c60c40818a0201c468385a102c20ca419c808105623472048c5a100cd01161a08045174d02065fd83390de22fdc5d98bf30e4642ca010c1ef17d204ac010407d8bae2e82033cba7173603645d0402180422942022cb9b01022df2010c9a916de037c033401b9ffe011400d8bcf0041017e21c8047012210c40578b428043006c17f86d10042154a027c66d15ee1a8c2488517106a062a010c01b003e0c0c025883722020bfc36986c70da20dec000869b0042051c089828901d2453c18d9009070e02d4316912d05b609b4001806f07e6298416a81bc80430ef400dc04506f6053401081bf003500ee34c81310055006e41b803b029a008401780010d32185433d841b0036017c33d81c88037006c1dd806d009e0fe413c807c80bf05dc34c809108720c0c0a38133022603a40ac403b829a00840df816f029a008430a803b0dca3114217912d111e11344e4403b8042053401780010d361404027867f083620dc0f7803b06863a4201dc16101220a3c28981cf076a017c85c4021805e008453780f908d605345e1816103ae058c26a81990d320a1c00081fd03ea144c6a5803b0263089c18e831902620e1a0fac66d0dda1c9c0fa41fd83de12d415c8e7683eb1a64000867b05fe11ac35f86d30cd6352c0f5c57b1879075e294840282c729bc00081ef09e23a4425a82510cfe0a3c63385131af903e60a6802114de02a4017802103ae135453781630972058400082ff0da607ac3318437074e03e20f5c02f05fe1afc0108303020e075c5dd84d5005e089c18182ff0da606ea0ebc02f004229bc0b08001178608a414741c98d7a1b4c0438f9c835f1b9436886d303ad01f61ee84b280432f0c0178001029a19ec18182ff106e0d6435f86d300421a642d881af042e021c021866d080626b414786f109aa01f48b9872107f60f341644021805e0bfc36986c70da20d6441b8bc3000205340eb867f004207220ebcc45225a42dc229912e831b051c043801d003216340c641c9935a2bda0dfca6f070103e633680f9045234c20ccca711f390536017837b029a001e113800704c905360a684d503320c0c17f86d3007608620ddc107021e19ec015839b04310666022837b106e06620d0c6fb100e2a120ccc02f029a05bc34c84d50cf60c0c17f8147003a1b1c35f86d30b1a19ac0ee856f09820662003c3cf050e0e1c003820681db0064076812f02ca06667cd8c74829b0dec017814d14de0584000819f03320a3c71d81f705fd06660b080010452067c147419188322d94068414d906e01140cf837b005e058411180010cda1bcc4198eab0dae1f340a641818afa16e20bdc3af16f1058e0b18b8c829b2ddc48b8181134504ae0eb8a5081bf247424a89a881b32e9414a8a50818b053c1d383d68167309485581d106a102065d08b6f07524522027c3bb22f100ee1d88592805f0c0c06c808105fe0da41c2836f06e21b4c36386d1005e012c0cc9151012200ec25e8c3519a2165c089801f06ba151c074893307de01bc448848880770bfc1b8802f00960dbc36380810da24544048819901b20da41c286d306b200ec00e81470b2e044c1e5835d0a8e03a4076906b07de01bc0bb8c49050607bc22181bb07c601c453081a10cfa02cc20f804e8167351c769403b85fe0dc4017804b06de1b1c04086d122a202440cc80d906d20e143698359020e123c1db81bf03de00ec23f80b3018a11440b58be905960ecc0a684951d010316228812a81673a146f78eef1dd6056c2b2891f115500ee06f8190805f0bfc040836906de0dc436986d106b2264c059802f0eea41dc12b8879039100be17f83710166051c00e8081132603dc06c8369070a0dbc36986bf06b219ec0f78547215e01b47a981130b1a0a240f5867d018a30743b284d507e242e411a89ad005e11fc15a803b07260d92062c01f068215541d0403b88fe26b40f78411007603e4694403b83de12d473d8dd51cea39f42da803a805f037c01740b385fe02041b886d30da206fc17f8081132603641b7837106d21b4c6a583810166031206cc303010205ec17f83710da61b4483b8257188a0da41b780d90d8e3e4435f83590cf621e47f981c900de012c134811301da08520e4c01f0682155427a90b909e610a20bdc30302f60bfc36380d901020dbc1b886d30da2012c00e8ff322a20f2c0bb882b0c4210520bdc30301b20bfc3638f91010205ec1b7837106d21b4c1ac8413039242bc0368f53022642e40768341003e1554008850b01ee2dbc192862309aa111c5be41c9803e24cc0f7838502ae) (ReplayFast.packedGroup 6 0x50c306866d0de21c8c379881d051e1354028857f03720e9c12e824f04f9050e00f860d20e2000433686d70ec61bfc7e280508187183433686d70ec60004147816f0dfe02d40618143018d0596429881d02ea2ba20b1c57d0ec61dbc8488cb082ab056c0aa819482c308447e841138752044a058c21101620ffc1d38651162e0c820acc4e7051d050e2bd85a2821b162c10e4103874a0eb2031c46b00c503fe3048fcc813b136c04e40f386be0822076c6890489032629a8212818311a4230402d805a43fc016804f803e00bc34d86e3009329b486a822b098500b60168049009e2fc2028c9cd1555013e1de802d809e3acc016804f003e00bc34d866d190e1bfc8bb80c71326139c29185490da201448ba86ed0e5e030455588cd155a04ec47240c19446241448c813b11a50146064816e805b013c017869b0dfe45dc4c980ed1d6600bc0638681005a148c2a486d100a245d457b40518d46014457b404f803e00bc34d804f0c36030426a86e30782032c87c8eb10cd205bc0978e1302ca31d41f083ef03aa14f413640c1874e00bc01686ff018e1a0435188330f963f82027c02f01fe19b4643804f22ea0f0437f869b22ee148c3798853003e1b8c26a804902de1a640ac82870da2169406080f281ff013c024801f005e1a6c1b680ab01931a6c0639177190e1a6456b8375019227942028bea81931bfc291869f0cda34a2027c0c9074e00bc01680ff22ea013a07fc0c9005e321c1d38049005a0db46e88051009d03260178c87009219dc3098e6322ea032484d81dd08e103263098049005e00b434d852d0dca311437f91770a4644b42298c53051d013e34d86ff22ee013c2918112813314b45df8f7480b315c46ba83e1094101464188f23106620444f28d27099501260288049005e1a6c1c891770a4e1b8c016867f00ce03b404c8c86809f1a6c8bb804f0c12288a028c02f00b203b4028867f20e200b40b780678d4620cc41888111e4603fc1474059805e016404c8051005a019c081405180b2002c028861b1d660f04064809280a300b4017801f00b21a6c086805109aa2c2c005861b019643e4425812f1c260b346ef83e108e903b610f86090bfe2daa028d07102860a3c02880ed1445050e83e83a3030e090c2dd8f24822719b43798833212e1a8a086c0990dc5040e086810281ff0d64359907d1162349c1d1405980b21a6c055802f0d3645dc37f8391060e00b40bf852515ee0294340814280b300bc016830700b21bfc34d83910a4a45dc08a866d0226139c312816101fe38f20b0caab086a23c20acc0cb0b52334400c8473025e05940b98dd8822700bc016830700b20b4437f869b072214941474059805e0c1c016869b00b226b48bb81dd02250166309802f060e007c016869b0dca1b8c8bb8223186a4544334811309aa01640f68258822719fc0bf8af6820741c4081410d95da1364578410395da2bc441d8fc281e719dc07984a881e319a408690de81db014419880ec807f19a4332803e81db17fc304892081933ac414540c1844e3a22048cabf0f8e2b02043cfe11681013e0278a330c222aea033c3a71325013e304860b144d012626a8044805f3ffc41b8ff306f600bc4c98177010d00be033808701921a6c01683c10772012401784d502ee184c6a68289009e0c0c0768112809f001c060807107d2000a017c3b9074e0584064802d0cfe374441987cb005e013a043c37b02c2001c064802d0122264c0ac808701e219b4376872f0206139c4fa4103918e22dc46288c9027622e2078c0f109ce3492048c067000e032401683c10772012433f816309aa040c18181470226165c07683ab0121040e0818a5282c719fc0b080070362058c57b415982c2001c6e8883302b227d40c5cefb12b505de1998919122e07fc48d4163800e0562081c4e7020503c607885ff047103e607c8a0282b3277430289fe82a71a0c0f841038206231a0a6c9f513f622ec4f9844112b504d646984e1148904ce5b08ba4826333a414c40f981f22e9a093c5511e7d019e1a98066821f082c5b040f985822942068c345174d02d61d48420812300b4116804f1f6a024427084d9117902464b08a19140e0adc4f640878a360892037c7ab0af1019e0038ce6805f3f84529401b87ee3db40684007805e006c003869503c100ee08783488037001c09a802e801b26a41af8b3e800f006c003869107d6006c27c8007906e00bc01d800700361a4c414867b22361ae40c6400780361a4c003867b020e043c5dd822722360fac35c848f001900ee00d802f01f23e7200dc37b106e001c033861500de006c01d802f0d32001c33d830305fe1afc369808680370c0c07b806f00ce3ffc0b0801b05fe00ec1a08111035e004403886d70de21f347c58091024e0ce405a406f9ffe04c4033c30300de00bc0338699000e19ec17f86d10d7e1b4c01d8087810e012c20b406f80de019e099803b00363ffc033413385fe006c3128fff13ae058400381f7180e153c2ea8d7115a22ea2033c54b00cd04c61c08006824f26fc4e18caf139502d65ee8f3d17cd02465a38b4d195e2d42006c1530019020628d812680df2024003403b979e001a010d021207e069a003c83706f600bc003802109f23dea010c02f000e1a6401d8303028e01bc00e858d021215cc00d8fff02d6440407b867b05fe)))) (q (q (ReplayFast.packedGroup 6 0x15617f86c700e900ce00a8007006a0004013801d006620cc6e88055066613a44fc405591a6244c45d83c91232148408740338cde00cc19989dd03d227e2019c66f11a607a44894027906e005601a8001002a0c1c013803300ce1bfc150860f051e139c04688e680671a6c1c885270a4a45dc40486fe804f1a6c00a8391006a0c1c01380010542183c01980550dfe02ac04488e7013a2a8a02ac0350542183c18380010cde015436b8f810ec602c40474055806a0a843078307000202e4551868315ed00ce34d8055002b00d4000866f0542183c01986ff010a005427388e706c2084436b83ff1ed63e04328847b05f9005604280350542183c000828f002a45d2019c033004e000434d83d3074e20248bb838f00a100ce01a82a100021a6c04280330dfe02ac05c88e7154630bc23288330f9634dc0a0819b02a500ce04280350542183c013869b0dc60004337803309aa00e41d383bf019e009434b80c71a620d84047c8e709c22a8a019c0350542000405c88e7154630bc419859115220db40194085810a145c37f4085804e1a6c3718039076e14648bb4027806a000434d8109010a009c18383910a420a8430780670dfe0774044848111cd02361728050804f000401381dd014a0422013c0350542021404780c3004e0d8404640c38212000405240b98c1e0d840b040a58a761c02047c08502121a6c28f880922ed02360008d6f074e06e40284085806a00040b38dd110660a8404284990ed9021628a810880d7145c0aa404d800e00d400086a3106601ac111804c80d727d4133818a809b0134337820b06f628ec15f896a80b3163c035404da1a607e47e840359ffe1a6c3718035009a0164036c4f50bd50166063804d006a126c34d86e300020cbc13e860700b21bfc036861d0a56050c27380850722023c8948050810b181c052406d818e0164026869b0dc60cbc061803480b3013434d86e3065e09f4303803509ea00041e9846b10120e9c44087fb1e46006c89d853500b1013601a869b0dc60134032c22b0b463bdc09785c50a0d01360848001018e013437f84e31d5620e43968681006a1a640008f25100e0602026c0350d361b8c278880900da019402682cf019e089c132406d806a019e404801a806b1a6c37180670d2e0094115808500020cbc13e80350dfe05bc03683730a5a02e48bb808d011e03748a68c6d01d206a205cc6070a46044a036c03502de1bfc042869b0dc60cbc13e860700020e44292828f0d360e44000835f01c20142033c67f010a1a6c3718001065e09f430380350dfe05bc05c83910a4a019a01ac0850d361b8c01a808509f614a434d86e3000201340678227004a01b40284035806a006a042c0010212059c042869b0dc608ac0b9827d0c0e03cc28086ff1ad235ac22d917702e21b9c6bd417182121bfc28e81670d3614040f78391022a05c47488e35031e078a0b9c69b0dc60b3c13240f38d361b8c04281050036059c00080f2820b432c34b802504560dcc298804d0056453408281a482e307bc2f68e90810b031c00081671d5620c4791867f010a1b620b3ce17021103ce33c861d0d361b9c29785f7116203ca046c08d07760baa085c141087d03ce3378dd1018a38ec87040c58b1e181c19a40c38d32001c000869b0dfe09f406391770a460ea42be8c3f0186139c47382f5034102e634d867f0dfe09f4063816f04021a8c8bb88330ffa0312052c8e70d0215f4292836307a20ffc178817c811302e41b180a480cb001c000869b04fa031c8bb86810212115c03284d50d4620e437e840d00a101960268531000e0004067822700a201b403280f3004901b63318661086e081c1d3826f04ed0136044806d077e042c0264025804a089c5dd40cf8566033a01ccc5d0642198c333866908de11b40858539220500d627d8007076e3ea401a803905d503ae04783730a6632e407581a682ab14545b9411388ba044a0a1cdd110721bf439688330ffa19fc2be8cb111022ba44d385b90b6e0b0c82c82c681d703ac6ac40f3874e35ba05ec35b0de5020635b875b0e8e1bcc429816701e602041a38545032607041bc80bc826b090454240e19ba220e437e88331022181c33f90d303ce26d431a824d01c1007e658839f0ff5006e016801b003e001c060c9fb0666245200fc02d1536006e00d8359003e0bfc13f401f80360d6417f801b003e01fc83e857f016b150c060407f95460d8c4ce401f80360c1c1ac869b003e05c483e86e305f6354c0c3401f803622c4183801f000241f4202807f216219e429483d307fa0e9c649818680ff0ea41c7401b803601fc00385fc80ff2bcc00dc01b176e006c306801f000201fc00382ff0d7e1b4c147860d0cda1b5c3b184d50002077409a8f19066602d4489413588d63a3421b857b045d04268618aa4816b078c488407f8036183400f8001051e009c198866d0cfe0f7c5d4402791ce13a4552401b8286001c00d8527003b128c454401b803e0004306814305fe1afc00d866d0dae1d8c00e86b70e8e0a3c1b7837b000e04d403f83331222241401388a880ff256c45d807f02a900761e981eb1d19006e838860d003e0004147814306060bfc36986c7000e00b400e8109003602d20a6c3a90905006e26a869b01560f9400d40b5803e0004016866d091615f405a86f90299050e114801f0002) (q (ReplayFast.packedGroup 6 0x266196890c810b021428e800b09fa27d4550832d03950196032895a8117181c045408580263ffc5b186930016163c08d806707060214550866f07d62ffc26a8aa308ca1a2429f88e7011a023e0478151028a3584657408f88ca15a465987f30282304a046c7e102a21112045c5e30d0e058c40f8637049a04d2042c085065a0834005869302360df40338bff12221a2429f82a51231021600580670d26046c2c7838313ea2ffc4fb88bb01fa44dc652808b06ea06ca03fc2f50109016648b832d1551004e02c8b630d26046c009807e810320dc026830280ff002c03382d706fa01fc03685e305823a8a03fc4cf13ba22ec4f089f50c1e0462036d1391449019e4fc8aa5065a244a032c8a9065a25ca02cc6930016016402dd15f05fd01360a38033846241ec5dd401f848e016c6c6400b800e0054005801f193e42041978015000e002c00f8c9f081642040268b3f174a0b3c5c98065174214ec0194065993e019a019c57f2276214c40889b504de0d54155815f0a1a45da00fc00b000e0054019840b174a019400f822b229a0e340e8837500da2e246368689101e09bc1564065802a00cc0058ba500ca019e115914d00ce001c1c683750456453408e8b932102102c5c48105180a2df2032c015000e007e0268b3f1742019400f82f5155d01361ad8aae80671dd40038033155a002c0198b9105ee2d8c5ff8b7b196e2e1a00fc6b306b2007c65f81268067002c040804d006601fc1c6837506760a340038237002a0c144738337154a1e241b381df16c62ffc5508cab154501fe0038aab009a1a4c88d8bff0d8606cc1ba8aa906b2175c67d845910ad00ce0058359011a08ac88d914d071a1b140e8803321ca2ffc22481a480670e341ba822b229a047488d86c50b5a13541ac800716c62ffc019853b013e039c03f408d85ea1a4c0468375011e06845c6408f85ee0bd43498b6317fe06845bb8ca5170502363498bff036501360038e2905b222c41ac808f06ea402404c8aab0146023488d86c516c62ffc02680331f36073413881f300a9028e1ac85d719f6215c88d86c308b10266003835b05ee2cd45b18bff003a3294599408f800e0b641468237071a189404c8aab154a02342eb8b6317fe3bd400e808f024e0cfc548409985ea0d6c2668887110a021459a408f800e0b6404686870bae15f435980150cde023c77a81ad0c56114c7cb85051de5023e11d8a9115460cf484e408d800e2aa2042c6b30bae32c437d8a850ff61ff415d8f23103a44ec31a86370a823e62040c00b000e1262026c22b000e013408b826880ab01540a8823280ab37fc0a28e0c804b153c2ea8f108017002c5ff800b0eea002c64f80070b1e2d8c7bd84d500d6015418a802480ab19bc062808116fe01545b940818dea1ce437988530a76335c42381511a762dc203acb7f16e644dc552403996f203f40ed403398da001c0d2804d1d362b1a012c66f121e246448888e70afe1a24019400b80ea0054003803916fa0094337800b174a18040408ba10a2e13d40424089878a0532042c687086a2ea409291768103009403680748017001c00a8ba50102145c005408189ea168c05d83e50cd243b46ba4075802a2e2401c8b7d174a180433780558d12150c55c4039804a001c00a858f0cf200e434c84ef1a920f4c5d280550dca020403a8b3f0d5e21b41cd858d040a05a41b6809880eb001c00a857f08d614a41978a5100ea036a040c2bd1a9208ac026839880ab009401c83d3074e00545d380551742019434383d70ff63c8c3908cfb03020dd4124405580aa00e203ec6e507aa068c8064039807200545c48ba50c021a243378543175100e601c802480eb1ac413a85f510262abc170842c8073001c28d8519072245dc1db8038804b00540128075001e2e845c9866f0d0e2e94300853b175101ee337860705c5002e300866f0de6207437887230dda2e845d3806507a20a5407f8a5122ee002c287407580f600540038025174201d4337880922ee10d45d2407b802a001c5c4802500f601d45c98ad10a7e01f43069177101a0edc200905307ea11a478d84d5023e1f943b584af028a247203ec01517262e2429f866f175101ee00a8007004a2e4c3378ba70c0e019403d8ab3101245dc22b8d3280f700540128ba70c0e2e4c3378ab317120b8c5d04075802a2aca032c07d174d0096032802480cf04bc2e2839880ab02ec876807a804b1a5c115802506320dd400a800f174a18043378066804b00540128ba50c021a5c115866f0de23c8c18c837500a9019e3788f2300ab2e2485d8b92804b432c34b80250a26015423e802b009a10241db85a080ab08ac34b8019177501360748c22806b028c423403388ca1cac2224027a0de0f5a00ecbed1541005601a8001002a001c013801d009a0ccc4ee82670c1e00cc4fa852502b100ce01a8015000e009c026833304ce0074019800100aa0f4c1d3806713fd015601a8015000e013419989dd0c1e009c133801d0cfe00044fb84e100e9013600a8007004e0074019855b0cfe00d4000866f11a6219443088bb0792183c105804d00aa0bfc48783690a4a24141478f6b07fe11ec23c8651010101561e983a70a363daa026c03511a6183c003801d0cfe1a6c02a80ab009901561e4808509aa0152042c8d30c1e19fc00080758a362bda033c51b0371) (ReplayFast.packedGroup 6 0x3e0078045021100c60da8053006200f43544045801e000402e80450c2601bc34c8a6d019604bc63a831d06ea085c06380510f3a06d2022c06f00ba011400785130a3a3d0437f4045801e19fc02e8001009e012c24c828f01ca13540228b7b00c62dda037c00f00de000414f8aa280df003c198806f1221018e336806280df1374000853f0e01018e14786f302c90176007803980062a6a007c00f00322e4a018c13b00a609cc1bf400f801e1a64018801900de184c53680cb025e31d41ba803900c62d3a01cd08114a22e845d280891a21003e00c8aaf0062006403790810c2619cc5c48a510d1214fc01c8ca317422e9430288031752065c200800f101a45da01ccb890ce60ee41de917700e22df4007861105e500c60188019155d00c601c801900be017401840898a263d040074031803200e402f89d70ce642045d38a5117422e940448b3f15661bcc3768d1110a61cbc1ba8d2718ea1b4401840898b020d84305867304ea1454695403980322abc339806f0032420433b8b89174e294430580391742021634b822b0b0632d404b85a68073065c17191770a42003c1dc80390721020e3098cd1078e05e4015407588ce275479d83a7049501be00c805f80062e6a01dc3c3007303c48a540238a7e007e2b38ca722750066349800300320c4420386c318f6000c00c831117fe1a4c20386b90d86126436386c507d613541d68c9f06fa00ec3058067003e19d401c80ca804302144fa401997fe327c00f805f0d26446c36386c50d86032c00c802300da0c6c8048021179e0252036c6c70d8a06940968448807301ac01c404b9136291a01cc04b03b23c9c335857b0046012c01c827100da19c432390e3157e0514281406d95562ea46958687145d00e633986ed0e5e1bd439c806d02f600e40468d2b02da2912036c91705c62442025c04b04e2335c2b486710fde2ddc7918090809719cc025405f993e000c258819f00be2ffc0018b81071a0e2c756868906ea41d43398aa680bf2ffc0018c9f1716067c2588b6300163ab45c082e31729007e5ff801f17220c1c5b181ab00be01d4489405f8c1617fc53a403b80da277200fcbff003e0c1c0f7806f0076045402f808311360942041c54f0a76383202fc9690c16020a01dd11b0d8a1b0c01d82d10786017c5ae406f9ef613543498b63035601bc2f6904b072a1a2437a90750e8a0dd418d811d013e12ba037c11503de012c33886470ce6438c63f8abf02820a42025c53b19ad00ee7bd911b0d8620840068496803f0c1c001819f1716007c5ff80030b5a13545c58515096a07bc2a7838b19c2335a00fc19f060e2ffc00184b503de2d8c00f402588be0d4200fc003115a0ed408a800b1ef61354707809b19ad00563128e10802719c43398ab0802304fc24b400d8d2619d4243866a801719c43398ac28007029441b80a51ffe00540058013014a0044006801f004a0bfc52886d30da20d641818003008e012c5018439174a082c0574003801a0294008801f004a0bfc1b482870005009631882f8803f029441b80a51ffe003400f80150026002c052812b0b1e04440128a5104160bfc1b482870da61b4418180f70006011c0258b7d174a152c569843901122dba012c8cb0076259a001c0a50606002c17f83690d7e00540098a510d2e19ec8b780d301d237640508c69201e3ef45018d7904be000a00fc0a505fe003405286bf06d20a1c33d8303021a129c2c9400d814a20dc052800d004a3ffc00a800b0026029417f83690d32007c5014025814a3ffc05282ff002a002c00980a50022003452884ef1a9214a434c86c70d7e0da40378e8d03760a1c1018319014231a47de82ef1af231dc0ae88ca803f0054005801314a2082c0528303028e08c40558319008631a400f400d814a20dc00880130016005404e8025014a3ffc05282ff002a002c00980a5016229441b48a03041602a40a382310156012c023844f001902a605480b181f20b5c05c40ab802a002c0098a51041602948b780e9062e4024634900f003d027618180a4801b2e9400681fb16c100ee50d809d142500460528fff0021009650185db1741004600a800b0026294401280b1014a19bc2c782ff06f60c0c41b83590d7e02ec34c80a71e6a02ac01d811100221adc3aa80c3018a096c59f829d174903160f7916913e2288413a8e728187095450140ab8016029400980b1002a0bfc41b80bb0d32029c36986bf06b20c0c05581470461029e1bd82ff063231a405340ab80160094009858f002a3a344048d4b0af62fa40b583a71406095406c4025814a20dc009801502560094052800b05fe0c0c35f80ab007600445018a51041604ca055c0a5060603dc00980150256002c061801114062944307820b07fe193c2be80aa8187004c00a80a505fe1afc09580250016163c746857b0222280c528820b180e0ffa012c013014a00540128013002a02ee095866f14a2183c48e8b931712037c60384df0fc102c605288370026002c00a80d1014a3ffc058403b820e00ea058c00b002a004c16b80f9016102e63128eda816307bc06f8e7881570dac1078bf2804b29bc038850100490296009800b0dc5023e28e84650d1214fc04740a3829e00241d3840110e5004e3498c1100250216550832d121d004e0428fff00250216042800b00cd0216349808507d5))) (q (ReplayFast.packedGroup 6 0x184401e8aff007f023c046403d97fe0062012c02500730064000803797fe2bfa012c0190a2a00c400084df0a7e1a242b487f10fe61f2c3b5810315fa042c69b40158032040c01b802d03de006428a803100022bec57e89810ce203ec0ef80251ffe045400a90f8804b260418f8025146900de01a80190a2a000457e8671006e2a2c7ff831f146a2f642bd8661080e2c1c1bd86e1147234ac13a8aee806f006400080311302077c01a8afd01f600b40f782ed022a2f6400ac6610b06046c00a403582060062019c001160500c600088f8805b1dd400c401f800200b200cc01f003100be1bd8384805b38c4473402b81920d5c82640278cde181c37840258c22431a00fc007003d003600683d8801719bc00540218d163c8c3908cfb0612060200dc01b003f0004098401b83b200040ad8151003e403c02181490036387a00fc14500021a940ec80ad01ae007c1f9801b082239146e68e4b1c9a0a6c126842509fe45a44ee842313e5007e000814502b60544729823f1c3d006e27c8139026e02b440a401980020a0200bc0272275004e26b853f0a3a1194423850310a621643e5874f027a34da007c00f11a500467cb862a801f0b0448d400d830a0c4a001c9e7024227da000c00d00023fcc001400d8002000c7ff800f0d32001c0068d4d0462029a006c001001e000c7ff800705ae0c0c17f837b106e00bc36886d30022294407c8f41028e003424b82890c4a00647528ecd008e0a5c6f4401197fe003a001c00f0002001c0018bff0025003e00080111fe6003a008c0030002003c34b800700b6004a007c001106e005c000800f0022001c8a7804c80230bfc3688007077a004200bc3030001003e00080070006003c009c0c11735003e003867b0d2602041818033020e2eec17f82030d8e1afc2af866a80030004007804e801b005c2544001801e1b8c5ff80010026186c00786e300ce0164349801b0b06367c1f583a7080e135435c800d0042007628e80348037003c03386e3193e0df434980590026006c000804507d6135429f87c710b21d3c7a1899500a5006e00080131d620004009861b001e1b8c03380650d26148400d8d9f074e101c1f586b909aa01040108bff006a016200dc00f00ce019429086e30d260004009861b0cee2ffc08180590042119426b853f0a0600d408e83a7007e125a00cc6770cd219942c28699096e00aa00bc2310035004e00780030621003e0008013059e003c00c80cd002e43e475984ed04da0fcc1f78e128033000400982dd002f004c64f80168027004c00c801e80270004007801f003a186c87f84f7002600948bb84f500f2032c5d28b7d21f204bc2c08f5b08ce14d42304025979e007e007801d09ee005a00ec01d003200e400ec001001e007487f801f17fe3acc5d38b93002645dc5d28bd1074e147c22b8427080a30dc3db401f979e00760018b9b17fe003a00dc6991c01003e00780190072003e0078c9f1712006c007800121f2327c2bd8bcf174a02d48bb401b801e327c02f4019979e00b2007c001001e1dd400c8bcf005a43e42bd9177171202d45d24019801e1dd400bc0030619004e0638ba0801f00040078013002e00b475983bd21f215ec569917717122e4c5d2853708c1005e5e7800e80270004007861b21fe006c1b9869322363acc5e786c521f20fac1d3862509aa032c5b183ed07e601b41368dd92136153c00980e3059a0dd422a80b708ea12940e680f7002e2e3467d88530f9633bc0438485006e02f200bc017122214ec0344017994a1a2429f8037003a41d2007c003061a006c000800316c63dec5c58b991d5a135400b800f03b2115c5b380eb029d003e001869b17162e0400c853f01da007c1ba800e80370004018801b0c3600b475980cb074e0ef44d68115004a102c5e8807116fa3f3c0a54025a1f2198433286691d660f0430d867722363dec36383f3012609a40948025050a0d3407a4031979e006e0018a9b17162e0425a8515002e006626a84df1ef6252200bc00317021a245c5853f0e6e15a41ba87ef1e461f1c007c38d1729000601e800f00062a6c00d852d00320004372861320ee13d42498c44800300f434d86e300062a6c00c8049018e0a84000866d001e09f400b917709ea01e437f80510c4a148c78a843509ce0d844734017807a1a6c00080171ba220c479188390e5a20cc40882a10dc608dc18289a72276070401880508033006c01e82a10d3619fc0018a9b0cee0004007805d009645dc30880190c2632a403e82c508761bfa00cc03d05421a6c02591770c2200040078003153601746e888311e461b8c03c80190dfe031c291913b051e0d840cd404b807a000c5e78a9a803700f4025801a80bb01e40b7404b807a1a6c0018a9b0dc600040078619002e012c13e808303ca174415482d3089a02dc792812d06ea377a025c017007a000c54d800f0d360e4418382a10cfe00043058af70a4a01e437f4017807a000c54d800f09aa005c025816e807b00f4027800e80b327dc551832d1221014e4f98099153d013e62386e2808b01644fe403d807a0124022800f007a311c8408079169e2df45d28ba1009645dc2918434809713d40804045807a003c0228c47169e42045c48b7d08ca2f3c8bb819d1749011601e8079001d00f600780030eea2e6a00cc6770109003e00780190dc5) (q (ReplayFast.packedGroup 6 0xb7c00489170afa0104489803108ca209c644400980060022007c03f000900360018013001a000c002803f001600b4035803d0066009402c86c3005e135447380410062246c48a853f08ca181c15788a900ea0d8405188d2801b00b4002803f00d600f4019802f09aa000c01c80130062010448a890d075231347e140078006007a002c05f004e0124003801100a20014001800f0082005c03384cf1402115c00d8055009a01ac03d800c8037003c4f9401180020124001800500be003c500801b001a009c0338515002e175c00780108037000c0288005008200d430d8023004e00c43308067003a125a00bc00f13f900464f0800f13ce012c4fe400d801e27ea002c02d001a11dc035800500be0044232803309ae0082008c03d0081003600180130046198c03286c5005a00f4027805f009200c421b83a70dde0042002c03d009e012400180230cfa001400680130066005401c88e70082245416f80550ce615f401b8030801b017c0018013122d0016027805f0092000c00683a7000a01740084005805a153c0008005009e005c00d916d0976175c015401b805a153c1ba80650d8e000402f8003069e02cc180801a802f0124001805a8023004c02d8915002e245a006c0030092019436186c500be0fd48298431007100260098914800b001c02f802700a201947cb8f5903de00ec0e280490022003436186c7000a000c1108029001200e2014c03b20a60fd40218f6f04c2323a006c027007601943638005008a017c7d2834f03860c0482a8268800b00ec028802700be012400181c503de3e5c7a58f5904d6035442280571e9e099411a8029017e004c002800d008100e60098038809f008c02480478cc2000c0098bd9000e00e602d80391219010e1c2804721b20ddc0278ec48033010c00c404d809a0062028ca7b003101263b2801880773dec00c40278b5e0062012c68f0031008e1f5801880430004010802316090086028853f00ed001e00c80070006007c47386730042010c024876500c62454016803311a6135402083610c1e00943d440218032001c00188e70076245402d801500420bd47d589170b5a009c27e8030804f0064001800711ce00ec48a801500b6008417a8fab122e16b426a82f700662ffc030804080430064016803300060054034860711ce19cc0138021122e16b426a87a900dd01a628f806b00aa243201dc00300b6001c4738673005a00cc036891700d201c4151851f00d61484486803b115101c62ff891880d3000c00388e700da0bd4034406f97fe0102036c93f003101a63128eb680c7307400c4061995e11943e480518faa3c8c29f805080a71a1c3448b82805f441c00c401b8026005437789b8800f004c001c00100322ffc0178063001e001c45d800f000e000c029802d000e018400d8e410f5633140f7406180a600b4007842b02ae3e5c67f80611ca9014e000800706f6014a032cf4d0031018e819830280c3001c2a1853b1429017e2d6801880a3014485d405d8a862e0a00ec3a709ae007202dc013123500862eb8020809f013c72d849f1dfd016620380188083244400780410025015600c84fd209237d2029c00f14b10146185868c809f12741ed4047801a10f45c14045838e0e22021c6e1080e198461a40318062004c4874031800e27d4007c04505fe01141b782370002010c70a8045005e411c0238031002a0c9c00288d3001e3a7c76382531a821a946cd4047808a00c411b804705fd010e01882371d7a406407740318062006201bc4650a7e347a018c015064e010c48a9107122e176c10d80450dc200c42038691122214fc01b89188087005400c804305d101361dc914b0cc20faa022c0450026239a023c36f05ad011611b804480871b84021401f8026007a021d14f080d004e00c80430eca13f4019801506460064021811b0d222a8c0098aa0808700cc00a832300322ffc551853f0242010c02385030026118c6fa8aa0808f00541918019008e2ffc5514047806600541918aad153e115c2ad81890a7e11a4023404b9f560bd4010802680931b8430b8b5a808f137c0394045800238c2021c4d5002a0c8c00c8a7b0066137c55183270083001c4fb403f89fa006201cc457006500de89d8767036900ce01680011c0a00c40168aa4806300b44898007002a00b43f34015805a000400a8b00804b13f403540158062000428a8015006619bc0128039146a137c344853f0c1e00fc57e803714de260418f8182806f000451a860f09be19bc54581d304221db466b86b70fae05140a8875922ae12ba012c039003219d400a8515006200b4000849b09be14fc01287650dc2101c644865f006e0d640478c8d15fa14c4246854f03de0c3c0598054806f1a2426f866f0de601846bd898103be048a012c28d0a2a009400c85ad0062137c337851500022c24303803f09fa2bf2012c66f000200dc012887f11062c24582860700fe0b8a012c037004a001c0008a8a806f0004584808b1609009600089e6802b14540188001002a009401d883715fa2a2c272803d15fe14fc344905100861f2c0a28d02804b00dc00a8001004a19c43398afd14de2a2a01bc00115f5009600c851500620004012814502b6010401b80011516006429f86890086040c57e4043956a4142020c001006200940ad80150a2a3ffc5378a3515fa) (ReplayFast.packedGroup 1 0x800300320014361804700b10016001806d000e0014668835d0a91000e01e8003002600b4007800d002a000c47380530016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40849 : (runProg 6 (evenMask 217) (s40849,get4 s40849 0) p40849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h55 h63 h64 h69 h76 h82 h87 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5124 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z7052 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,(R (R Z4318 u32 32) u96 96),Z268,Z268⟩,⟨Z1054,(R Z5303 u117 117),Z1054,Z1054⟩,⟨Z2160,Z6112,Z2160,Z2160⟩,⟨(R u57 Z3020 57),Z7457,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R (R Z4809 u76 76) u117 117),Z461,Z461⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5436 u32 32) u96 96),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R Z2291 u76 76),Z6416,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3341,(R Z7831 u55 55),Z3341,Z3341⟩⟩,⟨⟨Z654,(R (R Z4953 u32 32) u96 96),Z654,Z654⟩,⟨Z1591,(R (R Z5619 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u57 Z2518 57),Z6755,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R Z5188 u117 117),Z941,Z941⟩,⟨Z1934,(R Z5853 u117 117),Z1934,Z1934⟩,⟨Z2857,(R Z7144 u55 55),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z310 7),(R Z4606 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1102,(R (R Z5342 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2198,Z6192,Z2198,Z2198⟩,⟨(R u28 Z3091 28),(R Z7518 u82 82),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z503,(R (R Z4855 u76 76) u117 117),Z503,Z503⟩,⟨(R u28 Z1396 28),(R Z5490 u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2364 62),Z6484,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩,⟨⟨Z699,(R (R Z4985 u32 32) u96 96),Z699,Z699⟩,⟨(R u65 Z1701 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,(R Z6838 u55 55),Z2585,Z2585⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R (R Z5236 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z5980,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7193,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4761 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,Z5375,Z1195,Z1195⟩,⟨Z2228,Z6268,Z2228,Z2228⟩,⟨(R u126 Z3200 126),(R Z7604 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4886 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1458,Z5544,Z1458,Z1458⟩,⟨(R u63 Z2411 63),(R Z6596 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3451⟩,⟨⟨(R u7 Z725 7),Z5026,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1754 100),Z5738,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,Z3691⟩⟩,⟨⟨⟨Z162,(R (R (R Z3997 u32 32) u76 76) u96 96),Z162,Z162⟩,⟨Z1002,Z5270,Z1002,Z1002⟩,⟨(R Z2056 u36 36),Z6041,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2955 121),Z7303,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4781 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5406,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2252,Z6337,Z2252,Z2252⟩,⟨(R u126 Z3301 126),Z7778,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z602,Z4912,Z602,Z602⟩,⟨(R u62 Z1518 62),(R (R Z5598 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2463,(R Z6680 u104 104),Z2463,Z2463⟩,Z3506⟩,⟨⟨Z773,(R (R Z5075 u32 32) u96 96),Z773,Z773⟩,⟨(R u100 Z1796 100),Z5769,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2677,(R Z6980 u116 116),Z2677,Z2677⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z869,Z5141,Z869,Z869⟩,⟨(R u45 Z1888 45),Z5809,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R u62 Z2786 62),(R Z7077 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z290,Z4377,Z290,Z290⟩,⟨(R (R Z1074 u69 69) u117 117),Z5310,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2166,Z6128,Z2166,Z2166⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7463 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z483,(R Z4821 u76 76),Z483,Z483⟩,⟨(R u28 Z1346 28),(R (R Z5440 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R u45 Z2316 45) u61 61),Z6436,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨Z3355,(R Z7843 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z658,Z4961,Z658,Z658⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z5623 u32 32) u96 96),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6784,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z5198,Z947,Z947⟩,⟨Z1949,(R Z5858 u117 117),Z1949,Z1949⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7158 u104 104),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u82 82),(R (R Z5347 u32 32) u96 96),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2207,(R Z6216 u104 104),Z2207,Z2207⟩,⟨(R Z3120 u92 92),(R Z7536 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z518,(R Z4862 u76 76),Z518,Z518⟩,⟨(R u28 Z1403 28),(R Z5499 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2386 126),Z6508,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3413⟩,⟨⟨Z703,(R (R Z4989 u32 32) u96 96),Z703,Z703⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R (R Z2608 u82 82) u116 116),(R Z6879 u116 116),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),(R (R Z5241 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z6004,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7224,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4765 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u32 32),Z5379,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,(R Z6288 u116 116),Z2236,Z2236⟩,⟨(R u126 Z3204 126),Z7639,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4892 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1471 u61 61),Z5552,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2418 63),(R Z6628 u55 55),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3469⟩,⟨⟨(R u71 Z740 71),Z5039,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5743 u117 117),Z1758,Z1758⟩,⟨Z2659,(R Z6899 u116 116),Z2659,Z2659⟩,Z3707⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4023 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5275,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6056,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2961 121),Z7366,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4789 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5412 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2261,(R Z6352 u82 82),Z2261,Z2261⟩,⟨Z3317,(R Z7788 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z615 45),Z4921,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u126 Z1533 126),(R (R Z5603 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2477 u64 64),(R Z6694 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3524⟩,⟨⟨Z788,Z5091,Z788,Z788⟩,⟨Z1808,Z5774,Z1808,Z1808⟩,⟨(R Z2689 u36 36),(R Z6991 u55 55),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z5151,Z882,Z882⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5839 u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z2792 62),(R Z7081 u55 55),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4434 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1078,(R (R Z5327 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2183,(R Z6152 u104 104),Z2183,Z2183⟩,⟨(R u121 Z3047 121),(R Z7484 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4829 u32 32) u76 76) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1384,Z5457,Z1384,Z1384⟩,⟨(R (R u45 Z2321 45) u61 61),Z6452,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3373,(R Z7849 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z675,Z4972,Z675,Z675⟩,⟨(R u1 Z1666 1),(R (R Z5635 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2564,(R Z6795 u82 82),Z2564,Z2564⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u87 87),(R Z5204 u117 117),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1971 u104 104),Z5874,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2890,(R (R Z7166 u55 55) u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4747 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5363,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2216,(R Z6232 u55 55),Z2216,Z2216⟩,⟨(R u62 Z3191 62),(R Z7553 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z538,(R Z4866 u76 76),Z538,Z538⟩,⟨(R u28 Z1410 28),(R (R Z5511 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2393 126),(R Z6532 u55 55),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R Z5008 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z5714,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6886,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R (R Z5245 u32 32) u96 96),Z983,Z983⟩,⟨(R u71 Z2022 71),Z6020,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z7260 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4770 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5388,Z1224,Z1224⟩,⟨Z2240,Z6304,Z2240,Z2240⟩,⟨(R u126 Z3208 126),Z7657,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4898 u76 76) u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1496 u89 89),Z5570,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2449 u109 109),(R Z6648 u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3473⟩,⟨⟨(R u71 Z748 71),Z5044,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,(R Z5748 u117 117),Z1782,Z1782⟩,⟨(R Z2663 u116 116),Z6926,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4201 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1025,Z5292,Z1025,Z1025⟩,⟨(R u121 Z2123 121),Z6076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7397 u55 55) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4794 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1290 28),Z5420,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2270 100),(R Z6376 u82 82),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3322,(R Z7793 u55 55),Z3322,Z3322⟩⟩,⟨⟨Z631,Z4934,Z631,Z631⟩,⟨(R u126 Z1545 126),(R (R Z5608 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2502 u104 104),(R Z6705 u55 55),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3534⟩,⟨⟨(R Z808 u96 96),Z5113,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1853 100),(R Z5779 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2738,(R Z7026 u55 55),Z2738,Z2738⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R Z5161 u117 117),Z919,Z919⟩,⟨Z1925,Z5845,Z1925,Z1925⟩,⟨(R u126 Z2815 126),(R Z7092 u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4462 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1087,Z5335,Z1087,Z1087⟩,⟨Z2188,Z6176,Z2188,Z2188⟩,⟨(R u121 Z3060 121),(R (R Z7499 u82 82) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z491,(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),Z491,Z491⟩,⟨(R (R Z1389 u89 89) u92 92),Z5471,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 (R u45 Z2356 45) 62),Z6472,(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,Z3380⟩,⟨⟨Z680,(R (R Z4980 u32 32) u96 96),Z680,Z680⟩,⟨(R u65 Z1694 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6818,Z2576,Z2576⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5219,Z971,Z971⟩,⟨(R Z1976 u104 104),Z5964,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7170 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z334,(R Z4754 u76 76),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5369 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z6248,Z2222,Z2222⟩,⟨(R u126 Z3195 126),(R Z7561 u82 82),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4874 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5516 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u45 Z2403 45),(R Z6584 u104 104),(R u45 Z2403 45),(R u45 Z2403 45)⟩,Z3445⟩,⟨⟨(R u7 Z719 7),Z5016,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1750 100),Z5733,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2635 u55 55),Z6890,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z987 28),(R Z5264 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2052 u36 36),Z6030,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2950 121),(R Z7264 u55 55),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4775 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u87 87),Z5400,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2245,Z6324,Z2245,Z2245⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7729 u55 55),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z564,Z4907,Z564,Z564⟩,⟨Z1500,Z5579,Z1500,Z1500⟩,⟨(R (R Z2453 u109 109) u127 127),Z6661,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3498⟩,⟨⟨Z758,Z5054,Z758,Z758⟩,⟨(R Z1790 u36 36),(R Z5757 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2668,(R Z6955 u82 82),Z2668,Z2668⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4263 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨Z2138,(R Z6100 u55 55),Z2138,Z2138⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7442 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z452,(R (R (R Z4800 u32 32) u76 76) u96 96),Z452,Z452⟩,⟨(R u28 Z1302 28),(R Z5427 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2276 100),(R (R Z6396 u82 82) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3328,Z7812,Z3328,Z3328⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4946,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u63 Z1568 63),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2506 u104 104),(R Z6717 u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3548⟩,⟨⟨(R u1 Z814 1),(R (R Z5120 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5786,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2744 u61 61),(R Z7032 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5125 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,Z5800,Z1877,Z1877⟩,⟨(R u62 Z2780 62),Z7064,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,(R (R Z4319 u32 32) u96 96),Z269,Z269⟩,⟨(R (R Z1070 u69 69) u87 87),Z5305,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2161,(R Z6116 u82 82),Z2161,Z2161⟩,⟨(R u57 Z3021 57),Z7458,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z472,(R Z4811 u76 76),Z472,Z472⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R Z5437 u32 32) u96 96),(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u45 Z2297 45),Z6424,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z7837,Z3351,Z3351⟩⟩,⟨⟨Z655,Z4955,Z655,Z655⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5620 u32 32) u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 Z2535 121),Z6760,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z5193,Z942,Z942⟩,⟨Z1936,Z5854,Z1936,Z1936⟩,⟨(R (R Z2872 u117 117) u127 127),Z7148,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4714 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R Z5343 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2200,Z6200,Z2200,Z2200⟩,⟨(R Z3092 u64 64),(R (R Z7520 u82 82) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z514,(R Z4857 u76 76),Z514,Z514⟩,⟨(R u28 Z1397 28),(R Z5495 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2365 62),(R Z6488 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3388⟩,⟨⟨Z700,(R (R Z4986 u32 32) u96 96),Z700,Z700⟩,⟨(R u65 Z1703 65),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2586,Z6852,Z2586,Z2586⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R (R Z5237 u32 32) u96 96),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7199,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4762 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u32 32),Z5376,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,Z6272,Z2230,Z2230⟩,⟨(R u126 Z3201 126),(R Z7622 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z551,(R Z4887 u76 76),Z551,Z551⟩,⟨Z1461,Z5545,Z1461,Z1461⟩,⟨(R u63 (R u45 Z2413 45) 63),(R Z6597 u55 55),(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3454⟩,⟨⟨(R u71 Z733 71),Z5027,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5739 u117 117),Z1755,Z1755⟩,⟨Z2656,(R Z6896 u104 104),Z2656,Z2656⟩,Z3692⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3998 u32 32) u76 76) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5272,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z2083,Z6044,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z7316 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5408 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2254,Z6340,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7779,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,Z4914,Z605,Z605⟩,⟨(R u62 Z1519 62),(R (R Z5599 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2469,(R (R Z6684 u104 104) u116 116),Z2469,Z2469⟩,Z3519⟩,⟨⟨(R Z779 u32 32),Z5082,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1797 100),(R Z5770 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2679,Z6983,Z2679,Z2679⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,Z5142,Z877,Z877⟩,⟨Z1898,(R Z5811 u117 117),Z1898,Z1898⟩,⟨(R u62 Z2787 62),Z7078,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z291,Z4393,Z291,Z291⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5314 u32 32) u96 96),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2171,Z6136,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7464,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,(R Z4824 u76 76),Z484,Z484⟩,⟨(R u28 Z1347 28),(R (R Z5441 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R u45 Z2318 45) u61 61),Z6440,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨Z3357,(R (R Z7844 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z660,(R (R Z4966 u32 32) u96 96),Z660,Z660⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5632 u32 32) u96 96),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6790,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3585⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z5199,Z952,Z952⟩,⟨Z1955,Z5860,Z1955,Z1955⟩,⟨(R (R Z2876 u87 87) u127 127),Z7159,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4744 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,(R (R (R Z5348 u32 32) u96 96) u117 117),Z1126,Z1126⟩,⟨Z2209,Z6220,Z2209,Z2209⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7537 u82 82) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z519,(R Z4863 u76 76),Z519,Z519⟩,⟨(R u28 Z1404 28),Z5501,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2388 126),Z6512,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩,⟨⟨Z704,Z5002,Z704,Z704⟩,⟨Z1732,Z5711,Z1732,Z1732⟩,⟨(R (R Z2610 u82 82) u116 116),(R Z6880 u55 55),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z5242 u32 32) u96 96),Z980,Z980⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7239,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4766 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1208 u32 32),Z5380,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2237,(R Z6292 u55 55),Z2237,Z2237⟩,⟨(R u126 Z3205 126),(R Z7641 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,(R (R Z4894 u76 76) u117 117),Z555,Z555⟩,⟨(R Z1472 u61 61),(R Z5555 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2432,Z6632,Z2432,Z2432⟩,Z3470⟩,⟨⟨(R u71 Z742 71),Z5040,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5744,Z1763,Z1763⟩,⟨(R Z2660 u116 116),(R Z6900 u55 55),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4030 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5278,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),Z6060,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z7384,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4790 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1256,(R Z5413 u117 117),Z1256,Z1256⟩,⟨(R Z2264 u36 36),(R Z6356 u82 82),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3318,(R (R Z7789 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z4924 u32 32) u96 96),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u126 Z1535 126),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2487,(R Z6696 u116 116),Z2487,Z2487⟩,Z3525⟩,⟨⟨Z799,(R (R Z5102 u32 32) u96 96),Z799,Z799⟩,⟨Z1817,(R Z5775 u117 117),Z1817,Z1817⟩,⟨(R Z2690 u36 36),Z7001,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z5155,Z887,Z887⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5840,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2809 126),(R Z7087 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4441 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1079,Z5330,Z1079,Z1079⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨(R u121 Z3048 121),(R Z7486 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4831 u32 32) u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,⟨Z3375,(R Z7850 u55 55),Z3375,Z3375⟩⟩,⟨⟨Z677,Z4973,Z677,Z677⟩,⟨(R u1 Z1672 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2567,(R (R Z6804 u82 82) u116 116),Z2567,Z2567⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u87 87),Z5205,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1972 u104 104),Z5890,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2897,Z7167,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z329 71),(R Z4748 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,Z6236,Z2217,Z2217⟩,⟨(R u62 Z3192 62),(R (R Z7557 u82 82) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4869 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1414 28),(R (R Z5512 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2394 126),Z6572,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R u7 Z713 7),Z5010,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z5715,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2616,(R Z6887 u82 82),Z2616,Z2616⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),Z5258,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2023 71),(R Z6024 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z7261,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1227,Z5397,Z1227,Z1227⟩,⟨Z2241,Z6308,Z2241,Z2241⟩,⟨(R u126 Z3209 126),(R Z7658 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4899 u76 76) u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1497,(R Z5573 u117 117),Z1497,Z1497⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6652 u55 55),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3475⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u36 36),Z5750,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2664 u116 116),Z6928,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,Z5293,Z1027,Z1027⟩,⟨(R u121 Z2125 121),Z6080,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7399 u82 82),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4795 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),Z5422,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2271,(R Z6380 u82 82),Z2271,Z2271⟩,⟨Z3323,(R Z7794 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4939 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1546 126),(R (R Z5610 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2503,(R Z6708 u55 55),Z2503,Z2503⟩,Z3545⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5116 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1859 100),Z5781,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z7027 u104 104),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z5163,Z926,Z926⟩,⟨Z1927,(R Z5847 u117 117),Z1927,Z1927⟩,⟨(R u126 Z2816 126),Z7103,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4514,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5336 u117 117),Z1088,Z1088⟩,⟨Z2189,(R Z6180 u82 82),Z2189,Z2189⟩,⟨Z3071,(R Z7508 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4835 u32 32) u76 76) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5474,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u62 (R u45 Z2358 45) 62),(R Z6476 u104 104),(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,Z3382⟩,⟨⟨Z683,(R (R Z4981 u32 32) u96 96),Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2579,Z6830,Z2579,Z2579⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),(R (R Z5222 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R Z2926 u116 116),(R Z7171 u55 55),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4755 u32 32) u76 76) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,Z6252,Z2223,Z2223⟩,⟨(R u126 Z3197 126),(R (R Z7563 u55 55) u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z545,(R Z4883 u76 76),Z545,Z545⟩,⟨Z1447,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1447,Z1447⟩,⟨(R u63 (R u45 Z2404 45) 63),Z6588,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,Z3446⟩,⟨⟨(R u7 Z720 7),(R Z5017 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),(R Z5734 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2637,Z6892,Z2637,Z2637⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z988 28),Z5265,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2053 u36 36),Z6032,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2951 121),(R Z7277 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4777 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5401,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2246,Z6328,Z2246,Z2246⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7732 u55 55) u116 116),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4908 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1507 62),(R Z5581 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,Z3501⟩,⟨⟨Z759,Z5059,Z759,Z759⟩,⟨Z1791,Z5758,Z1791,Z1791⟩,⟨Z2670,(R Z6956 u82 82),Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨Z247,(R Z4299 u117 117),Z247,Z247⟩,⟨Z1046,(R Z5299 u117 117),Z1046,Z1046⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7453,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z453,(R Z4803 u76 76),Z453,Z453⟩,⟨Z1305,(R (R Z5432 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u100 Z2279 100),(R (R Z6400 u55 55) u82 82),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3333,(R Z7822 u55 55),Z3333,Z3333⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4947,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u63 Z1569 63),(R (R Z5614 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2507,Z6719,Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u1 Z817 1),(R (R Z5121 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5796,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2745 u55 55) u61 61),Z7044,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5138,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u45 Z1879 45),Z5802,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2781 62),(R Z7067 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R (R Z4369 u32 32) u96 96),Z270,Z270⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5307 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2162,Z6120,Z2162,Z2162⟩,⟨(R u57 Z3022 57),(R Z7459 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,(R (R (R Z4813 u32 32) u76 76) u96 96),Z473,Z473⟩,⟨Z1341,(R (R Z5438 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u45 Z2306 45),Z6428,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R Z7839 u55 55),Z3352,Z3352⟩⟩,⟨⟨Z656,Z4956,Z656,Z656⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5195 u32 32) u96 96),Z943,Z943⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7154,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4734 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u82 82),(R (R Z5345 u32 32) u96 96),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2204,Z6208,Z2204,Z2204⟩,⟨(R Z3118 u116 116),(R (R Z7521 u55 55) u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z515,(R Z4859 u76 76),Z515,Z515⟩,⟨(R u28 Z1398 28),Z5496,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2367 62),(R Z6492 u55 55),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3390⟩,⟨⟨Z701,(R (R (R Z4987 u32 32) u96 96) u117 117),Z701,Z701⟩,⟨(R u65 Z1704 65),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,(R Z6855 u55 55),Z2592,Z2592⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R (R Z5238 u32 32) u96 96),Z977,Z977⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),(R Z7206 u82 82),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4763 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z5377,Z1205,Z1205⟩,⟨Z2232,(R Z6276 u104 104),Z2232,Z2232⟩,⟨(R u126 Z3202 126),(R Z7631 u55 55),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4890 u76 76) u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1469 u61 61),(R Z5547 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 (R u45 Z2415 45) 63),(R Z6600 u55 55),(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,Z3456⟩,⟨⟨(R u71 Z736 71),Z5036,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z5740,Z1756,Z1756⟩,⟨Z2657,Z6897,Z2657,Z2657⟩,Z3694⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z3999 u32 32) u76 76) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z5273 u117 117),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u57 Z2086 57),(R Z6048 u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),(R Z7342 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4785 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1245 57),Z5409,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2255,(R Z6344 u116 116),Z2255,Z2255⟩,⟨(R u126 Z3304 126),(R Z7781 u55 55),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u45 Z606 45),Z4915,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u62 Z1520 62),(R (R Z5601 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2472,(R (R Z6688 u55 55) u104 104),Z2472,Z2472⟩,Z3521⟩,⟨⟨Z780,(R Z5084 u117 117),Z780,Z780⟩,⟨(R u100 Z1799 100),Z5771,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2681,Z6988,Z2681,Z2681⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,Z5148,Z879,Z879⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5812 u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u62 Z2789 62),Z7079,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R Z4405 u117 117),Z292,Z292⟩,⟨Z1076,Z5318,Z1076,Z1076⟩,⟨Z2175,Z6144,Z2175,Z2175⟩,⟨(R u57 Z3034 57),Z7465,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z485,(R (R (R Z4827 u32 32) u76 76) u96 96),Z485,Z485⟩,⟨(R u28 Z1349 28),Z5454,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R u45 Z2319 45) u61 61),(R Z6444 u116 116),(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3359,(R (R Z7845 u55 55) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z663,Z4968,Z663,Z663⟩,⟨Z1659,(R (R Z5633 u32 32) u96 96),Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R Z6793 u82 82),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3586⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨Z958,Z5202,Z958,Z958⟩,⟨Z1957,(R Z5864 u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7163 u104 104),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4745 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u82 82),(R (R Z5349 u32 32) u96 96),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2210,Z6224,Z2210,Z2210⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7543 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z531,(R (R Z4864 u76 76) u117 117),Z531,Z531⟩,⟨(R u28 Z1408 28),(R Z5503 u117 117),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u126 Z2390 126),(R Z6516 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨Z705,Z5005,Z705,Z705⟩,⟨(R Z1735 u36 36),Z5712,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2611 u82 82),Z6884,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3644⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3879,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z981 28),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),(R Z6012 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7257,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4768 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1220,Z5383,Z1220,Z1220⟩,⟨Z2238,(R Z6296 u82 82),Z2238,Z2238⟩,⟨(R u126 Z3206 126),(R Z7642 u55 55),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4895 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,Z5557,Z1487,Z1487⟩,⟨Z2434,(R Z6636 u104 104),Z2434,Z2434⟩,Z3471⟩,⟨⟨(R u71 Z745 71),Z5042,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z6908,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4107 u117 117),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5279,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u121 Z2117 121),Z6068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7388 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4792 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5415,Z1288,Z1288⟩,⟨(R Z2267 u36 36),(R Z6360 u82 82),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3319,Z7791,Z3319,Z3319⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5605 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2490,(R Z6700 u55 55),Z2490,Z2490⟩,Z3527⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5106,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1846 100),Z5776,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2726,Z7005,Z2726,Z2726⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,Z5158,Z888,Z888⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5841,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2812 126),(R Z7088 u82 82),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4457 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1081,Z5333,Z1081,Z1081⟩,⟨Z2186,(R Z6168 u55 55),Z2186,Z2186⟩,⟨(R u121 Z3058 121),(R Z7490 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1387,Z5466,Z1387,Z1387⟩,⟨(R u62 (R u45 Z2351 45) 62),Z6464,(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,⟨Z3376,(R (R Z7851 u55 55) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z678,(R Z4975 u117 117),Z678,Z678⟩,⟨(R u65 Z1689 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2572,Z6807,Z2572,Z2572⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R (R Z5209 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1974 u104 104),Z5956,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z7168 u116 116),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4749 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,(R Z6240 u82 82),Z2219,Z2219⟩,⟨(R u62 Z3193 62),(R (R Z7558 u82 82) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4870 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5514 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,Z3441⟩,⟨⟨(R u7 Z714 7),Z5014,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z5723,Z1744,Z1744⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z985 28),Z5261,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2024 u104 104),(R Z6028 u55 55),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7262,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4773 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5398,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2242,Z6313,Z2242,Z2242⟩,⟨(R u126 Z3210 126),(R Z7659 u55 55),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4901 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1498 u89 89),Z5574,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6656 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3489⟩,⟨⟨(R u71 Z751 71),(R Z5051 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),Z5754,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6937,Z2665,Z2665⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4261 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5294 u117 117),Z1032,Z1032⟩,⟨(R Z2131 u109 109),(R Z6084 u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7414,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4796 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u28 Z1299 28),Z5424,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2273 100),(R (R Z6384 u82 82) u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3325,(R (R Z7796 u55 55) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4942,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1553,(R (R Z5611 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2504 u104 104),(R (R Z6712 u55 55) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3546⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5117 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5783 u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R (R Z2741 u55 55) u61 61),(R (R Z7030 u55 55) u104 104),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z5172,Z938,Z938⟩,⟨Z1928,(R Z5848 u117 117),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z7124,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4575 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1098,Z5337,Z1098,Z1098⟩,⟨Z2194,Z6184,Z2194,Z2194⟩,⟨(R u28 Z3080 28),(R (R Z7510 u82 82) u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z493,(R (R (R Z4836 u32 32) u76 76) u96 96),Z493,Z493⟩,⟨(R (R Z1391 u89 89) u92 92),Z5476,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u62 Z2360 62),Z6477,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3384⟩,⟨⟨Z689,(R (R Z4982 u32 32) u96 96),Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6835,Z2581,Z2581⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5224,Z973,Z973⟩,⟨(R u7 Z1981 7),Z5972,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7172 u55 55) u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4758 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z2224,Z6260,Z2224,Z2224⟩,⟨(R u126 Z3198 126),(R Z7586 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z547,(R Z4884 u76 76),Z547,Z547⟩,⟨Z1448,(R (R Z5518 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u45 Z2405 45),Z6589,(R u45 Z2405 45),(R u45 Z2405 45)⟩,Z3447⟩,⟨⟨(R u7 Z722 7),Z5018,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1752 100),Z5735,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3979 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z5266,Z989,Z989⟩,⟨Z2054,Z6036,Z2054,Z2054⟩,⟨(R u121 Z2952 121),Z7287,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4779 u76 76),Z387,Z387⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5404 u117 117),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2248,(R Z6332 u104 104),Z2248,Z2248⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7773,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),Z4910,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1509 62),(R Z5582 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2459,(R Z6668 u116 116),Z2459,Z2459⟩,Z3503⟩,⟨⟨Z769,(R (R Z5060 u32 32) u96 96),Z769,Z769⟩,⟨(R u100 Z1793 100),Z5759,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2671,(R (R Z6957 u82 82) u116 116),Z2671,Z2671⟩,Z3729⟩⟩,⟨⟨⟨Z259,Z4313,Z259,Z259⟩,⟨Z1047,Z5300,Z1047,Z1047⟩,⟨Z2157,Z6108,Z2157,Z2157⟩,⟨Z3018,Z7454,Z3018,Z3018⟩⟩,⟨⟨Z456,(R Z4804 u76 76),Z456,Z456⟩,⟨Z1313,(R (R Z5433 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u100 Z2282 100),Z6404,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3335,Z7827,Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4948 u117 117),Z652,Z652⟩,⟨(R u63 Z1571 63),(R (R Z5615 u32 32) u96 96),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2509 57),Z6720,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3551⟩,⟨⟨(R u1 Z823 1),(R (R Z5122 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5797,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2772,Z7049,Z2772,Z2772⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z859 u82 82) u89 89),Z5139,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u45 Z1885 45),Z5804,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u62 Z2783 62),Z7073,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z289,(R (R Z4371 u32 32) u96 96),Z289,Z289⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5308 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2164,Z6124,Z2164,Z2164⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7460 u55 55),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z476,(R Z4816 u76 76),Z476,Z476⟩,⟨(R u28 Z1344 28),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u45 Z2310 45),(R Z6432 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3353,(R (R Z7842 u55 55) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R Z5622 u32 32) u96 96),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6775,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z5197,Z945,Z945⟩,⟨Z1945,(R Z5857 u117 117),Z1945,Z1945⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7157 u55 55),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4737 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u82 82),(R (R Z5346 u32 32) u96 96),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2206,Z6212,Z2206,Z2206⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7531 u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z517,(R Z4861 u76 76),Z517,Z517⟩,⟨(R u28 Z1402 28),Z5497,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2368 62),Z6500,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3412⟩,⟨⟨Z702,(R (R Z4988 u32 32) u96 96),Z702,Z702⟩,⟨Z1712,(R (R Z5650 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R Z6874 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z978 28),(R (R Z5240 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),Z5996,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),(R Z7211 u82 82),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4764 u76 76) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u32 32),(R Z5378 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2233,Z6284,Z2233,Z2233⟩,⟨(R u126 Z3203 126),Z7634,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z553,(R Z4891 u76 76),Z553,Z553⟩,⟨(R Z1470 u61 61),Z5549,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z6620,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,Z3458⟩,⟨⟨(R u71 Z739 71),(R Z5038 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z5741,Z1757,Z1757⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4021 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1019 u82 82) u116 116),Z5274,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6052,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2959 121),Z7349,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,(R Z6348 u55 55),Z2258,Z2258⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7787 u104 104),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u45 Z609 45),Z4919,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R Z1521 u32 32),(R (R Z5602 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2475 u64 64),Z6692,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3522⟩,⟨⟨(R Z783 u32 32),(R (R Z5089 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1805,Z5772,Z1805,Z1805⟩,⟨Z2684,(R Z6990 u116 116),Z2684,Z2684⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,Z5150,Z881,Z881⟩,⟨(R (R Z1920 u69 69) u117 117),Z5838,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u62 Z2790 62),(R Z7080 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,(R (R Z4430 u32 32) u96 96),Z293,Z293⟩,⟨Z1077,Z5325,Z1077,Z1077⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R (R Z7481 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z486,(R (R (R Z4828 u32 32) u76 76) u96 96),Z486,Z486⟩,⟨Z1358,Z5455,Z1358,Z1358⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z6448 u55 55),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3372,(R (R Z7846 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z664,Z4969,Z664,Z664⟩,⟨(R u1 Z1663 1),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6794 u82 82),Z2560,Z2560⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u87 87),Z5203,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1959,(R Z5869 u117 117),Z1959,Z1959⟩,⟨Z2878,(R Z7164 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4746 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u82 82),(R (R Z5350 u32 32) u96 96),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2212,(R Z6228 u116 116),Z2212,Z2212⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7545 u55 55) u82 82),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z535,(R Z4865 u76 76),Z535,Z535⟩,⟨(R u28 Z1409 28),(R (R Z5510 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2391 126),Z6524,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),(R Z5713 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2612 u82 82) u116 116),Z6885,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R Z5244 u32 32) u96 96),Z982,Z982⟩,⟨(R u71 Z2021 71),Z6016,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7258,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4769 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1221,(R Z5386 u117 117),Z1221,Z1221⟩,⟨Z2239,Z6300,Z2239,Z2239⟩,⟨(R u126 Z3207 126),Z7652,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,(R Z4896 u76 76),Z557,Z557⟩,⟨(R Z1495 u89 89),(R Z5568 u117 117),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6644,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3472⟩,⟨⟨(R u71 Z746 71),(R Z5043 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z5747 u117 117),Z1779,Z1779⟩,⟨(R Z2662 u116 116),Z6913,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4138 u32 32) u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6072,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7392,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4793 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1289 28),(R (R Z5418 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2269,(R Z6368 u82 82),Z2269,Z2269⟩,⟨Z3321,(R Z7792 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z628,(R Z4933 u117 117),Z628,Z628⟩,⟨(R u126 Z1544 126),(R (R Z5606 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2501 u104 104),(R Z6704 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3531⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5108,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1848 100),Z5777,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2729,(R Z7007 u116 116),Z2729,Z2729⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5159,Z917,Z917⟩,⟨Z1924,(R Z5843 u117 117),Z1924,Z1924⟩,⟨(R u126 Z2813 126),(R (R Z7090 u82 82) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4461 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1082,Z5334,Z1082,Z1082⟩,⟨Z2187,Z6172,Z2187,Z2187⟩,⟨(R u121 Z3059 121),(R Z7497 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5469 u117 117),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u62 (R u45 Z2354 45) 62),Z6468,(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,⟨Z3378,(R (R Z7852 u55 55) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z679,Z4977,Z679,Z679⟩,⟨(R u65 Z1692 65),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,(R Z6816 u116 116),Z2573,Z2573⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z5216,Z970,Z970⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z7169 u55 55),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4751 u76 76),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u7 Z1141 7),Z5368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z6244,Z2220,Z2220⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z7560 u55 55) u82 82) u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4871 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5515 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u45 Z2402 45),Z6580,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3443⟩,⟨⟨(R u7 Z716 7),Z5015,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1749 100),Z5732,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2634 u55 55),Z6889,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z5262,Z986,Z986⟩,⟨Z2044,Z6029,Z2044,Z2044⟩,⟨(R u121 Z2949 121),(R Z7263 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4774 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5399 u117 117),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2243,Z6316,Z2243,Z2243⟩,⟨(R u63 Z3230 63),(R Z7723 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u28 Z563 28),Z4904,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1499 u89 89),Z5575,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2452 u127 127),Z6660,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3491⟩,⟨⟨Z754,(R Z5052 u117 117),Z754,Z754⟩,⟨(R Z1789 u36 36),Z5756,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2667,Z6942,Z2667,Z2667⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4262 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,Z5295,Z1038,Z1038⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7432 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4799 u76 76),Z440,Z440⟩,⟨(R u28 Z1300 28),Z5426,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2274,(R Z6392 u82 82),Z2274,Z2274⟩,⟨Z3326,(R Z7809 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4945,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u63 Z1566 63),(R (R Z5612 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2505 u104 104),Z6713,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3547⟩,⟨⟨Z811,(R (R Z5118 u32 32) u96 96),Z811,Z811⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5784 u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2743 u55 55) u61 61),Z7031,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z5174 u117 117),Z940,Z940⟩,⟨Z1931,Z5850,Z1931,Z1931⟩,⟨(R Z2821 u117 117),Z7141,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4595,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1101,(R (R Z5341 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2196,Z6188,Z2196,Z2196⟩,⟨(R u28 Z3081 28),(R Z7513 u82 82),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z500,(R Z4852 u76 76),Z500,Z500⟩,⟨(R Z1393 u89 89),Z5479,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2362 62),Z6480,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3385⟩,⟨⟨Z692,(R (R Z4984 u32 32) u96 96),Z692,Z692⟩,⟨(R u65 Z1700 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z6837 u116 116),Z2582,Z2582⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z5232,Z974,Z974⟩,⟨(R u7 Z1984 7),(R Z5976 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2928 u104 104),Z7184,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4759 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1189,Z5373,Z1189,Z1189⟩,⟨Z2226,Z6264,Z2226,Z2226⟩,⟨(R u126 Z3199 126),Z7602,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z548,(R (R Z4885 u76 76) u117 117),Z548,Z548⟩,⟨Z1449,(R (R Z5519 u32 32) u96 96),Z1449,Z1449⟩,⟨(R u63 Z2407 63),Z6592,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3449⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1753 100),Z5736,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R Z3990 u76 76),Z141,Z141⟩,⟨(R u28 Z990 28),Z5268,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2055 u36 36),Z6040,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2954 121),(R Z7289 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4780 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5405,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,Z6336,Z2249,Z2249⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7774 u116 116),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4911,Z599,Z599⟩,⟨(R u62 Z1510 62),Z5584,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,(R Z6672 u55 55),Z2461,Z2461⟩,Z3505⟩,⟨⟨Z771,Z5067,Z771,Z771⟩,⟨(R u100 Z1794 100),Z5768,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2675,Z6978,Z2675,Z2675⟩,Z3732⟩⟩,⟨⟨⟨Z267,(R (R Z4317 u32 32) u96 96),Z267,Z267⟩,⟨Z1049,Z5301,Z1049,Z1049⟩,⟨Z2159,Z6109,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7456 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z459,(R Z4806 u76 76),Z459,Z459⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R Z5434 u32 32) u96 96),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R u100 Z2285 100),Z6408,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3337,(R Z7829 u55 55),Z3337,Z3337⟩⟩,⟨⟨Z653,Z4949,Z653,Z653⟩,⟨(R Z1574 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2512 57),Z6744,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3560⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5123 u32 32) u96 96) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5798 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u62 Z2774 62),Z7050,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40849 ok40849)
