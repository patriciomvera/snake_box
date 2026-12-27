import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s28487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848888546885643) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 1144037459110920232) (lf 94569074278532) (lf 94569074278532)) (node (lf 182525104783372) (lf 999917872787210328) (lf 182525104783372) (lf 182525104783372)) (node (lf 17114800375) (lf 972878685588357156) (lf 17114800375) (lf 17114800375))) (node (node (lf 109960357789828) (lf 139647037456470) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 9150539923744552026166) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 999900281473581064) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7969885257028256448574) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 128655746220096) (lf 10403111059) (lf 10403111059)) (node (lf 104466222563498) (lf 9150639012831959007304) (lf 104466222563498) (lf 104466222563498)) (node (lf 53332690034775) (lf 7305793435686459179020) (lf 53332690034775) (lf 53332690034775)) (lf 3260743)) (node (node (lf 8117414155484147122316) (lf 954848888681562140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 598085) (lf 1103472078054785036) (lf 598085) (lf 598085)) (node (lf 15504007367) (lf 999900282413105174) (lf 15504007367) (lf 15504007367)) (lf 3424627))) (node (node (node (lf 1204359) (lf 139646432772107) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 8043645201829859950636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1843407) (lf 666607514862911496) (lf 1843407) (lf 1843407)) (node (lf 1007723) (lf 101166210220070) (lf 1007723) (lf 1007723))) (node (node (lf 702640716170477700) (lf 1144042956669141003) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 417811) (lf 8634112154473037873206) (lf 417811) (lf 417811)) (node (lf 136903762026697) (lf 6051198665889813790732) (lf 136903762026697) (lf 136903762026697)) (lf 3211553)) (node (node (lf 954848892909928580) (lf 139652204838996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 9371999948313946046548) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479582) (lf 7305631310497920057364) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3424597)) (node (node (lf 14966595743) (lf 8634112140179386712092) (lf 14966595743) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 1103492969715548186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772434634) (lf 7453232287984164061210) (lf 15772434634) (lf 15772434634)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 100061329932299) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1053936877918928940) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1744981) (lf 828747002958528520) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 972870983906361386) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1695889) (lf 13422362664) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1116998268757917760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825607806998102042) (lf 7305604284502109274124) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375405)) (node (node (lf 10537361555) (lf 128658296356966) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833775) (lf 8486511200076538052698) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321433) (lf 855785094202769428) (lf 15101321433) (lf 15101321433)) (lf 3277151)) (node (node (lf 123705863954589) (lf 100061329932328) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477229061188665352) (lf 882796794684669990) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 974899) (lf 747685502295261216) (lf 974899) (lf 974899)) (lf 11543830572))) (node (node (node (lf 188423) (lf 116554004594699) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 7969732104954111623176) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293449) (lf 891817192172601406) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761947) (lf 738667312084975628) (lf 761947) (lf 761947)) (lf 3359031)) (node (node (lf 88521223397525) (lf 8043555121041219354652) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 9372063010803357253738) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7010483406417541988374) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 11208532131) (lf 1053958868151468072) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 108864000188486) (lf 14564270217) (lf 14564270217)) (node (lf 1859763) (lf 7231871364596804927524) (lf 1859763) (lf 1859763)) (lf 14630469643)))) (node (node (node (node (lf 155659) (lf 1053928081825431563) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 7084369473998944649260) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 5534653800828964536328) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 7969849213937586257956) (lf 17114783927) (lf 17114783927))) (node (node (lf 221195) (lf 1117012562409111563) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1035927976699150390) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348809) (lf 7305793433487435923464) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 891820485741428804) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 119860189937736) (lf 14161240211) (lf 14161240211)) (node (lf 104465551409306) (lf 1053958868151484500) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451415) (lf 7231799298206673846292) (lf 69825364451415) (lf 69825364451415)) (lf 3457353)) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 1103490769752735756) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 7969876227838769135638) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408249))) (node (node (node (lf 1335435) (lf 94563771711499) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 8043681230626878980140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1843345) (lf 7969660047360073564168) (lf 1843345) (lf 1843345)) (node (lf 2007261) (lf 882806693175001126) (lf 2007261) (lf 2007261))) (node (node (lf 139275) (lf 100066027552796) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 9372062982216054931510) (lf 1466531) (lf 1466531)) (node (lf 136354476007636) (lf 828743704692031500) (lf 136354476007636) (lf 136354476007636)) (lf 3227943)) (node (node (lf 10256777044239291965446) (lf 15704342614) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575599) (lf 1053962166686400598) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 7453223277486374420500) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 12819095703) (lf 864785690750451752) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 134701180649508) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207784521898) (lf 891813891624452122) (lf 129207784521898) (lf 129207784521898)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1144014369970962486) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 8486484153190006341676) (lf 11745468587) (lf 11745468587)) (node (lf 51133264076821) (lf 6051252706886319079432) (lf 51133264076821) (lf 51133264076821)) (node (lf 3227907) (lf 104465953177648) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 15033172008) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 8634058116775067467840) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 828750301761896460) (lf 121510733373595) (lf 121510733373595)) (lf 3506477)) (node (node (lf 14698111123) (lf 139653681234026) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 8634112174264247173210) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304993) (lf 999900282278887444) (lf 15101304993) (lf 15101304993)) (lf 3440993)) (node (node (lf 123708011454609) (lf 1144014369366392872) (lf 123708011454609) (lf 123708011454609)) (node (lf 110514274869385) (lf 1103503965637296166) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 7305676353091263610912) (lf 811091) (lf 811091)) (lf 12886007872))) (node (node (node (lf 1237127) (lf 1053958868151468043) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 7822320307239519846454) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 7231871349203642138632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 909834889216999492) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 119858981978166) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 1053952271081717832) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 7969741114352389636108) (lf 6510321693) (lf 6510321693)) (lf 3162431)) (node (node (lf 103914386186389) (lf 7379517370382741323804) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 23891558468) (lf 6125057705276382412822) (lf 23891558468) (lf 23891558468)) (lf 3506539)) (node (node (lf 11476983971) (lf 123151745466408) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 972881981371777086) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007253) (lf 828755800930730020) (lf 2007253) (lf 2007253)) (lf 15435874315)))) (node (node (node (node (lf 548883) (lf 100059182333963) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 8264961094718503436332) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695947) (lf 828739306377019400) (lf 1695947) (lf 1695947)) (node (lf 206716307161176) (lf 8191237164420267802660) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 1053965465221333003) (lf 1269899) (lf 1269899)) (node (lf 104465350082726) (lf 8265123229802647207990) (lf 104465350082726) (lf 104465350082726)) (node (lf 66526963769429) (lf 8191246156226359771144) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 8191327255104513048646) (lf 3244315) (lf 3244315))) (node (node (lf 5704491029) (lf 136352864600136) (lf 5704491029) (lf 5704491029)) (node (lf 12953559213) (lf 8634058127770183745620) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 6125012668180596998164) (lf 123710025195727) (lf 123710025195727)) (lf 3260747)) (node (node (lf 4228112411) (lf 1035913683047989276) (lf 4228112411) (lf 4228112411)) (node (lf 109964384813188) (lf 1103489670777962516) (lf 109964384813188) (lf 109964384813188)) (node (lf 2040009) (lf 8191327228716233981974) (lf 2040009) (lf 2040009)) (lf 3506553))) (node (node (node (lf 1597603) (lf 1053936877918584839) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 8265096202707324796972) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 999900283486847014) (lf 2089087) (lf 2089087))) (node (node (lf 253963) (lf 10469687324) (lf 253963) (lf 253963)) (node (lf 20669939732) (lf 954868679890862144) (lf 20669939732) (lf 20669939732)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 3408169)) (node (node (lf 100065692762246) (lf 126458467762266) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117047) (lf 1053965465221333078) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332555800609) (lf 7305658332095684329492) (lf 53332555800609) (lf 53332555800609)) (lf 3342681)) (node (node (lf 53328528777233) (lf 981879282806915112) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 1103489671851704356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291503) (lf 7305793443383040573466) (lf 69826438291503) (lf 69826438291503)) (lf 3539327))) (node (node (node (lf 10000375941) (lf 1053947873035026443) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 8486511174787770613804) (lf 15772000427) (lf 15772000427)) (node (lf 12544200349672429731860) (lf 7231844327605877866504) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3449251) (lf 122058139484208) (lf 3449251) (lf 3449251))) (node (node (lf 1695919) (lf 17046683688) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 9371954901322555981888) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7969714092754625363980) (lf 120410684874907) (lf 120410684874907)) (lf 3244337)) (node (node (lf 18143888236557) (lf 900805692213231644) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 9372063002007264231514) (lf 106115691421881) (lf 106115691421881)) (node (lf 843875) (lf 8191237155624174780436) (lf 843875) (lf 843875)) (lf 3391845)) (node (node (lf 8265006124671624773776) (lf 109956934729768) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512009) (lf 16443179056) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 891813892027105312) (lf 2023669) (lf 2023669)) (lf 14228185172))) (node (node (node (lf 40134926016521) (lf 119855827861590) (lf 40134926016521) (lf 40134926016521)) (node (lf 846771849111306380) (lf 8486403093894271664182) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 882780298319101960) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 909835988728627270) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 8486484168583169130568) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 101164465389580) (lf 15101305051) (lf 15101305051)) (lf 3408193)) (node (node (lf 103914654638221) (lf 8633895967397272535068) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 134702523547656) (lf 13624729795) (lf 13624729795)) (node (lf 23891312676) (lf 8191093041535610290198) (lf 23891312676) (lf 23891312676)) (lf 3244399)) (node (node (lf 15235113123) (lf 139646433148968) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398212746) (lf 972885279906660420) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147479) (lf 101166076002340) (lf 8121147479) (lf 8121147479)) (lf 16644104312)))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 9371765739143089799212) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 5534689829625983565832) (lf 14966972619) (lf 14966972619)) (node (lf 16712130745) (lf 8191264186018032074788) (lf 16712130745) (lf 16712130745))) (node (node (lf 3020136461) (lf 1144037459715145824) (lf 3020136461) (lf 3020136461)) (node (lf 11215908654132681342992) (lf 8486511180285328752694) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900407449987498068) (lf 972852293685411848) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3440925)) (node (node (lf 85771907383428) (lf 123159530176596) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356211759) (lf 9150593983432754987092) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612367) (lf 7969687075554907602964) (lf 140202699612367) (lf 140202699612367)) (lf 3457357)) (node (node (lf 6375858207) (lf 8634058096983858167836) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575549514) (lf 7453205266386399789082) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3375485))) (node (node (node (lf 1409359877) (lf 864791188308672523) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 9371900847131911159852) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 8191237165519779430438) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 136349911810076) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 9150539929242110165056) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 7231799293808627335180) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195179)) (node (node (lf 10404098780955983101962) (lf 126458870415456) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 1144040757645852758) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315872) (lf 882786895388868628) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473755)) (node (node (lf 10625756950164884652048) (lf 1116987273641295912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 1103503965503078436) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 6125057710773940551712) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 10470088732))) (node (node (node (lf 13221666949) (lf 981894675969933323) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9371981911925203976236) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 738665108900970504) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 972885277557686320) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 119858310889516) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 954873077937373256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 7231862344203410636812) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424565)) (node (node (lf 10478164982626875818004) (lf 1008892084880736284) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115624304800) (lf 9371999954911015813216) (lf 106115624304800) (lf 106115624304800)) (node (lf 7181492323) (lf 5903651740395191353366) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 2885984291) (lf 116554004594728) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 134704670638128) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 7969876233336327274528) (lf 2023651) (lf 2023651)) (lf 704523))) (node (node (node (lf 9740205152083120300038) (lf 128649974693899) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 8043735279319965663286) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 882806691161735176) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178773) (lf 999917876880851032) (lf 3178773) (lf 3178773))) (node (node (lf 10134659219) (lf 12885606464) (lf 10134659219) (lf 10134659219)) (node (lf 12684976283) (lf 8486511190180933402696) (lf 12684976283) (lf 12684976283)) (node (lf 15101304989) (lf 999900281742016524) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 8043681221830785957916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 1103500665089097736) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 882787994900496406) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 3020234789) (lf 1144034160575987752) (lf 3020234789) (lf 3020234789)) (node (lf 5033730061) (lf 972886379418288198) (lf 5033730061) (lf 5033730061)) (node (lf 8523800631) (lf 972867685371478052) (lf 8523800631) (lf 8523800631)) (lf 17046683659))))) (node (node (node (node (node (lf 155653) (lf 85767678558219) (lf 155653) (lf 155653)) (node (lf 11544076450) (lf 1144040757645852712) (lf 11544076450) (lf 11544076450)) (node (lf 1695823) (lf 134704670818392) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 999900283352629284) (lf 16712130791) (lf 16712130791))) (node (node (lf 109960827576454) (lf 139646433148939) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468971) (lf 9371900852629469298742) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 101164197462024) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 7453376426261984362564) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (node (lf 104466222563482) (lf 981901273039814740) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701915) (lf 8191264172823892541452) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 8117414157133615890572) (lf 8265096193911231774748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5704851525) (lf 738667312957390860) (lf 5704851525) (lf 5704851525)) (node (lf 15504007335) (lf 7305766419586253045782) (lf 15504007335) (lf 15504007335)) (lf 3506547))) (node (node (node (lf 1335431) (lf 864785690750451723) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 8633941012189639344172) (lf 100617059360931) (lf 100617059360931)) (node (lf 1843401) (lf 828743704423596040) (lf 1843401) (lf 1843401)) (node (lf 1007707) (lf 891803990382477350) (lf 1007707) (lf 1007707))) (node (node (lf 774698310208405636) (lf 1144050653250650123) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499315) (lf 9371981917422762115126) (lf 1499315) (lf 1499315)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (lf 3244321)) (node (node (lf 116558702747780) (lf 14630469718) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732417495893667069982) (lf 9372062998708729348180) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9371954918371161129118) (lf 7969714097152671875092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473749)) (node (node (lf 10671579287) (lf 9150638988642703196188) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 972862190162477082) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772434602) (lf 7969741122048971030554) (lf 15772434602) (lf 15772434602)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 981884780365135883) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1116987273641639980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 7305604282303086018568) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114579134) (lf 882806693443436586) (lf 17114579134) (lf 17114579134))) (node (node (lf 1302667) (lf 14227767336) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 1144019866924793920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350227) (lf 7453178237092054122508) (lf 122610379350227) (lf 122610379350227)) (lf 3391789)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833759) (lf 8634085152666482901082) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025179297) (lf 882806691967041556) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 123708011454623) (lf 1008906378532012072) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477229061188648968) (lf 1103490771497566246) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1007715) (lf 828753601639006240) (lf 1007715) (lf 1007715)) (lf 11543085067))) (node (node (node (lf 319495) (lf 116557561380948) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 864791189785149494) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510599237781) (lf 8191093033839028895752) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326217) (lf 972881985465417790) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 981894675970048072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 828753600296828940) (lf 6241869853) (lf 6241869853)) (lf 3408183)) (node (node (lf 88521223397517) (lf 8264916049926136627228) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 134700107522068) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7231844335302459260950) (lf 15772442787) (lf 15772442787)) (lf 3391851)) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 134704671424600) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7305658340891777351716) (lf 1728691) (lf 1728691)) (lf 15033491552)))) (node (node (node (node (lf 286731) (lf 1116978477548142603) (lf 286731) (lf 286731)) (node (lf 11544076420) (lf 7822239236948668891180) (lf 11544076420) (lf 11544076420)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 8191210142822503530532) (lf 16577781943) (lf 16577781943))) (node (node (lf 352267) (lf 1144034161180262490) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1053942375477067830) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 7969876220142187741192) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 8191327254005001420868) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 1117009263874195540) (lf 1581245) (lf 1581245)) (node (lf 105784551419033653416149022) (lf 7305586274501646270484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490121)) (node (node (lf 4228128799) (lf 9371900838335818137628) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 1103492968776024076) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040039) (lf 8191237156723686408214) (lf 2040039) (lf 2040039)) (lf 3424633))) (node (node (node (lf 1597579) (lf 981879282806915083) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 8486403088396713525292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159128375440) (lf 8191020976244990836744) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007229) (lf 891813892429758502) (lf 2007229) (lf 2007229))) (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 7822320312737077985344) (lf 1466515) (lf 1466515)) (node (lf 136354006204616) (lf 7010429357724455305228) (lf 136354006204616) (lf 136354006204616)) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 16643981398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575583) (lf 1117012562409111638) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051161) (lf 7969732111551181389844) (lf 53332690051161) (lf 53332690051161)) (lf 3178841)) (node (node (lf 14966579351) (lf 900814488306286632) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 134702523777060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 909828290133966874) (lf 69826438324327) (lf 69826438324327)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 954868679756480523) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 8634058105779951190060) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 6125039683181291503624) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 107764488110128) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 15435874344) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 9150566950839874437184) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7231844329804901122060) (lf 122610245066955) (lf 122610245066955)) (lf 3522861)) (node (node (lf 8043492070650799079562) (lf 139654620758136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 9371981937213971415130) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272225) (lf 7305766418486741418004) (lf 15101272225) (lf 15101272225)) (lf 3490145)) (node (node (lf 864779649745649808) (lf 954868679756480552) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 134701583302698) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 101165807566880) (lf 811059) (lf 811059)) (lf 12885426187))) (node (node (node (lf 1368199) (lf 1117009263874179083) (lf 1368199) (lf 1368199)) (node (lf 103365704237220) (lf 900819986804178998) (lf 103365704237220) (lf 103365704237220)) (node (lf 9003002018649834406036) (lf 7305658325498614562824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 972885284000301124) (lf 3293453) (lf 3293453))) (node (node (lf 1187977) (lf 123157516910646) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 1117002666804428872) (lf 136352328261814) (lf 136352328261814)) (node (lf 761941) (lf 828755799320117260) (lf 761941) (lf 761941)) (lf 3244351)) (node (node (lf 121506572230805) (lf 7822239228152575868956) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 23891558436) (lf 738672805482364950) (lf 23891558436) (lf 23891558436)) (lf 3539307)) (node (node (lf 12013854883) (lf 126450683002920) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 1103490773510832196) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023543) (lf 7010528450110397169700) (lf 2023543) (lf 2023543)) (lf 15704342535)))) (node (node (node (node (lf 548899) (lf 105557411561483) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 8486322023603420708908) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695943) (lf 7231754255613330292744) (lf 1695943) (lf 1695943)) (node (lf 25233924214) (lf 7969885242734605287460) (lf 25233924214) (lf 25233924214))) (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 35737416622121) (lf 8634058111277509328950) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 891787500392595464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 972886378545872966) (lf 3277083) (lf 3277083))) (node (node (lf 10182981046450943836164) (lf 139651399532616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559197) (lf 9150566961834990714964) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862875) (lf 7231817312605183361044) (lf 140202833862875) (lf 140202833862875)) (lf 3342667)) (node (node (lf 6375596059) (lf 1053928081825906716) (lf 6375596059) (lf 6375596059)) (node (lf 954873085387358340) (lf 1103490770289606676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16644882632) (lf 6125039693076896153626) (lf 16644882632) (lf 16644882632)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 1053936877918584843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8486457131592242069548) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 675614714117668872) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 101166210727974) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385035) (lf 119857237147676) (lf 385035) (lf 385035)) (node (lf 169328146415636) (lf 8043735284817523802176) (lf 169328146415636) (lf 169328146415636)) (node (lf 51133398212635) (lf 7969660049559096819724) (lf 51133398212635) (lf 51133398212635)) (lf 3457321)) (node (node (lf 100066162565254) (lf 128657491050586) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117039) (lf 1117015860944044118) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457348696) (lf 7969741118750436147220) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359067)) (node (node (lf 53330676293661) (lf 1008900880973791272) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 1103490771363348516) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 7969876230037792391194) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1105931))) (node (node (node (lf 11074117765) (lf 1144019866924613643) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 8634085127377715462188) (lf 15772016811) (lf 15772016811)) (node (lf 12544200348022960848916) (lf 7305631303900850290696) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3514795) (lf 12348932144) (lf 3514795) (lf 3514795))) (node (node (lf 7600842271574581133446) (lf 109962706092076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 9371981922920320254016) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 6125057699778824273932) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873)) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8634112177562782056544) (lf 106115691389089) (lf 106115691389089)) (node (lf 876643) (lf 7969885233938512265236) (lf 876643) (lf 876643)) (lf 3424613)) (node (node (lf 1008911880453079184) (lf 981894675969933352) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564270277) (lf 134702925594672) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 999900283084193824) (lf 2007267) (lf 2007267)) (lf 14227767307))) (node (node (node (lf 9740061023700435124228) (lf 123151745466379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103365704188044) (lf 8633977046484216512566) (lf 103365704188044) (lf 103365704188044)) (node (lf 52232775721031) (lf 891787497708060680) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 972886383511928902) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 139650191573046) (lf 1812111379) (lf 1812111379)) (node (lf 12819341483) (lf 8634058121173113978952) (lf 12819341483) (lf 12819341483)) (node (lf 14832853205) (lf 891789696731316236) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 121506840682637) (lf 7822284264148849655836) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 1103489669972656136) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 747680004737122326) (lf 1892455) (lf 1892455)) (lf 3260783)) (node (node (lf 1351717) (lf 1008926169741606952) (lf 1351717) (lf 1351717)) (node (lf 1053962173196812426) (lf 999906877670932548) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 855774093315014692) (lf 8121147447) (lf 8121147447)) (lf 16643981323)))) (node (node (node (node (lf 1204357) (lf 123151745089547) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 7379562415175108132908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 5903624711100845686792) (lf 14966972615) (lf 14966972615)) (node (lf 16711884985) (lf 8191327236412815376420) (lf 16711884985) (lf 16711884985))) (node (node (lf 80999653353768227677749252) (lf 1144037459110920203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681310224) (lf 8634085132875273601078) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691900407449987498056) (lf 5534689831825006821388) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3490077)) (node (node (lf 954848892909928580) (lf 126458065109076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211743) (lf 9371954912317672259668) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612319) (lf 6125039689778361270292) (lf 140202699612319) (lf 140202699612319)) (lf 3490125)) (node (node (lf 10805829787) (lf 9150566931048665137180) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 1103490770423824406) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355992209000575549482) (lf 7969714100451206758426) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 900819990092513334) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 981879282807259180) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698569923) (lf 7969669054559328321544) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 7969885243834116915238) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187975) (lf 139648446742556) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 981890277923536960) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 6125012663782550487052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244331)) (node (node (lf 85232590831888008332066826) (lf 128657893703776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325175) (lf 1117021358502264918) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401323098144) (lf 891794094777827348) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3490139)) (node (node (lf 10625756967207516225552) (lf 1144008871808172072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 134702523793446) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007735) (lf 738678303040503840) (lf 1007735) (lf 1007735)) (lf 10469212171))) (node (node (node (lf 13221798021) (lf 981894679258415176) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 9150638997438796218412) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 828752500516749320) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211529) (lf 999906875724562480) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 8043735289215570313288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 7305649320498383061004) (lf 1810525) (lf 1810525)) (lf 3473717)) (node (node (lf 10478164982626875817996) (lf 1035913683047612444) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115624272032) (lf 9372063005305799114848) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181459523) (lf 7010456384819777716246) (lf 7181459523) (lf 7181459523)) (lf 3359079)) (node (node (lf 2886000675) (lf 981901273039798312) (lf 2886000675) (lf 2886000675)) (node (lf 1777865) (lf 134705073340464) (lf 1777865) (lf 1777865)) (node (lf 2023635) (lf 8191237162221244547104) (lf 2023635) (lf 2023635)) (lf 1138774))) (node (node (node (lf 79174032212100) (lf 136347495612427) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 8265096208204882935862) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 891813890416492552) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 118759604731992) (lf 3195157) (lf 3195157))) (node (node (lf 10403094675) (lf 119859653066816) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 8634085142770878251080) (lf 12819259563) (lf 12819259563)) (node (lf 14832803997) (lf 101164465897484) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 8117288054694580748428) (lf 8265042150715703230492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1103503963624030216) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 882806692101259286) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3482023)) (node (node (lf 335909) (lf 1035951066443415592) (lf 335909) (lf 335909)) (node (lf 6241689613) (lf 1103503967784779846) (lf 6241689613) (lf 6241689613)) (node (lf 7986798679) (lf 855785095276511268) (lf 7986798679) (lf 7986798679)) (lf 819740897712504843))))) (node (node (node (node (node (lf 286725) (lf 981870486713761803) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 1117021358502264872) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 118755511091288) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 101166076510244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 1008926169741606923) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 981884780365398070) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 7305766411889671651336) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 7969885260326791331908) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (node (lf 104466222497946) (lf 1008922871206690900) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825498701911) (lf 909804097925365772) (lf 69825498701911) (lf 69825498701911)) (lf 3342663)) (node (node (lf 1302559) (lf 8486457122796149047324) (lf 1302559) (lf 1302559)) (node (lf 696389) (lf 1103475376589717516) (lf 696389) (lf 696389)) (node (lf 16577781959) (lf 8191210135125922136086) (lf 16577781959) (lf 16577781959)) (lf 3252619))) (node (node (node (lf 1597575) (lf 954857684640038923) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 7822320301741961707564) (lf 127005338427555) (lf 127005338427555)) (node (lf 15101141137) (lf 7231790284410349322248) (lf 15101141137) (lf 15101141137)) (node (lf 1007709) (lf 972868784883105830) (lf 1007709) (lf 1007709))) (node (node (lf 774704907479523466) (lf 10469310492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388643) (lf 9150639002936354357302) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554312) (lf 6272559594774731063308) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 15033172054) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719620923834398) (lf 1008926169741606998) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1144037465621381278) (lf 828752501322055700) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490133)) (node (node (lf 12819095707) (lf 9371999917527620468764) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1103490771094913056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772237994) (lf 909811792090628122) (lf 15772237994) (lf 15772237994)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1008906378532012043) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 1144008871808516140) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 46734814781461) (lf 7453178234893030866952) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))) (node (node (lf 1695883) (lf 704552) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 8265123235300205346880) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350219) (lf 7969687071156861091852) (lf 122610379350219) (lf 122610379350219)) (lf 3440941)) (node (node (lf 14698127515) (lf 139653412798566) (lf 14698127515) (lf 14698127515)) (node (lf 9371810785588483047582) (lf 9150593986731289870426) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321377) (lf 891813891221798932) (lf 15101321377) (lf 15101321377)) (lf 3342687)) (node (node (lf 123705863938193) (lf 1035927976698888232) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 1103500667102363686) (lf 13490512069) (lf 13490512069)) (node (lf 1007699) (lf 7305658338692754096160) (lf 1007699) (lf 1007699)) (lf 12214919222))) (node (node (node (lf 581639) (lf 981901273039798283) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 8265006136212335362102) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307415701) (lf 738665113061720072) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 999903583229689918) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 116560447045686) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 1008916274136924232) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 7305658327697637818380) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 121506840682651) (lf 8486276978811053899804) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570601027) (lf 16443179131) (lf 5570601027) (lf 5570601027)) (node (lf 1053968771877191842) (lf 7305631311597431685142) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3441003)) (node (node (lf 12013838499) (lf 1144030862041055272) (lf 12013838499) (lf 12013838499)) (node (lf 7181393995) (lf 122058139721822) (lf 7181393995) (lf 7181393995)) (node (lf 1108019663920054450) (lf 7969741127546529169444) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 15033171979)))) (node (node (node (node (lf 548875) (lf 1144000075715018763) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 819749695953223724) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 7305793448880598712356) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 614411) (lf 1144034160575987723) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 1116992771199778870) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 882780301137838088) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 972885279034245188) (lf 3162395) (lf 3162395))) (node (node (lf 1946329107) (lf 126457259802696) (lf 1946329107) (lf 1946329107)) (node (lf 1548461) (lf 1144030862041071700) (lf 1548461) (lf 1548461)) (node (lf 105785658228184424664121374) (lf 7969669061156398088212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162443)) (node (node (lf 6375612447) (lf 981870486714236956) (lf 6375612447) (lf 6375612447)) (node (lf 116561655931074) (lf 1103475377126588436) (lf 116561655931074) (lf 116561655931074)) (node (lf 1892553) (lf 7969885235038023893014) (lf 1892553) (lf 1892553)) (lf 3449251))) (node (node (node (lf 1335443) (lf 1008900880973791239) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 954857684774584364) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 909828290939273254) (lf 1810621) (lf 1810621))) (node (node (lf 385041) (lf 109961632350236) (lf 385041) (lf 385041)) (node (lf 3422855189) (lf 900825484362317888) (lf 3422855189) (lf 3422855189)) (node (lf 136354476007624) (lf 7231790286609372577804) (lf 136354476007624) (lf 136354476007624)) (lf 3309863)) (node (node (lf 819742003734659206) (lf 17046683734) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 1144034160575987798) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 828753600833699860) (lf 53332690051105) (lf 53332690051105)) (lf 3227993)) (node (node (lf 14966841503) (lf 954857684640038952) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 101166076616740) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076833839) (lf 7453340374375221149722) (lf 61030076833839) (lf 61030076833839)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 981890277923356683) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 9150566939844758159404) (lf 11611234467) (lf 11611234467)) (node (lf 51132995510293) (lf 720650710391455752) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293443) (lf 108863999754288) (lf 3293443) (lf 3293443))) (node (node (lf 1433759) (lf 15704342568) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 9371927879724791709760) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 7305631306099873546252) (lf 122610245066907) (lf 122610245066907)) (lf 3178801)) (node (node (lf 1286173) (lf 774704900767809564) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 9150639022727563657306) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764448) (lf 7305793440084505690132) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3514795)) (node (node (lf 1008894837821505680) (lf 1035933474257109032) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646791) (lf 1103489672254357546) (lf 1646791) (lf 1646791)) (node (lf 679987) (lf 891800691847594016) (lf 679987) (lf 679987)) (lf 13422878792))) (node (node (node (lf 1630343) (lf 1117009265149542484) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 8043681236124437119030) (lf 95119165653132) (lf 95119165653132)) (node (lf 9002984002601856041108) (lf 7969741112153366380552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 999906881764573252) (lf 3162383) (lf 3162383))) (node (node (lf 1319057) (lf 126456051843126) (lf 1319057) (lf 1319057)) (node (lf 16644513974) (lf 1144024264971305032) (lf 16644513974) (lf 16644513974)) (node (lf 6241820701) (lf 7453250294686092181516) (lf 6241820701) (lf 6241820701)) (lf 3309887)) (node (node (lf 121506572230797) (lf 8264961085922410414108) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 1103473177297993736) (lf 14161584323) (lf 14161584323)) (node (lf 195719646969892) (lf 828752501456273430) (lf 195719646969892) (lf 195719646969892)) (lf 3162479)) (node (node (lf 15235080355) (lf 128649974693928) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1103492972534120516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 7305676355290286866468) (lf 8523817079) (lf 8523817079)) (lf 15704580202)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870016523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 8633895976193365557292) (lf 56628003282983) (lf 56628003282983)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (node (lf 206716307161176) (lf 8191246171619522560036) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1663115) (lf 1117015860944044043) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 9150566945342316298294) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 7969903241739952013320) (lf 66526963769417) (lf 66526963769417)) (lf 3375389)) (node (node (lf 117108525670547) (lf 14227783764) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 9371927890719907987540) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 7305604288900155785236) (lf 140202833862863) (lf 140202833862863)) (lf 3375437)) (node (node (lf 4228112407) (lf 1116978477548617756) (lf 4228112407) (lf 4228112407)) (node (lf 116561454579844) (lf 972858891627593748) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 7231844337501482516506) (lf 1925227) (lf 1925227)) (lf 3187075))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 8634031084182186917932) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 828744803935240200) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529118) (lf 7305793449980110340134) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (node (lf 20669825044) (lf 8265096213702441074752) (lf 20669825044) (lf 20669825044)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (lf 3522857)) (node (node (lf 819742003734659206) (lf 136354072559706) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117023) (lf 1144037459110920278) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517664) (lf 7453250299084138692628) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391835)) (node (node (lf 53330676293649) (lf 1035922479140667432) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 1103500666968145956) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538449985582) (lf 7969885237237047148570) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 100064618266635))) (node (node (node (lf 13221601413) (lf 954873077803057159) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 9150593961442522431532) (lf 15771984035) (lf 15771984035)) (node (lf 12544200349672429617172) (lf 7969714090555602108424) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3547567) (lf 972881979022753840) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9150639008433912496192) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867162) (lf 6272631652368769122316) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375413)) (node (node (lf 18143888187405) (lf 85767678656540) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 9371981940512506298464) (lf 106115557171361) (lf 106115557171361)) (node (lf 811075) (lf 8191246162823429537812) (lf 811075) (lf 811075)) (lf 3457381)) (node (node (lf 1008911880453062800) (lf 1008916274136809512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1646789) (lf 134703328297008) (lf 1646789) (lf 1646789)) (node (lf 2007251) (lf 7305766425083811184672) (lf 2007251) (lf 2007251)) (lf 14228217940))) (node (node (node (lf 9740205138888510980100) (lf 123154631229526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 9371846809433940754486) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 972852292208689160) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 999907981276201030) (lf 3293455) (lf 3293455))) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (node (lf 12819341467) (lf 9150566955237920948296) (lf 12819341467) (lf 12819341467)) (node (lf 14832853149) (lf 909804095509233676) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 103914386137229) (lf 7822320292945868685340) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 1103490769484300296) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 828753600967917590) (lf 61029808365607) (lf 61029808365607)) (lf 3285391)) (node (node (lf 303139) (lf 1035947767908483112) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 134703328641092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800679) (lf 882795691481890852) (lf 8523800679) (lf 8523800679)) (lf 16644137080)))) (node (node (node (node (lf 1335429) (lf 128652189450280) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 7822284272944942678060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101190345) (lf 6051198663690790535176) (lf 15101190345) (lf 15101190345)) (node (lf 1121531563521802424) (lf 972867686848200740) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 95118293082253) (lf 1117019160485757030) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 123709622493385) (lf 5682263784414951669772) (lf 123709622493385) (lf 123709622493385)) (lf 3522845)) (node (node (lf 116558702747794) (lf 128657088397396) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956087) (lf 8634112170965712289876) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621479630) (lf 828750302298767380) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375445)) (node (node (lf 10805829783) (lf 8634085118581622439964) (lf 10805829783) (lf 10805829783)) (node (lf 47834058006599) (lf 1103500666028621846) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355992207350703931434) (lf 7453223280784909303834) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 954863182198259723) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 1008900880974135340) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569875) (lf 8191029983444245594120) (lf 14698569875) (lf 14698569875)) (node (lf 17114775774) (lf 8191327237512327004198) (lf 17114775774) (lf 17114775774))) (node (node (lf 1302673) (lf 11543085096) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 1008911876090413120) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 6272586616372495335436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309867)) (node (node (lf 10404368998033136959498) (lf 136354475212896) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325167) (lf 1144042956669141078) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 909808493555744788) (lf 15101321437) (lf 15101321437)) (lf 3539291)) (node (node (lf 10625756967207516209168) (lf 900819985864507432) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1477229061188665412) (lf 1103486373450989606) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 974947) (lf 828752502127362080) (lf 974947) (lf 974947)) (lf 1105960))) (node (node (node (lf 1105927) (lf 1008916276754251848) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 9371999926323713490988) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 7231862342004387381256) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227913) (lf 972886377069330480) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 8265096218100487585864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 7453223273088327909388) (lf 6510321755) (lf 6510321755)) (lf 3506485)) (node (node (lf 10478164980977407000588) (lf 7379472334386467536924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115490054304) (lf 9150639029324633423974) (lf 106115490054304) (lf 106115490054304)) (node (lf 7181459491) (lf 7305604289999667413014) (lf 7181459491) (lf 7181459491)) (lf 3408231)) (node (node (lf 3422871587) (lf 1008922871206674472) (lf 3422871587) (lf 3422871587)) (node (lf 14564270217) (lf 16442572848) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 7969885240535582031904) (lf 2023603) (lf 2023603)) (lf 14630469639))) (node (node (node (lf 900799099506311300) (lf 136348770959446) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8486457137089800208438) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 909828288926007304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 7305793463174249873470) (lf 3227925) (lf 3227925))) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (node (lf 12819194011) (lf 9150593976835685220424) (lf 12819194011) (lf 12819194011)) (node (lf 1008927827197329564) (lf 7305766414088694906892) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211591)) (node (node (lf 8117414157133615939732) (lf 8486403079600620503068) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 1103463281961631756) (lf 565315) (lf 565315)) (node (lf 13208400242012121219110) (lf 891813891356016662) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359091)) (node (node (lf 368677) (lf 1053965465221333032) (lf 368677) (lf 368677)) (node (lf 182525104832580) (lf 972888578441543754) (lf 182525104832580) (lf 182525104832580)) (node (lf 7986798647) (lf 882806693040783396) (lf 7986798647) (lf 7986798647)) (lf 864776894657298443))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 548869) (lf 548869)) (node (lf 11074289796) (lf 1144042956669141032) (lf 11074289796) (lf 11074289796)) (node (lf 6375989323) (lf 5460866824533992112136) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 7305766427282834440228) (lf 17114783975) (lf 17114783975))) (node (node (lf 106507) (lf 1053962166686400523) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1008906378532274230) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 7969849198544423469064) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 8191246189211708604484) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 13422477384) (lf 12013756563) (lf 12013756563)) (node (lf 103366039781530) (lf 1035944469373567060) (lf 103366039781530) (lf 103366039781530)) (node (lf 52232909938767) (lf 828744804740546580) (lf 52232909938767) (lf 52232909938767)) (lf 3408201)) (node (node (lf 2214846491) (lf 8634031075386093895708) (lf 2214846491) (lf 2214846491)) (node (lf 5704818693) (lf 134699570036748) (lf 5704818693) (lf 5704818693)) (node (lf 15503777959) (lf 7305793441184017317910) (lf 15503777959) (lf 15503777959)) (lf 3375481))) (node (node (node (lf 1204363) (lf 94567060389932) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 900814489246040108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646737) (lf 7305577260705321746440) (lf 1646737) (lf 1646737)) (node (lf 25502367836) (lf 855785095410728998) (lf 25502367836) (lf 25502367836))) (node (node (lf 774704907278172292) (lf 94568469331996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 9371999931821271629878) (lf 12282388627) (lf 12282388627)) (node (lf 123159866671304) (lf 666609713886167052) (lf 123159866671304) (lf 123159866671304)) (lf 3162407)) (node (node (lf 10256777031044682629126) (lf 15435874390) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575607) (lf 1035947767908483158) (lf 12953575607) (lf 12953575607)) (node (lf 1144036915530023070) (lf 7231862348601457147924) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3539285)) (node (node (lf 14966579355) (lf 819749693805658152) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1103475378200330276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 882806692369694746) (lf 129207784521898) (lf 129207784521898)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1035927978913873974) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 8265123224305089069100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133264076869) (lf 7969687068957837836296) (lf 51133264076869) (lf 51133264076869)) (node (lf 3195139) (lf 7969876238833885413418) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 14630469672) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 8486484164185122619456) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 6125039685380314759180) (lf 122610379350171) (lf 122610379350171)) (lf 3457325)) (node (node (lf 14698143899) (lf 136355146301546) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 9371954915616207143002) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 972878684514615316) (lf 15101305049) (lf 15101305049)) (lf 3408225)) (node (node (lf 123708011454621) (lf 1116992771199516712) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512069) (lf 972868787232243750) (lf 13490512069) (lf 13490512069)) (node (lf 1007667) (lf 7969741125347505913888) (lf 1007667) (lf 1007667)) (lf 12214255627))) (node (node (node (lf 1122439) (lf 1008922874092453972) (lf 1122439) (lf 1122439)) (node (lf 1351106279510409228) (lf 8633941017687197483062) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510330671253) (lf 828753600028393480) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 891820490707484740) (lf 3195149) (lf 3195149))) (node (node (lf 1187981) (lf 12214517814) (lf 1187981) (lf 1187981)) (node (lf 12886417590) (lf 1035937872303800392) (lf 12886417590) (lf 12886417590)) (node (lf 794717) (lf 7453232280287582666764) (lf 794717) (lf 794717)) (lf 3522871)) (node (node (lf 86322065875085) (lf 8633850931400998748188) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 134704670924888) (lf 5033746499) (lf 5033746499)) (node (lf 6644342821) (lf 8191075027137100775446) (lf 6644342821) (lf 6644342821)) (lf 3457387)) (node (node (lf 15235063971) (lf 119852807929896) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1103500668712976446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 765702099828031524) (lf 2040053) (lf 2040053)) (lf 15436144742)))) (node (node (node (node (lf 286739) (lf 94560953106443) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 8043600165833586163756) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7969876235535350530084) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1144014369366655030) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 7969885227341442498568) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 7969903275824812474438) (lf 3195163) (lf 3195163))) (node (node (lf 5704425491) (lf 128656283091016) (lf 5704425491) (lf 5704425491)) (node (lf 1548445) (lf 8265123246295321624660) (lf 1548445) (lf 1548445)) (node (lf 105785658223678075989245982) (lf 8191029990041315360788) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195211)) (node (node (lf 2080595991) (lf 1008892084881113116) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 101165002874900) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711999689) (lf 8191246163922941165590) (lf 16711999689) (lf 16711999689)) (lf 3473785))) (node (node (node (lf 1597587) (lf 1008900880973791243) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8043735273822407524396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 6051207670890045292552) (lf 5839167571) (lf 5839167571)) (node (lf 16376365244) (lf 972878685722574886) (lf 16376365244) (lf 16376365244))) (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (node (lf 20669939748) (lf 8043681241621995257920) (lf 20669939748) (lf 20669939748)) (node (lf 1117015867454554312) (lf 7305577262904345001996) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326247)) (node (node (lf 86871553228934) (lf 123159932829786) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691372703) (lf 1035951066443415638) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 7231871355800711905300) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 1318945) (lf 94563771711528) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 1103486373316771876) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438291535) (lf 8191210137324945391642) (lf 69826438291535) (lf 69826438291535)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 1008911876090232843) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 9371927868729675431980) (lf 129204227498147) (lf 129204227498147)) (node (lf 12544200349672429731908) (lf 828750301493461000) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3318163) (lf 118759604551728) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 16643981352) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 7453205258689818394636) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 18143888236565) (lf 819740897712603164) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 9371999951612480929882) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 7969876226739257507860) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 1008911880453079196) (lf 954873077803057192) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512009) (lf 972870986255499306) (lf 13490512009) (lf 13490512009)) (node (lf 13651140118577370775602) (lf 882806692772347936) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 13422362635))) (node (node (node (lf 1122313) (lf 1144030862041055243) (lf 1122313) (lf 1122313)) (node (lf 103365704237196) (lf 8265042165009354391606) (lf 103365704237196) (lf 103365704237196)) (node (lf 9003002017000365523092) (lf 101164196954120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 107764488454212) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8265123239698251857992) (lf 136352328261814) (lf 136352328261814)) (node (lf 761885) (lf 7969759128750899150860) (lf 761885) (lf 761885)) (lf 3350935)) (node (node (lf 103914654638229) (lf 8486322014807327686684) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235326147) (lf 134699301601288) (lf 15235326147) (lf 15235326147)) (node (lf 195719646969892) (lf 7010501420816051503126) (lf 195719646969892) (lf 195719646969892)) (lf 3211631)) (node (node (lf 12013887651) (lf 136347495612456) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576127045770) (lf 1103500669115629636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147495) (lf 7969759141945038684196) (lf 8121147495) (lf 8121147495)) (lf 15704612970)))) (node (node (node (node (lf 1106053) (lf 9060401192) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 9150404810258172526636) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 7969624018563054534664) (lf 13893198023) (lf 13893198023)) (node (lf 25233924184) (lf 891802893555384356) (lf 25233924184) (lf 25233924184))) (node (node (lf 1155085) (lf 1117015862219309152) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 9371927874227233570870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438565960) (lf 8191327221019652587528) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3391773)) (node (node (lf 117108525670533) (lf 119860995244116) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 8634085149367948017748) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 7453178241490100633620) (lf 140202833862815) (lf 140202833862815)) (lf 3391821)) (node (node (lf 6375596055) (lf 1144000075715493916) (lf 6375596055) (lf 6375596055)) (node (lf 116561655931012) (lf 101165137092630) (lf 116561655931012) (lf 116561655931012)) (node (lf 61030076604459) (lf 7305631313796454940698) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 872488965) (lf 864791193073483830) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 7231799291609604079624) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 7969876236634862157862) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590002182) (lf 128653330300956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8634031095177303195712) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 666609718046916620) (lf 50033349713947) (lf 50033349713947)) (lf 3162411)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1053968763756265558) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348640) (lf 101165002260500) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440987)) (node (node (lf 10625612834976808796176) (lf 1053936877918584872) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 972867687720615972) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 8191264180520473935898) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060401163))) (node (node (node (lf 11074183301) (lf 954873081225707592) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 9371954890327439704108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237843) (lf 6125057697579801018376) (lf 121510599237843) (lf 121510599237843)) (node (lf 3383707) (lf 891820483057057840) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 11543429164) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 9371999937318829768768) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253801626) (lf 828752500785184780) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391797)) (node (node (lf 51129505521677) (lf 981870486713860124) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624304824) (lf 9150639026026098540640) (lf 106115624304824) (lf 106115624304824)) (node (lf 811043) (lf 8191327227616722354196) (lf 811043) (lf 811043)) (lf 3506533)) (node (node (lf 2617548835) (lf 1053952271081603112) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 134703462531120) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 7305793446681575456800) (lf 2007219) (lf 2007219)) (lf 1106006))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726550) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 954863182332723254) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 855785093397463048) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 108864000081990) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (node (lf 12685041819) (lf 9371927884122838220872) (lf 12685041819) (lf 12685041819)) (node (lf 15101305045) (lf 972854491231944716) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 121506572181645) (lf 900805693153017884) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 891787501265010696) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 7305658333195195957270) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 3020234789) (lf 1117012562409111592) (lf 3020234789) (lf 3020234789)) (node (lf 6241738821) (lf 1103500669249847366) (lf 6241738821) (lf 6241738821)) (node (lf 8523800663) (lf 891802890870849572) (lf 8523800663) (lf 8523800663)) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 136347495235595) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 864785692227010604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695945) (lf 6124985639985762959368) (lf 1695945) (lf 1695945)) (node (lf 1040507) (lf 828755801064947750) (lf 1040507) (lf 1040507))) (node (node (lf 6346382602072256233604) (lf 1117021358502264843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 450611) (lf 9371954895824997842998) (lf 450611) (lf 450611)) (node (lf 136904298930389) (lf 5903624713299868942348) (lf 136904298930389) (lf 136904298930389)) (lf 3178785)) (node (node (lf 116558232961156) (lf 136353669906516) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956079) (lf 9150639019429028773972) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 7231844334202947633172) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391829)) (node (node (lf 12819112095) (lf 9150593952646429409308) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 1103472078994309146) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 828753601236353050) (lf 129207851638955) (lf 129207851638955)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 100064618528822) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1035922479141011500) (lf 1400875) (lf 1400875)) (node (lf 981901281160872082) (lf 5903651732698609958920) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114775742) (lf 101166478655530) (lf 17114775742) (lf 17114775742))) (node (node (lf 1433745) (lf 12885426216) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1053947873035206720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 7231817308207136849932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326251)) (node (node (lf 10671595675) (lf 139653010145376) (lf 10671595675) (lf 10671595675)) (node (lf 17114325151) (lf 1144050653250650198) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212065) (lf 972858889278455828) (lf 123710025212065) (lf 123710025212065)) (lf 3211615)) (node (node (lf 106113677910173) (lf 954863182198259752) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477220814650114056) (lf 1103489671985922086) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974931) (lf 7969732118148251156512) (lf 974931) (lf 974931)) (lf 327691))) (node (node (node (lf 73735) (lf 1053952271081603083) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 9372062976718496792620) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 7305649318299359805448) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 882809992917844030) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 128654404042796) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8634031099575349706824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 7969732107153134878732) (lf 6241869909) (lf 6241869909)) (lf 3522869)) (node (node (lf 10478164982626875768844) (lf 7822194192156302082076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 9371999958209550696550) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 8191048005539336503318) (lf 15772475619) (lf 15772475619)) (lf 3424615)) (node (node (lf 6644097059) (lf 1035944469373550632) (lf 6644097059) (lf 6644097059)) (node (lf 1646729) (lf 134703463465030) (lf 1646729) (lf 1646729)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795)) (lf 14630838362))) (node (node (node (lf 900799099506311300) (lf 139646433148935) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 8634031089679745056822) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 972878683709308936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 7969876249829001691198) (lf 3277077) (lf 3277077))) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (node (lf 12013887643) (lf 9371954905720602493000) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 7453340366678639755276) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 8117414157133615939724) (lf 8633977032190565351452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5704851525) (lf 1103466580496564236) (lf 5704851525) (lf 5704851525)) (node (lf 13208400238163494748198) (lf 972878684648833046) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391859)) (node (node (lf 303109) (lf 1117015860944044072) (lf 303109) (lf 303109)) (node (lf 1495245658788495372) (lf 1103503968992739416) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7986667575) (lf 891813892295540772) (lf 7986667575) (lf 7986667575)) (lf 900805692213133323))))))
set_option maxRecDepth 524288 in
private def p28487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e60bd862d02f1355e2a28d569fd3150c0e743b180da0ec27f3c6850dd53f9630d84ac9fc7150c0d085248ddb1d0c3764fe18c5a0d5a7efc50514751c4e37787128d1b1e54346420b841608827eec0f102493f6e0fd8eb09fb306740694673817a030429344b78bf23aca259c4b709663aca05bc673016d3d4e02480671ea53f5e2198eb69fab1054069407b8046007403d467f8eea19fa7e9c259052d3f461a481b69f9f1bec32c4fcd8d1e1bf21f8c09507e13f1603583cd1f893f061b38fc09ed33da405b4fcb8dfa1c3e3cb870e8cdb017c05b866d0f2a196403b80051f793dae05b8f6b024d0fd604a83f49f93105429346ad85761ab27e3c5ff1d650fc620883f08ceb02dc33a87430eee16da338c0b70ce2197403b4fc58b0e0eba7e1c54b085519de33b80b69f83165c1f34fbf8cda02da7dec20b04391dfe3ce877f0b9d3eee1b48465071d3ee602f8233007601ca368c65d0da13ede294842a9f6b037411a82790d590a6e1a4829a9ea318cc2db46ad80be3ddc3a186ad0436003c0028f509eef017c33086891eed3da67b4821e9f671a143484f57802a02dc7ab86468d7b1d0c35e4fb181f23eba098c06902613ebe03481ab025d3eae03480f91f553eb60348fab833a04ba382c6ef0e0909a6029826903c60802337c66f016d3ea60f08f5e8cd3017c06b809b00ea19743344fa789ba10cc28084ba8483022c1204fa5852a0d3a753c06700963a9a1d4c06d08260da41d4466b8d7a1d0c3354fa38f161bca7d0c7891f2d3e7e48e8111116d3e763098f9b8c4e1e243ce879a8d671dec3594f9980d203e40984f019e0214d27cbc5ed0c253e563d587358f3a1cd27c9c5f30c251e2e3c6878a9f2319d405b471f8f3a1c7a31cc5f70a0a18e27c7c5511d611e9e3d487a71e5519ee33d87970cb53e362188eb28d6f1e5435b43e1809a0f827c5c06701d60f7c04146a98f0a1aa27c4c6a30cbb1e1432e413380d204ca7c0c063046a3e027c3c061016e3dac0954f8581da152c0e94f83812a0fc2793cf270c25028e04780a280fb012c03e4f81807201ca333c7970ccd3ace2e786271d661df232bc6570c713dee2b58f478b9e3d1c3a746b98f2e1ae27b4cf690d511a9e0e3835c8c9f018c7bd464581b6098414b40078d4e1ab4322864f0cb21c0c0034f7f8ce202da003c00700ed1bfe3c286fe9efb1ab43a187029ef7076c10e4f7986ce11f41d34f7780e6000c0924f75809a3b3a7b9c04b00f53dc604a8f6f8822034a7b6cf6b016d3d9e7b380b68d0b1e143424f6b8d0a3da63c286709ecf19cc2c281249ecb02dc33a82990da7193c3694007800e0e8a340c7950d013d8e030803b01ba3d860398f41816e3d0432c4f5f851e01ac16382268d271dd43494f5d878a0e42050c08f01413d367a686a69eb7063c0924f598f2a1a9a347c7970d1d1bee3ca86fa9eaf1e5c3374f558d3e06e27a9c0e300f51aae07c812c8d0f1a1c3ba86aa9ea304940398f4f8d023d363ca86589e971a847a4c7970cf53d1e3d4877c9e8b193c3564f438f561d8e3ce876284171ab405b864f0ce9080e101801d04153d063ca866c9e7f01ac14781e1044d020603380809e7b119408f4f3b80d60a3c0f082289e7317c45224ea59d4a184279bc06d06d20eb279ac01f00620802760c04f1d813cce31b86578f4e195c3ccc7990c4d3a9e074807a8dcf17b475346558caa1b9a798c1eb03da1792329c4510e4a185432987909e5f139c2994f2d8bde1842795c5ed1e353ca61588f278f121b5e3ce86d69e4b1e2430a46518ca21e2c3084f2381a21492790c6050bce0b9430e4f1f8bf218e2370c7a90dc13c760d9834c9e37187c31c46d98db20d3432886f29e331e9c3d486d49e2f0ac476ec6271dba1b6278ac217057d1e063c085ce9e271a64390c78d0e411cce39987a90d293c46300863e9e1f1c74786c7a90e651ca63d487289e170c0c18282a904ad3c263c686d89e0f0a2c12b4f058c223c0e2998f018f161e343a44eff8bf20c7415f4efd890a3bee217844e9df3006c017838e83cb07940f183069def0cb418143e180ce0f840404ef581fa0462765c3711d953bce07c81189de3046401682069ddf0c341834eed817a030428f432584f60a6419286cd0dd31e543744eeb862218ba774c0c1019e0732773c06d075101f603380e900f93b9638085858eea1a1a2c0c3ab0b0216142f24ee3818a032c0194ee18ae23b7e31387531dbb1e343cf4edb83ca079c2f24ed980da105c1d44ed78c02147276ac61b095d3b4e03380ed07ba01f26abc4151da1343e6ab8d0f08ee3552768c1a10a3d075607c811a839f075405e81ce9d9f019c1ef807e9d9b179c300861c9d7f019c75f4ecb812a105c1f64ec98a9218ba763c53d0c5d3b160d081cd0a7e18ba75ec09506d63af2761c4130a4301b41e283690755147629080cf0a393b0603380eb1d7f0f5c03e4ebd88220fb275dc413079e0ea275cc62706961e6c3ce86f09d6f138431183e509723ad631387331d671ea43cc4eb18c263abe2b58ead8f121d463ce87509d57189c363877b0f413aa631184e107ca12fa212c4dd0975107620e842501a53a9e30986371d4b1e1c751c7a90f4d3a86084814a9d3f17cc30a4e9d886e10e40194e9b8c2a17041574e9983d20a2c1174e9789ba188c280843309713a56244839f0779) (ReplayFast.packedGroup 6 0x427a260c5090981434e21a846ea1a305140c050cf853e0c7416050cd8f061d9c2ce46c18ec21b02865c5cd056143261288eeea18f121c32950c58bae18ba859c4f52165430e34d879ea1831c7c28287470a6542fe1bd8468a17b140c25e50bb8e42114285cc5ed0c29424e2749092a16f10d426950b5861a18ba844c4df211142ce0a284d4838b3e8c1a641c1838a070406950b182220572857c6cb04c942b62439096a1571d9c3c150a9862e0d32853c2510b45429631385bb0c29428e1288300a143422439c8719213f0e141ff509d865a18fa84dc7190e714266046808b2115425e7cd8614a12b18ec18150938112021c848c1b302b519467d386510e6d423e20a908d8852034a845c5530b39422621884be8e07018c38186ff1e8a3dfc005821ca10f0234204874ca10b023c07280d2a107006c1005029836e40a404d508180aa02826d7c057040d356e6ad818f2101356e8418d5b032e36ba841c195032206646af5081832606446c2507f87463f3c03b507d834203b47ea507b80c211f43ca8ee50255199601f806101b241e43c286810cc941e60aa809aa0ef09ec1a48322a0eb157c2d0507384f60d247c886ed064541c627c8182a0df00f41db83a31f9e01d272bce591cba0eec72b4e59876e0ee472c506d89e2052c00d80a0a0d7024428a851301a600840a55069899a3a82833c09b205206e275fc04f1d7d41960ca82bb0249418e1c8839507b213cc235506180aa028a82fc3dd010541760d4812e9fdb158c7f6505b882a149282cc6310a4d415e2b285e4a0ab13ec317505386ea0dcc2f2505182e60282827c3df0105413608f84fb02fd412e23a8126a09310c425c4f4d83ae3ee47a6821aa08f00b408c5045856e04ca821c1ab0269410626e877c9fb301a47ec503f819a072a81ec2831efd40ee068842aa073005c050503780a2028276ac54b1da940d60c88138a067067c0e55031868a0a8c183502f862a09c2816c32b01a540ae1b083a0a053199c350502786da0e4a812c4eb0c4d106e20d83b0a047106c1d7502183520b8280fcf89037140761b4901b88363b9a80cceb51d2d405e346813a9efb197433e86851efa01d2335c0e102aa00fc12e866a9f7701647dd5015879a3b9a809c4131dcd404615786d70de20d2a807c68704414036209842aa01705d4317417781ce05dc050500980620e42803c5e70c5d401623e812a9eab1d347aa50038896044a7d9c1271f6604ea33fc67f0c9540060118200848f076c35b82469fff014c0504ffd9db608227fdc64d0da93fe602480a082e305c404f4ff79dbe15ba7fac0e501453fce78684b89fbb06a40994fc180a63efe07380a09f7b039c0514fb580a2029a335c09b0cd6090a7bec113090a049a7bcc6271ee71bdc1a64f6982e205cc317436d86de0db42f24f6380e63d3c7ad4f51857e1b8436a4f1f80963b3a778c0ed08551ea638d879e85c303e409742d985b2177417047a59efa0e8a3d1c40f1ea11e860318fbc8f3b018c7b446578c3e195a2c0c06d0b01001e03280068f3706247b1429b84f60a6a3cbc08d1f811e562038f788cd3021c33446e78c3e1b9a3c6c0571de11e160c48fdc8f0306247da477b80ae08023bcc61f1e3d01de02f807680e7017c039407580be01d203cc05f00f11676310859c8b3718842cd45998c421662260c623098112f631184bc8973188c25c4139811204e210dc0630435090e04582428277022409d413d811204f21d1c0650745026e043809a874301941d043a780ca0e9a1d2c065074908860318220843b018c10e421f80c6087a095c0610255049e030812682530184094412580c20492123c08b048d0f9e04683e68c6b187c31a44bf8c4612fa25dc6230975109631184248c6f187c31b4245811609123bbc0691ee51dd63c687808ebf1e343af46e58f1a1b923a9c78d0ea51db63ce879a8e2f1e7438b46c38f3a1b0a34bc79d0d2d19263c286488e5b1e14396467d8f0a19f23a6c7951f7d1c363ca876c8df31e5438646f78df21bda36fc6f90dbd1b2e37c86ca8d6b1be435a469d8df21a723a5c74d0e951cee3a6873a8e4b1d34392471b8e9a1c6a385c74d0e151a6e3a6869a8ecf1dec3b347198ef61c62384c77b0e111d563bd87548c9b1ea432647618f521d823adc7a90eb51bbe37787788e8b1bbc3a247318dde1cc23a1c7430eed1d063ba87408e5f1dd439746a58eea1a92323c7970c8d189e3d286268f3f1e8c313479b8f36189a3c1c7a10c4d1df63cf86268b9f1e0c2e7464d8efa173a00ac64d0029192e32580148c93192400a46478c8e00527f8c19105020c8a7adc0f700c23d6a7f7c1871fdd3f162098fc49f4f188c7d346398c3e18e2783c0931e0d3aee0368eba87db02541f640a7811e029a113c06b044d0fbe04a83ee87e702541f9422f80d608ba115c06b045508a60358228845b01ac11642578126095a235c5e908d50eae03683aa826b01a409a408380ce020a04fc08f013d029604780a4825f01a409744718bd211c2236c5e908d911a62f4846888df17a4237407f80ce01fa30ec5e70c393a860488ea0829702440a543ad80da0eb21d7c06d075d3b661b88ed89eeb03ac7ba4e9980d63a62355c0690d553fbe04480f3029e04e27f6c56100651b1e3bd86c69f03037c7c04feb862209aa0bdc19d026504b6034819d0259)) (q (ReplayFast.packedGroup 6 0x77c1db91f9093e120491041dfa44a48dc615854103bd35563178bf3861e04620efc1df17e6152c6ed4bf388ca47e20efc06d0042005c0ef8f3d1d0d077e06e848100d601a402e91f9093e11943eb87b30fe2362c5f98e6d1c720e7c1ce85f108f618443c381dd03be09e472d4d518b820ac2615c06d18562e4c6aa80bb002e35442a0853d0a8a354c3eb848d090a1fc43e890ef248a4904924d1330c5d49060368d151a4205e49208cae9aa348dc615806700da309c0358d311aa234ea615c3b3185647626a8c235103130ae1d98c2b076e0ee46a8806d00d614f42a08d4f23ce479423592478bb6177c2c45245818e00840a59243861e18ba6a8d2111aa149060a887b89857019c61583b3248247a43f184ad185149060338069183248f42a08c2883bf062405b8f910d4a3d140c48221056e0bbc1a381ba83bb077c0ee864ca47f18443268786a47b11dc3eb523b8a9e15a291cc7010dfe16147bf8009024d48de2949224a46b008400b862f24670464918c31305e148be2a88568a45b0a14356522b846a37e2914c78105720ac2913c6d7056948961d991d8a447031c05d81d29723009400b85e907262e428f2c025002e0e4a81cd1e323c905d60ba809e9b2f02ec81c4cc19982365c0a98ccc998305540a78cc0a4431fc43eb85f10c2e1e243c386d70e520ac42e6847ea43f0aec1428f6ca43b0d4c0e9521b88b2129290bc0c9018e485a90cc3b324210a1e035806718da017464c91fb050e19d290bc351068948563c48c3f8dae0aba606d215181a054c61f521582aa053c605521383fa15c2908c025002e0e42907d1e9095948361438c82a3bf01b40358e2b23be1ef2905c2a305bd4826009800520fd47ce18791f2a40f0c441ae5011853e4042902c4771ad141be1b0906ea40701b4035806718d648066f182371c4547fe118823318e947f68b282aea3f701b40338c990af2323a368c6d1052d1f8e3f187cd09121f5a343c06d00d2019c64b8c3d08ee3242095c2210d0e04aa8fcc021002e047a8fbc34b23eb1bdc3d851f389ea05140be51f1865a47be1858358a3db13d431751eb80d601a419d82a305c547a62c891d8a3cf1f9c3e6839f0fad4796035806718ce388411b8ddea3c708d41198df0a3c301b40338c7b046637fa8efc06d00ce31ec8eec2351c99476e00b8023040d476606580bb0855475e767801d044d41de0c59076a3ab09e43d04007800e08728e9c257054647461868302a39f068c09751cd86c20ed41d051cb850e08728e4c4fb08d146c602491b0a38f007c012802b00623a7423651c58b0e44d28e1c0cf0182074a8e0c36b07d946fe304863ea37b09f406d8f7ea37712d409e51b986f217928dbc4cf1d9546d613f8220a367041409a51b181c601fa8d7c6af0dde16ca8d6c7830ece16628d5c12f05c546a61858302a2030c2c88051a7804a005c2118390a34b1ee408887d08e671e243a8856882b71ccc0ad51a3861618ba8d0c6070c79467e0258080a33b11ac23884370721466e2a98568a2ab16fc2e09154a33318241988640a32f0e042b451958b82184a8c9c19f222111162e484450add46462a8856907fa463e38d8756a31b137428184b8a3170c741a651899cde320c1db8e76a30f319c71483b71c5508e63ac86b50471461670f8e2d0b2e38ca8c1c77d1e120aba8c0c4ff0a6d45fe303863e99d70984675517d83f215c288ad1150a6945ee2c884a6a2f33ad47d350ad8be242b28bbc3850b9f173c8bac725089d45ce0478027003202448b8c11f030145be1f28e96a2db147c321516b85621b7c3c98614a2d3127423451678ad645963aa86daa2c70c448b0c08f012609ba8afc29f056145760858180a1db43b4313515b8aa615aa8acc3e50971455e04a809109e6453a8aac45122a70ac48a8c6df0e4d41360478027003202448268178a29f10d426c514d88663aa28a5c78322931d542b451478ece166a014c0190052081a855d0ab0b35451604a80930b49450e28184baa17742ec3be5141a1be113a89fc62d06b933460a98cd0a27b0a2c0f48228a2773d3c09241f18702273a0f7c1ef03e2179289cc5e503e20c1a89bc08b04ee3e4289ac1e1045144ce7de8315014144c62028367074e3f2c1f3512f88120d9c2bc83a6a25b0234203874ca257036c0708c0ca253165412b51278bea18da892c1a101a53a6e1a686f10de61b5c3c58e9a8f4f1e9c3c351239d5a184a890c5530add447e88880d301220c1a88ecf9b1d3d3e567ca84baa2370fb42d4511985ce187288bc057023d44563a5879ea007011480151138b2e16d2888c093051a034a33dc3bb089619ec03a510f81e203dc64e467b8cf6044a29fc53f02e607427b5c0611ed5443612e81db0481442e02d8206a21309dc0ec825b0485441e0d1810102690eae20b83aa9edb06247b68128a20b166c881c317047e0c02880c32705460c0287fc5510ad543f6217848308a143ee3ad874ea1f315447bd50f78a6a1d2c3d750f589ee18ba091c4f708d10476091801b023943ce1468344a1e310d423450ef893e43621d5c371075543b634e815ca1d71d4c3b250e98b9615ba873c5e721cb0c5431743978c3e1e0a1c6c38d003e0e5a871c29f0dbe0aba870c61f21bf1c943cf50dd835e153286dc71907fd4366279843508d5435e38f87510ad2172422750d589d6) (ReplayFast.packedGroup 6 0x30e41d98017191e11d42428c910fa214f48ce44af80ce01b40348c390a8a152c6488475191d118e033806d00d230e405d805d002e062407087850d0a1a8c0dc814d02aa028460a41df80ce01b40ef8c7a840347a444941df80ce01b41d987e31fca323a0bac3b3019602ec215846316f6077c0368067040212bc0ba854b18a505d6033854b189a019c034854b185a11f460d8547104e18bc6bd81750d5912be100846316f6019c2a58c4e840312bc231921916f6077c0368067031a08045b88c7b18f2102c1b0854716d22db49108c1096db019c02e808701b2483433b4b6980ce01b463d8069186a11f42058705074e15e4641420188c62dec0368067104e151c1008c271cb618ba0bacd0102e908065bd854708c62dec41381df040218ba413c0670042005c2f4811f16d11f062a3862e840301a4033820118322e4c30d923084031f04316862b002e008c30d82011dd60bc23e0c47d0176005c89986ad00ce396c61046ad8d5a0c3441346ad80ce0c3c5c98c1d04c2301a257c46316f601ac0338021002e307c2a38bf300ce01ac5b6862e88c72dec1d9806d00d62e442578e2b1a622f0c30d84630c5e01ac0368bc31a0235ec0ba87c11bc633941308e22895f34e401e8b9116f6077c03692250a52151c2a58ba5031a1ab46a28bdf0c5e12bc5c9c021002e0462257c0dd002e008c0a68315095e08048f046ad81ba151c294806d23d62e4c317830d1a7608d4257814d00da02ec00b809f195e01a46858d3301ba34ec11a84af0d5a05446a582f51a292e960368021002e34845d28d548f030aec3c044afa03e01ca231c021002e118c08d84f9095d35ee30d8021002e008c08f82f10ef6118c7754d39a4322e440368b7b1cce12041de861b0e121fc4697c78f0c2d342623e87d697230edc90c8b7b03be0ecc5c88e391a5e186c255846324692e460348d0908fa2e42697c3b72432077c03580691af638a43db8e4a9723102c035806900ba2e446848d2f23b2065c2a392211a7232b40438db29aa701a4033818d032e30b269fc163014134ce035806d1a6209e469d4d0d861e052a646c6df056930ae2a591d897f72fec63d83bb1ccd2fee1dc83b518f12dee5bd83b3004a008400b922509f213dc1c78c2b02422fea628c5f10c2930ae0108017024201b40338c2b184e0eec6a64c2b87720ed46124bfb80da019c6148d53076e353a5bdc1df09fe0ecc0348b7b244a30ac1db83b917f632346288d0c991b077c615847d07662dec91283b7077234cc7238c8d1a7d391e1d983b9076e2fec27f8c509a672fec27f806b18a234ca615c1df244a13fc036806b185634c45e18c509857077c91284ff00da01a46158b9b18a2342a615cb7b076601b461592111cad30ae5bd823503be489427f8c2b1c8d397679486129c8f01b46a98bf718a11ede205805d032e11f43db8db381be08d413c874d1ed619640018072991b08d440b4c2b88ea205a5bdd22503be30ac27f8b7b1c7218ba5bdcb7b0a9930ae1d9806d00ce309c61483b5242230925b9c62f06aa1532123cbf707762faa0efc3b3185648940ef8b73048e0edc1dc8c8d1e7a14f47454c8d9856077c5b98247191a0ee41db806b00d22dec90c8dd91b1238dc72c80dd031208d413c86ad1cfe0bd41798e8d1b66391c2068579011239160ed87a09a03008400b8315023132660fe82b5192b45942b84c8d87660edc1dc862f17f70e4c5f7427f84fe193a123cb7303be01b4123922518562fec2a28ddd01ba01ac71d9237191a3a1401e8c9500e608d472b4c9580d201b46c685451bba062406e806b1c76032c06480c700ba009432c865f0d4a06ec1a38e5d04f21e041a482b71d020d142898e93210e0fb47474c8d83be01a403682471b1a48946158b7317f615146ee806b1c760dec1de87070dae48a472e4247848e477a644c2331e99091e5b983bb244a30ac0ef8bfb1912469c06f85450a7a032c036806b00d200946eb8d871c6a2fac7448781057608d413c92210c5e0adc73e8d01242e00dc28982f300e60fb472286591d06165c1234c8980da469c72b4c71846a480a5fdc3b300da3a445fd83bb1d0e3cf4628c54d16f618ba621c7a71f2d2dee010801702de04625b9d2251856077c5bd9237192a0ecc29e806d00ce310c9088b73244230541da8c12988732541d9806d00d6019c0128017188631ac1da839118d1310e64a83b3004a005c1c8854500da019c6288c43191215e46464c4380da019c1da8c4318e531462a2806d00ce314463883b518e5314604b808700da01a4033805d04f244ac6218c89186e31446468477031210347b5923900220e9a621c067012e44ac036806900460ed40208c3918a60624621906704b209843bd8c5e9887031c03680670042005c0a681510242310c8348122992b032c2a2853d00da01ac034806700ba00946478b79187631b462a81892442305c04380d92432322c63a91fb193209e420686770dde16cc2ca83ef07f23252910c0bb002e49220bac0bb002e05d25b9c06d00ce2de45ba83b516e547e611891d48727009400b85e907253cf6012801708ce0e3a5bdc6870fad077e9128c2b00ce077c2a085471902019c5bd8f3ca3d738e479ec021002e18bc30d92329c73008400b8e389cb7008400b8bf29c7317a408f4ddb828a0a8c1814d8b8c1247aa0efd2251856))) (q (q (ReplayFast.packedGroup 6 0x19a601b8668992313dc8b44c2189ea3082608c4f318212e460f58b908f67069c3d94c878202473a642c31d0ef131d627290fc98e3039c8994c5386163bda61bc1a720d105de02881768d8330dc043808b105e1b044484c47983630b40514c3d9f060fbc21a8c3986d611ba61bc1fd105d30b600e801f1857095c06883ee984f15e40034c21828a135a60fc145183b13542f18306983702fc060825700620fba60cc61f0c46223243cc08d10f23a5c4434c1583fa0992608c1450fa1303e0f08226981742640fe90af0ed51b0613286c12131302615182da97e7127c30e4bdf893a10d40914ba5866246fa5cdc1f921fd2e6611d90ff0ea21ac25c9c02d0036081a0b8c0e502e12e46162822a971307841154b7b8bc60b7a5bbcf4f00e92dd607380a4800f48240034b6d83b646d25b5c05702412da61c291208c8f191c6688d9a8fb713dc23547d58fea1f5424387da959f13ac48b84e3115d2ae62848fd6913b0f748d8489381c63fe20eac04b03a9209e1c2895e8fa310d426a47338bda1f42356c1e91e0d15d690082350ae91a1e0fd81fd1299193e27c90e487270e4c55a8487159d0e4e241848b1571091e128826a82eb020c04080c1003e3b9a05dc5ef0175032614f8eb2817715443998612813f15e48e540238176008c04f83b301920ee403483b724223622064c06900ce0ecc61d83b5242230da05dd2250046027c0ba83b301920edc05d87c100d20e4c5cc40bb8a82152c03480bb048e061c0c5818d1abe0bd46c2424780d2359c0c981991ab20bd46b040bb876e152c03483b3017648446b140bb876e0ecc12380bb00d2005c89992111971091e06e80390a5201a403581550372419c35182590cba01cc3568247046a08dc6b44247876e0ecc03492111af10326034806700462dac3e0864f0d0e302403480670046027c2a58541187a354c2058c2d02ea00fc06c815500ce01a40358c3100ba30cc13c866f0cce091c04d8c2f04b21ab2011c0c90766483c0648023104e186c3f84827a432032404f817502160ecc036806b0c1e479c25584f7248e11ba3f1c4df0862113a3e8cea50c691ede0eb91f88f67133c0a54785831203847b547098bd2179c25246878112021c04580670c9e302c17c8c0e8c9f02ec00b91328a0f055406c9028895f3b941d3439d810e023467340c98fae05d4064809f0a0e1ecc1db83b900d601741ce92191c6e376472c80dd031212ba323c155029e3312283c3b3242248942a280c9013e0edc1dc806b1c6e3a2c3db8e58850f47a43f840c9819248f404f40c9813e03241ce87d68193019c0ba85070f6631540358c6d013e191c15b82bb190e0624035806718da03c406580c700ba31d413c80e1016e3dac352847d0d0e03242928631050d032606480c70176019c29481bb03720d1c0a6814f068a41ac62346478f66062403380f100ba191c7b380e118e9191e035806718da09e463a4507813e0ecc06580bb0856019c2a28d09192d0f062ed85e305c5008e1d980cb017610ac0338069004630d404f923d0fae31fc23e85411901008e01180dd01be035c04f83b70766392c67885071b95008e0ba8039004601cc8ed90388047486401141df832e11f40934023813e0edc0358e290cc21b4c32c870d1eb20324036806700464624725840d0af209f411a82970c9e16cc12c91291c85027e1d980cb0176027c7e1806900da077c6be809f076639cc8ec8545078239d2283c3930176005c828924883bf0ecc90881de848f098404d41df813e077c123817488c70e1427590d6848f48942a28549076601b41238c2b16e6118a123c3b30bd23b54123446380da0ecc035806900ba118c72b80df048e191c6c68e3b01e23e0413c86590d021a348328e8123b23b242a282f51d2236d40c980890e9a049c283813c8c8f01b41d980cb017601ac03483bb1b0e38d40788f810cb21a04215806d00d2361c0358e3520ca39f4764854505ea3a1c6d881932095118e2a59222813f01b42318dcd02ea01b403484631aca03c40358dc503be3e0413c86590d6e1a048328dd50c8e027c6668cc105fa44346e4409f82ea077c231806d0c8e05340358dc51f0219843698279046a037c05d80171fa6027a323c06d00d23594078806b1b8a3e0432d8f4900720ecc089844123ca0dfc6eb44af9f0209e47a0446380da01a42318189030e062c6ae8d8305ea118c0c4806900da06346c78b9b02ea042c912853d095e48840c187b888c70ecc06580bb08c610aa2bac2331bed118e0ef81750aea1a8c32384630cba037401c806d00d601a43848d77178603c47be87851c751c2623180dd1f721c243dc84f924411e162a392208e1301b400b8023040e2eca323c1df02ea037401c86a30cba01cc350866700da191c83c82590d5a31c49018fb91bed1ab600b90008c8f01b40358ce51f0233ca2bac52903be05d406e806d037206ec0aa8463198212bc17a8cfd069233ca257c0c7029a0084036817508c633040a584f102aa01b45c4862e88c705346cb43c188ea1f5a0efc1df0fad0e3e04581db0c8d0af686c838e857319f434841df82ea019c03680691872077c2578c530a5201ac6358b7718f62dd40858c731926118c15b82b905760af464286ad090215042a3861b0782324431787070e1211e490b877f0f1e46842ba861111391ab6033806d00d2) (ReplayFast.packedGroup 6 0xffc15987190b8e1e0a8d3c3772371467652e83850c3e1e7c3928453085e290284fc61f0f3e1c6c84f4c8d83fa187c6468626a3231e0c3b38c46a2e30c2c80350bb83fa0ad283cc6211af5311e2ac85ab0b3130ae2a986212295111604c83fe87f705641f1823f088a136c83c84ef18560fec4c34c2b985630b462390ba87f7257c0fe908b0eca1dac3a986cb22420fec132507989d611124d1c30f028a13542ea862e888b268c8b884451642261c30f84f5061e401c5848b1f0be241e484b51719346056411f8445146a467459050e3a1c6189a834c9a512ce187c0fe83851dc13a2618582a3064e0c0a60dc1fd16d1268e0ac8c47047e0f8c60d90691d1235544d18b6109ea0c3c0a281810c3e0e1426a810b0f3e10b474150bb861e05148b84e89a0d2056460d823f07c646442228e892175464627a8145232141a60ac9069183608fc22291a69837306c20883ef06ee164421584f1200e0be426a51a794b62d848cec1fd0c3e02647558264a0d30444746823f07c63554834519189aa0ddc8654c2b805a00bc615516989d613bc273898282b3366c0ac916909d60c3427784e7130609ac13784291ffd45a66cd815907c608fc2759169231313bc4c3516989de139c4c1855321161d943a99197084625d2899c48b130144ae0d98f78a2534594159510d8eae1d6436f87251cb20aca87ec6210f061d542a990e1870a15a20acc30d02b24382876c01f01414386208826b04de0fbc0298031040d437e2f685f1132d431e34e830d1dde04dc848809704dd39662e684529b9b1c9422a4dc589e242d24c9c43d029213520acc23f07c605644c9858b0b22355458e8ce715bd2d8e0fd90fe9327056418689931b8a11145908e8b163d111611f83e31aa9056618689931b8a08fc6cd83e302b2162c6aa8591088a2684673897e888b0e140888dcd1d0e187c2e38e590565056618689931b8a08fc6cd83e31aaa0e140ac89a50c3e3732126c6150f121d4438f8445089d05661868d9b132637141f1823f1aaa0e1408881591d0e09345b08aa50c3e0a7c3cf82b30e36431a126c38502223a1c8af8aa70c3e1e7c392906908a905661268249061a0c9c8e98359026e13240d790b502b2047434e8b630c4d37161968dc50c821324866c5dd18a5432e20883eea18f0ffc0f9809704e537363cf871b07fe025c13981f31dc1264e11f8d9b07c6264c4ce8e43234235546e68b1f163a15442f78eb103f627826e6cd55070a37344d18aa50222457c743c6dd0dbe1c9431385c508a537366aa91a120d2355474680bb1d0d35961c280ba933b0cec3048640932708fc6cd830d07c6264c6e68d55130e2c84584899d20f22c7c80384f1162e16446b25079891a122c56f8423162d26762fb861f212e2c7c80384f120f22c5a4c9c23f1b360c341f190c7200e13c48658d55070a43344ce84831325433608890cd166216446c750cd885e120c22990e116b1432e11f8d552196264c4d2842f0c3e41ea865cd5502220e1422a87230e4a1d543cf861f0b8639642b750c7847e366c1f18d55217641a45b089a31676187c0888385085e3a02834d069090e124c2118ae8a177355485d81111d1a2d8430f90bf870a42f686f84549d1b455474650bb9346264c4d285f10c3e425a857c42f217541ee1c29140a0f306cc836c505222941ae1b8841707dd41a624884871aaa2cc2833c71f070a113a6cdc4f5028a366a7b9cf2b1ee61ec2818c14b2061419614f84331d65418e09b84bc931f121c4c7505183f6412e31090398aa640a676f856aa03f0a7c90a50018c42154c8d64f139e2631d27fccb4309162ca2723ce470c293f962f490b49fa7142425c4fc38bee142432b4c39812a00cc08c8c389f73033c1a24fa38622401a7d0c481217d3e6e07d8118838b0c740e24f818be2342a7bec02f1edb007c08f4f4f82160ac27a6c42f0ee93cf614f82b29e5317e418e86369e0f03b40bf4ef78e4a1d5a772ceb521113b5630385889d4b121c2498ae89d27121c5984e8f834604040a54e8d8c2a1e2436b871f1ab13a2e30f8d7a9d13121c4c94d518eda1df43c48f091aa2184a743c11113413a160d9815e9d071c942294e81a1be114a73fc61b189d39f678482b49cb71b541574e5983f6281a725c1111175391e91387889c87180431e4e3988624224787844e9c4736d431e4b2f8a122cba6f1c5ab0e65376686b8788915704444554dd78a06310a6eac34f1f46184a6e6cd55156d372600f82069b8b19046dac5d10c5d365e2178d968f4f1e9c30a4db187063bf26cdc4d50baa42d26cbc5f1218d363e247848315d1363636f82b09b133a9431c41c5838a3a7a6c3cf09056136160cd80d29b073c248af4d7b8eda3e826bcc0611ed935a647c839f11fd359e2f68eb090af008c42b4d659aaa2b7c2448b089ac718043204d61891e12442418aea9abf123c24189069abb122c48a41d1833607426aac6211aa9356686584509aab154c8664d53822243b26a5c61f1a7717b484b4d399f36185a699c5f1212d34c61748be29a17122c84b4d0980b6418a680c0d920cd33f6074808299e7021c8de4ce787024642672c0dd037133460cb907a8cd709dc335438f80c60e3a666c193237514fe0d0853e998b13e48364cb9807e41e2260c4330981324e26e90bc8537038414d4797880a1e5a3cac0650f29)) (q (ReplayFast.packedGroup 6 0x247a711d2ff1c464bf297fcb051632123456e52fd95fa121459952fb865a3c4297ccf830832390a97bc4190a494bd618792e50606067c0be44958916125448352f38b9a0a7c970504d8172030c0e9904ca5e3050493d527f861e4acc0a0830f256649fc09f812ea5df29347d38a42a5db0aa41558032a5d736fc1a48df8a5d3139c78b4a638c2a17cc2f88a62a5cf0c0c2ee909ca19b433496b52e582fa060407281d2a5c7188c3108b4ca5c32a5454692cd15494b7e3118621159142963c990a4a5bb171c2e09096a5b717c42f98a86a4ff0a8c19d860924fe0b8a96cc0d10a3d3d2e0898f4b03714b5e1968640a5ab188454892bd25a71e647868ea8a5a3138488e52cf87ca1672966c5011d6d4b2e31187991e1a45ba964c6211a6544162ac85ab220a449a7a7c42d0b9a3d3a963c50515754b1614e82aea58704dc18151f7a3ee18da8d5c327054646aa960c42d08d149ae06681ad1e15167626e859ca31b17cc685459d8c421e6478687830ece140c649918d026e17242df859d0cae08fc93552bf821645aa7a7cf4f08dd4af62708a909fa710cc7e952bb8c0a0a8c955c30f255539f673e86c4a573187c3118b4ea2bb1df43c18f090d8e0acc132809722b94ade08581af02f94ad609b92b385460cec18152b185460cec18052af83ee46f2901c62324054ab63b686f1069d4aae1818301027e050435691aaa553139426e8b10a54f46f455252a58bda17cc5534d879b0e4a8e2dd85c722d54a867cb929f9d621e242e58c3ea53b17048fe50198c46406294dcb4314a62a6c31181fd09c2438a94cc61f03fa4a5e27390e2a52b1a6434e8f090c4e171c15952938d321a7478486270b8e0ac2948c36b21954a3e2739096a51b122c24a8ae8897310cc25c526183fa4982945c1fd03f626ca944ca4d23962a52943c1fd24b14a160fe90e2a4fb17e493e49b983fa07ec4dc52838a12140c5995281a5022d14271899ea5031374274899aa4ff1ab4180527d863a195a93dc30706060a3412b4025804a0fc293cc4e709c22d1a93bc4e709c22b1293ac5ed24e149ce0fe89b0a4d3154c93452718be22cb2937c5cd24b149b609b926b862e0c12934c5ed24cf3f6c4f94dd583663752932c5e10601498e14f92618efa49667848753056649642b7525f8bd2468a92ec4f3086a11a486c836b24b701641c84d87a12e1df42e08d869327407c890402582b210d42798c11132610441f78031004a007c61c525986f6042c2375257a2ce0ad292ac2a3066e0c02296c4ef09ce267a0e2c31d1d3e07143c3852d1d461de24acc4ef12b1494e279843524a3016c02b846ea49f122c5844eb9863a3ae2926c5e7054618142f2524b9e1246f2924ca7909ba29ea923ca2f09ba28c2922c77d1e1207f41575241886628b291fc4dd20c948f61518308a46f0c748085123a246466a91ac43316153d0e6238f43241148ce14f9176a44b137c9125231a2ea1d5a914c32d0c8548961c28e38a4473b7c8cd5221886241ea90cc5530c420324508521783f63b8290ac4df09ca2d0a908c7530de5483e2a981fb0ad5483609b823f060d48262d585f50c69480e2189140a403188475a51fb853e48fa8fcc49123d7139485c8789070a435a8f3d04b149d209e1c288270e46113a8f2c4df09ca2d1a8f0c487166905660ac83f0a063052c8188304a3bf08fc8455153a2a611528edc42f0c99443608884ed221a44826e6cdcd0ead47661519101064e181417286ad05b5473e0fd89baa37713ac8dd51ad8a0a18d20a3c147067e13542ed8640a33b06bc85451898aa217bc75850fd853e17f4326506983f626b280fd1650569388e243849315c9382e18790069adf2a748e58a54963b07f44c3d01f1d3d25ce0fe8967853e485430a43fb8c2a1e243a886d72242113415a42f78c3e189a0acc15905ee46844ce897307f6259c4af8987130a25ac0fe85591add259e0ac82f707f626748d08967146a2c7453f81fd0aa235be8b391bc93170a7c4b8c98b0db60aba4b3c99d12ce13bc4b8498b8aa61d542b549718c421df4784863d0c022a048e58a3692cf1884277877d0f1618f42f5861287f7056417b8973133a46841fd898b12ce26844b8838503fa154414f8c1fa3fa15ba4c5c4eb21f925ce27a830f1c450fee17b899d02b20fec4b9498187fe463c2b74973822213b41f183851d0e457c8d68a14904f1d548cd43fb89da43f217bc3fb183e382c0ac882709d6262c4af918909b6154c0fe82f722020c2c803896b131217e475842f782b20fec60f882709d6382c4af81fd1316462426d906b12e641a44c485e7200e10441f78031003e0ddc1bc820909aa260417a82f70bca18146b7896aa0d3154c6b34e0b89de209a6b7d107063a35bc705847d1c0d209e1fd8c1f02b2209c834898b12be261c30f877d0ea641e62a981fd0ad541a60ac882720d228d404c8b2107c6187c3cf871b07fe0e0456f8e8b0b222c7a834c82702b241e483483e30c421e0c3b38c47209628dc2c58a32a0f341e4834ca39209707f4825482787f6307c0ac919d20d205641fd8c1f233a473c41344b7853e12da8e7c62107c646d2413c8271855472e0fe91bd853e0aba8ddc621236946e62259120a36b0e143cf877d1aaa1c6c3a983ff04be2da260fc4f5061e307a8cec15921fa04441f1919d235b02640fe83851d0e) (ReplayFast.packedGroup 6 0x42c89c829d05621b6c3aa928b22b52b2698085530c424cc44f684f5028a0c3c8a7904d053a0aac9318f0b26b20c1408581af062e0ac436a86d70de20d3455a8a65157a17fc8ed4a9789ba4a12514c1fd239d281e18792ce93db27b454b8ac9145214742738a0695af0a7c7a6842d24b1281e30f91d9140e13ec3be8f091c32479c56b8a4123962a2a56bc61f0f323c343b687ab061e3e9c74b8ad7026e12cc11f85cb26d6237a70cc30f259e187c3be8f0923b24d1c30f87830d8e1d543b687ab0bee141431a80250406306c8908e1907f2165c13288d8983707ec9394a079836187c8ec830f0efa3c248f3892923b2187c3b687ab0a06281c18b8359035e24742419114a3cf2a4c8e58a4a9837476418792cf0c3e1e0c3aa91e71476306c58151e78c3e1df478493131c730e142418e38a2df07f414f915c952f27b48ec8a2915924ae493c877d152e25249658a4521ee2a3a54bca4f152e43de0fe924a9e9b0a7c2ff8774962b139426e8b14959b0a7c2ff8f4c959328a4561c30f028a13d499985e3086a2aee9a4927a943b1c2c3ab4a1ba1ee3c6a503c6390ef22a2a4f6ca2926b6286c26e92b9061e2aec5038503259e1db431387990f561b2c7868c85143a2a2c15192cd047e27b45208abf83fa2afa50ec4dd0f323c343b687ab061e18e474b831709664aec2a8858b1541281e26e92b90f323c345038a5d22de2912503c4dd25721e6478686270dbe1b2c50e8b3d03fa3e9c8de8137154e0a8c1838a07047e2afe14a8262943b137482544b389ba1e64786876d0f5617dc31c8fa7143a12ca55dd2b9061e2b0c55d92cf14452aee26e830f259e1db43138799157e1eac36f8f0d03fa18e47d38317026e4b141814a1d862e04dc14e8302943728a49ad92b914362874273876d0f564b9493e88e925760c5c31c8922943b49e48f38b4e94374ae42738acd1592288455d81fd258e154c2fb876d0f06195c3d587550e320c5c9048b6925762b1c50e858f14354b3628184dd06020c1c18b81370cae49b62df842495af3e9c936863895872b0c56692cd15ad4dbe1bd856ea6db13748bc536b83fa45729b4c4e524913f7e2818fdea6cf321478ccf1923794b96281850512454b1e28192c69e170c3c0be92e5019a067c785459b8aa6166a73ec1fd1cfa09924c5c1fb13154d6e5149301a6024cca89cd13924f505660ac84d6a66713d40a2830f2166136493592f6a6431b2c3ac5301886a4cca943c6230c42292a4b8c1fd12e1498e17d8f10a28f1e0c2a99146a447085c2be5201a4023e9a8a7c30f260249ea7b6c4190a3d28a697d84e71451363e14f81fd183f459c1574a298b22179c998830f1452243c7b68d8f0b86171c1c091ed149607f460f4d8fa662363a7b6c6231b1f1df478488df239623ba514c62114520e049114a1d87020ff489083e303fa28745108a6189f605148a74a298b22363c99085530c424cc43be8f09145205143be830f14c213ec21a8c1109b214641f7803124f60a7494388d2945329b48e58a2894c33db456d4a1b955e2aac50d8a6109ea10d40fe9262a6431884990935aa15313fc8548d62a6b718843cc8f0d07ca3a5c48353218f3e1c6c1c091bb87ca0ff26c7c59108823db46c7893309ca188446c81fd26b5363e272862308620e148dd8d8f228146ee272932107ca46ec4695341828a4bd28efc3e50c461e646aa920d26811c8e1f283850fc6388c39181370ece477c18353658c0244629b1c3851c713db6187814509ea4ccc9a490b309b249ec28c851b05560fbc7b692e4a6c307f49ae52cd88664b327e3c29f08663f1a9afc385240507be93d8307005a00c421f81eea6833c349a0535d8c424d6e76f8b68a69300740169348a1b7436c39c535982fa05fc9abc051023d43068608904a69b4d3448553558c421e7a9a9c5f10ca14d46067842aa69f04140984f499e921bf29a6c485124943062448914891f123c8608efca6970fbc00f9349823e3fd29a3ca8514764abc4f35313a62628ba999c14509ea0c3c99953459fea4d0e02a8180a6830f9425e933f89fe390a99ec451256e445299dc2c706014ce697b84d8a1e70c1c8798302a66f17d45735301803a00b49805335805a00c421f53338bc610f493d801d26014cc619d92baa65f030429252e7865a4b9a996c61f0c422d82995c41907dd30b60a284f5061e361c852810b0dee3fd40be801d035e49ec1a685e3062e13646168304a65313fc610532796b64a0c75b532594b60a8c18183171e36170415781f714094c8e0ec86490d76090298cd2b9223a4c62989ca79053e0abc0fb89daa0c70c3c989455da23a352c54f455b8c461df478491bd00860a7c3cf873b019215742ad4ea989fe418a2adc6231d6e1dd475481930ab603cc98b530d89d64c32990c43107ca4c7e247837f089e0ff498ec7190e454c6e2f98f9ca633352c54b531782721a4c3255313a56604fc0a093129feb05f47fa8180a62b10c47545313a2021ab430491aaa623188c3108b42a61f0cec8df530d89ce1384587530b89ce2b7295cc62125714b7685286df25ba0aba8a1c43122854c262e382aea32b465415753078c4618845885305853e17cc15f530389ca137c5a25301823e4bd297fc29506954bf65a28431163149ae061926a9c7310bc8a047cd80461f32711c4df1c7112567118d61092a)))) (q (q (q (ReplayFast.packedGroup 6 0x12cc126859d2572299c58a8a3920962c822cec4b3049a16742728491140a2aa63288a5c940b12cc126859d092213941878145060e08fc27a86210efa355439083e309b2308421684ff2679167651c8b2109ce412a259cac109d607bc2598a5503fa2d5c9ae8ac0896712cc0f788e089672b0412684b303de0a74272932d248912ce2598ac109ca07bc126932d061e16744a58b25169a140c3b687990f563c348a181371d120c0c55283170ef11676272932d061e051427a8e8906060c1c18b823f0b3a281455281fd159928161878145060e08fc181831709ea13943b6936b1aaa1eac2e083e326523c6a2ced16f155112ce0f7824d265a0c3c5028b6114be296c52685530b3a12cc5214b6183de09349968ac109ca1e6478686270dbe1db43d58a05061e2da45b08b4d2396140c8a18aa5026e4c92502c1ef049a2b04272932d061e051456a8303140a0c5c52f876d0f5618e45214ad5849a178c9994a0583de09349968ac109ca189c3658145061e0c1c11f8b6915aa2afc5024b6995822c962729360960b1b0c3784acd89ea05142fc829f061e457432b823f09fe3072560c1ef1632139c51b904b163d2a5e0fe90bb23724b72533c49109ca34e2531d287223a283a50fc431144519460fe92dc87271d54697424d8ca20c3c12692e7028a0e4c9889063143e4b6c5318b31150e2c942a9829f09be3e32531c24d20c60e4c18792e7028a194450f9311090e10bc5318a9109be42b2531d3111446154c90a911c943f4c440f78b5716664bf49818a9d0aa63c2a328c30f049a4b9c0a283932622418c0f78b17163228c45828b0f14f6154c96d84331ef50e4e1269063061e4b9c0a2906509ca0e4c2488651143e2a2c59486232239287e3108553143e10c4511904b1419288e2f991fa943f447454246518922139418792e7028a04dc2f886512592292c54981fd053e0abc36f90a494134b8c4c9855322f22d324c9c77d0f3e3d3439d8fa7152911365168a77152e2c0a224c4dd2305111e54e8e191add093612681ef1412113498784490c42111c50f444994a62cc454d81fd090e261a223c62525b6154c1fd81fd147a2844243842f23f50fee1fd84470892264a50fc77d215a3c2451e91cb150d11360f78b5714aa2ccc0fe844d261e2a72226c42f0aa6188414f85ff089a0322504cb17163228c4582855303fa17c475845678bfe173a126c24d20ca13941c984910ace4b740fe9287223a42b49878a0c8acf12442728c2c8727419427281ef07264b8c3be8f090ea6159c2418b3b148607f4413d12108960ad22b3c4e503de4b8c3be8f09261e4a2441392030aa6159c953482789ca4b8c3be8f09251210c497091bd1e9a07f45214393a0ca13940f7830f028a4acc1c98aa514b62cec14f81fd090610bc15786dd070a45d21c9c1ef20ca0c3c0a292b309ca18842a9877d0ea60e4c0fe8a43159a285a1c9cb6920c9093641392df20ca0e4c24884e5261e093488e8a66849b154c1268a1f141217c4217829f0efe1e245314827861e0514959906507261244272824d143e288c50485f1085e18842a99232849b07f41c2935d14ce17cc1268e8c8727419427281ef15822b541c9842f104d41960f79065231a4c3c88284dd248e4da458181fd0be6122c4b3518d861e051495984e7220b44140fe8a35145a282c310918ca20b4b742458b0914ee18848715065861e2c2c51b8b1f0c4207f483292b3252e2a02832c137028a4db45894ff3847e098a756c6111d5a456a7e9c48712493e565528a8d24022a52759d15108a52b5e77b912095933fcc3a749eda5ce4cca2adc62109c20a7c78b84330bfe156a0f7c9ed03de24ea54fc0b70e82142a0f7cac90aa618844f681ef23b24bec54f8ad7157228f454381fd0bf20a7c27083e50efa3acc8da842d160a13ec92c4f7b83fa2d1e14f8f7a95af154c3108a47164a2a440fe85f7053e2d1c56b930d055e1b6c36a87550c9a4484216837b23b612842344b4789b613ec5a38eb2889b154c310842f0c9a1d3c36a9121089a0aca56bc29f0efa3acc56b8b47885e2c3a54fcb47153e295a55ed1e5163529962fb84330a123e5478d41ef959227b418781ef14ca0a8c95d83171fa6138456489ed03de299495d8317157a291c0fe859113e6476c14a912124220d2a7e9cac50c421e643c18ea30ec21d548828fd31f8628f40fe9121070216445724fd38b162d02562c621168e2cd493c84330f320f947868ac4957b49dc55e4a6593da07bc56485530c4229948328fd3148e28f450884e124113f4e4f68ac903de41940fe91cf09c218843cc90e31e1a2a1c1f28fd2a39f18848e7859123cd482618e8fc2a0cb2d1c8328a5694cb49dc532514f861e00b49784ac5897e48346aa4abd95a22b147e18abca0cb154c3108a9f953e453c59a4a6595a22b1455e8a650bee41928e7d285152107be0f78ac9026e4cc44f688db0b22473c8f3d2bd03fa46f436d8755224213848edc38115dd473e310877d1e1207f48de82af0b9a4b528a7c1fd053e10cc7fdc5ff1ff646f2785cf4d0ef938662ff829f1ff507be2f3830f20aa179c99886011592154c31089ed061e07bc14e8e0b09b61df47848e19055e07f45238a11147a10c47a64e199462472c53d4ac9828a0c3c56492e715852b2627a814513da179c1878ac9086a455c9998f0b0c02) (ReplayFast.packedGroup 6 0x4c5a226c1fd22524482224c5ed1fb626b20e2c97102b20a8c2ee829d0bc611344d8909d038a11244e589ed0aa618844fc85ed1fb6281450684330eea0f9439b8e96940b288c21989ae93f329142198a04939728ec527848b1441112627d85530c42498426e8acd168e27e42458a84838b05642ee844d0bc626c484e89710aa61884151829d038a14c422485ed1fb6269c4d78ab31359112650c8a38838b18840fe8449159a272c0e249ed8916281c522444d889a13ec4f689710aa618840ac82a3053a178c69784dd24c2259c24588d6889b27b44b881590546093452b8b1509ba113252bc9ed12e20564151829d185a295c298896694af188492249ed89ce056456a85e3028a4ccc859851909ea1364223810b0c420a7478b49b1861e05144f6497183de154c3108159054614ac50b8a430bfe25c491f8a4c92e312cc27d829d0bc630440a2933309b21464223810b25d114ae0ac829d12e1111e27d8c3c82b30564223852b16c22d0c988830f16624a6c93f8b590a12138425d482d8c4213849694657a53a15aa223c4470aa6195c2f68fdb0a562d840ac9269157227a232bc44702b2154c32b8a3d0be23f6c4d9455b905a05342ad46578a562d840ac830f158a07f4223855302b249fc96d8eb0888f05640f7852b16c22d142a98621166610cc223927f264d12ee219879f1f861cec18b92c3097514ae0ac852b14a607f4259824d15622d62295c52b1362154c259824d02b22a5c2f68fdb15a2195c26f89b3104f18840fe877d1e121d4c41346578aa6499a295c52b0aa612cc0ac81451d124b6c32b49b19362154c259815914ae17b47ed89dd0c42425c26f8a4095a33f6c4ee4a57936209340ac8a57157a412a4d8c24d0a564ccc21684b302b2051474492db0aa618847ed8a23138514ae0ac824d096614ac54b855313612a5e3108b1b14ae2af4533c77d1e121d4c54b4a41961e291c2cec1fd07f514ae126855309660564187814506060c1c18b823f0a5616744d8c5ed0caf3f6c464459da3c22c6a295c4f50b3a17b4295459d94ae2b4459a81fd0be2299a212c37b25810566187842502b213744d8848b0b3a2d242818a410bda188c32b4b498b3a10944d8848b02b213743118a41250a2cf493f8a8a8b3b0564503859c8caf07f432b877d0f3e0c5c784873b06060abc09b85cd0975167621289b10916056426e86230b3a13ec46b848103fa1df47848753056a44840858c1c9583447450a49b182b210944d889e789ba352a4d8c159084a1374311830f0ca2259c4d884dd256604dc59289af03f64b724d8cd331489259e3118d33223a28323d3c5ed0f4d0e4e1c9856a838b07f44b39369263105660e28425229e05645b089b10bda2b042458ff90aa63f6c4f34ac19442440474486ad027e46ac3058d5514962d240fe85511d5e3cb2510c63113f3139c98c49b182b22d842128ac1084a05645b089b1169e2cb42a985f11fb627e24d8c425038a05645b09063159a26c45258973152526c62a98fdb184226c20acc1c5084a453c2ce8159139628848808e890d5a04fc8d5860b1ade4aa46a54d6f939635562f68c211fbe378c5244c2183fa3ab2510c9cb0c3e2884954911d15252ade5178a0f14762ace2178a22944317b42a98fdb1396352c27289da82b310942ce830f028a0c0c18b84e702b114ae30a87890f0e1d8c751908b1e560f8c27f84d6838b10940e285ed0a562d845598a4b0aa62882559c1fd038a1094558c5ed254114ae21281c50bda187c29589cb261a425a4e5c48b09222c0a295c425061e051418183170a5614c48f585310bda3624516453189161244516452b89ea05142f6830f03fa056427289cb091614c42958f731561272e5338ab70aa63f6c4e54a679d364adc723415989ea05142f6865709fe0562510cfdb136107162ce8b61038a109493f92b9165a122c2f89279212d113622691f9145d113630f81fd089a13945339249156614ac9b3444d8ca24a142488a78838b10946aa844d16c230845108a0f1476122c0e28c2c9843139c6104b4783fa2d1c216856e889b3554318861f084a35bc2268a2f14761394856444d8c3e30842728a67091611326b7c30f028a13d4879926b02b115be0fe85f3053e0abc36d86df0eaa1e4c2b78fa10c2935562ce842516c234be2738c2c9a1747f48904c2d959a30849438d0b14753086328848b1ff22a14310928496d307f43be8a098ea63c2415a82af0216172c9b7846e932707f414f8ffa884b2da426e8623096212cc27d81ef061e1df43cc8f0d1326140c966823f141204dc977842503fa10b42e4926e9413188c3b687ab061e0c0c18b8fc31e36290c2e0936a932707bc5b48993141204dc0f784dd0c461e647868fa7261e2cfa60ec37b08e1282618792b31295264e5b481ef132604dc60e499389ba188c2588a09184207f45218433132528262e4855314122cea610c4dd0c4612c43be924b1f2930760f78b6909ba188c25984fb061e0c1c11f8c210aa630740fe8a171f8e290a610ca5b22de2a9260ec4dd0c4612c425984fb03de1df47848c1d237a285a60ec30f25e64daa5b0c14516c12da60f78b69028a24d25b4c4b303de24d45b0c30f060617a421a8c11266618ec89c4b2589164d4a566c5f10be62a12560c48b1245299e26e9369038a2aca50cca4f086228165118a188b3b)) (q (ReplayFast.packedGroup 6 0x28f6176920686ef0ddc1f64a3b85be417416d4a39a5062cac2828b44946b0a544fb46d98db20aba516cc7f1c9e08d47174a25851e08a24b8c5f9219d10f627a843d028625c4510d32b09b125c627a897109aa0fbc0a18ee2943f04540a092f49423182c50885e4943300e403a48999132316c8f18dde942b0b7c08285e494230a9450849cb80aa3ef244cc899139528461538032941f10542154a0b80c636ca503c4fb086a13640b390d88f0336047188e51190239943c08dd2913308dc1188c6691172264445850111012816972892f0a1224924fccd5f218127b649b89e78a0224b24e5ce2123c631ba4d8c059023d264e07e80ff0bc925ce15382da92e313d426949679e323ca248ec43d09a9236e194902c906313e4775482d862a02741374827922e121c49147e383fa495a3bac91d090e24a22cec59d123d1c8e24989148d831b042498487144d1b06516848d144919467528adf091a2c222cec911090a24aa2ccc381053e07f464a82ae8acf13e4317455789c21df2295c553232d12de0fe92a08967051426c44498bd20aaa1fdc4e112690e1e05f80bd068905660ac85e9021e0aae27c924283df1084214911e838b154c2cc4159870e0714151829d02b20aac4b8877509be07ba1c3c387038a0a8c0ac82ab07f607f441384eb14c50fee27592dc870f0714151815907f60aac1c38a2e87f718841fd92d114150fee2708650838b05640e283fb089220b425984eb1a9512ce2598aa888932c8441681ef1a950fee0e2830f02b2112441684b70e46293c2f68d4b18360fea25bc1590892188425b84df14cd12de0ac81c5089220b431084b70bda167469d44b783fa4b7493883fa8893154c0e28159096e112451c44b782b2154c25b4387963a29e20e2c159038a14ac1c3855712e2188c26f86511581155e29581c50aae137c4b384df0c42299a2abc5530c422adc32881fd159a0fea1c3c52b02b20e1c51a8b1d14fd0e1e1c3852b8c120cec955438782b207142a9852b09c205640e28553061e14ac98383868a5728bc25bc1fd07250e2619d917e870f44749aa877d0f061cec3c5876707ca3cb48458a7d047e4684754830683df1384588415982b21b04151829d0bc60e1c99682ab0aae14ac1c485530ace10c40f78a5f096e285a2b3d361149914ae51b928515010e1e087824d25c6155c29583870713296c5a68aa5070a0e221c3c553070e10c40f78a430ace285a0f7c1fd070a07ba1c3cb2b085e0e1a295d2e3161628dc58f8a81162610cc2954567870a159a155c2ab0bc6043c27c830f028a42cc26c85112695111e0fe90688713472c8a887e2849b144c85941ef95ae1f8a0acc24d0d824cb41878159105a155c1c481ef265a1c8c2234159a65a0c3c5858b23105a155c0ac8b12905b0c3c08784f9028a2aea413c4df26bd1fbe275935c8d83043c2b7c30f0abb13e4803455ba642099a259cb4f09be2c82126c1c5049a12cc2abc4e109d62c4a259c1c509c213ac2c89331096514ae2a9899289770e048be44b3962228bc53c8adb03fa0a7c1c08d0a889b0cf431f4387952a3864944424d870e09340f78623061e111c2a9877d0e4607bc3118b0b1e9a20b495a8a80888f41ec58f424d8c460c3c9988447049a113483d8a34889b093431185530e46282c7858a2c888f4cc4311830f0c4e1b7c8ef9221239629fa1c3c1c5070e4b8c5898389a6c62caa1c3c1c526620e1c5259287141e28bc51d8553053e17fc2179176870f4cc48258b2916222a4c8e583850dba1c9477d424d886249020f7c4312469071608784f90a26268a0acc5090975043e0f78159053a0a8c08781c516ae294c54d81fd055e1b7c3c98f92838b043c0ac829d0bc6071427d824d090211ac234810b06f6113446d424d849a071427d85530c42043c0ac82a3053a178c1c383891422291c511843314790e262a9862103fa49844c392bc870f2b0c1c3824d038a154c310810f02b20a8c14e85e30d820e245088a470ab628f21c4c4fb0ade4af49304387849a071427d810f02b20a8c14e85e3028a42cc26c851925b64afc223424d83de043c2958a54838b0714259824d021e05641518973070e2af42f68389148207f426f8a30871317b42a983fb15a10e1e1c38a311422291c2f9843124310e1e3108827250a29ea0e2c4b3049a043c0ac82a312e6154c310838703fa07144c38a7b09be2a421c3ca311422287c52341c58c421572087c1590bc607bc0e2810f09f60e1c240846b08d2045c4a3928d07121fb43f792ec870f043c0e2815905460e1c2ab883109ba25c65498b1d149520c60ac81c5021e0e1c2ab82a3053a1dd685286df055e07f49438ac08aaf13ec151829d0bc6051485984d90832111c085916b0be217cc5454387821e13ec0e281590bc607bc52d8387265a2b0c2ab4387838a07bc52d8159021e13ec2f1838725c6155e5a684dd16d10e1e0e281ef14b607f408784fb02b20a8c15485e3061e051485984d925ce1464223811709ce0bac1048bad16d1043e0e2815905460934259810f092229fc59092991469043e0ac82a30966071412692a5029a25c44b992b91362292c52e8833106228d450a84310a06288c30a85550aae1e243c3871f0e6a3a8c3f1845122863cac1c3810f0ee926c695c9285154e279c549497395aa05624b8c4e514fe25cc51a47758322) (ReplayFast.packedGroup 6 0x2b22690c05908d1347e21991589a37157c2d14d1981f603fc26a4cbb82aa053c65d4c27881a309a68ac413075d18d62818ea31e1a49b431a4d13a3ea462a688c0ed0a9932fe65f8153029e332a65fccbf02aa3652677ccef195d33ae6758ca29a1f32cc68c81511a4533de68981511a3d33be69081511a2933ae68881511a352d2601d8b48813700dc04d4ce581ee049a66fc0f7027532e6189817e985b1a843478fee984310648e04c1d8962052a5b4cf8900e52d861c8802f02312d2611b8072968f11dc24b4b43878a0ea259ac4f724bd222e1b384050745220601b807490ef026447048718562452436d4857805e006c1c84849835604ca423d129242520fe075905e8abb0c542ae483b83d20a2c1134837845a0334099404b8096047a3fbc41706e20ec2009c00d00261e823f8c5050fdb23e40d988b08fcf0dac99547df881e16e2161c06100c60b0a3ebc4f10a26135232bc7d70b7a195a3ebd29f0c251b4606f86d100ed1f46274911486f3177c26a84d906f24caa39fc41907d9142e285813b0d1e1cfa3e4c4110b411f16316846a8f7b13bc74547b986220d623dac19b012203b47b7467180be19c2290c5870a411e9e01c80f3029e037409d8abd00e91cce0cb847514811c7e20591cc80cf03ac03381ad1fa91c1e049828b01a519ee2028367074115de1e2901c8a6b03cc0c3813a8a6714bc0c68ce488f704043d94287807219ea105c197200908061ee80eb03bb150450741b581ce1044050801f07d9049627987d081971c7c3834017802e1f5a02ec4f5200d005e8f4820100ba005a063ce2f0576398a02ec48b0fe1005e00b87f118a21e2436b91bd03f61ef200bc0171b161f1200bc535002e0a1c299805d0c1e031c035802105e246ac176405d8902080462887871d46032c06385250aee120402e82010196031c292806b004204948d58848824b31443c38ea3004601b403580690a0a18e473a8e31062e2cd416c88470b1a20ea02ec20118a21e1c2f880cb018e1494036806b00d2017409287b9107e1ed4424883717ca1ccc3d38d811cea38c40da8289081a0c8423d8b3503ba082a3dcc20118a21e1c75185778fee01ac28285770c7118362af90a68a67005c14388810bda187c1008481251d049603580692415005e00b80cb018e1494100806d00d601a43fb861f050e17b45a190b90f0e3a8c3eb85050c723a4471e8d911a1e215c142847b166a03c40ca812503ba403a00bc7f70042005c08f85330fad15de4458e308a6715dc438828704021f7c24585f70a6515de06580c70a4a10d401080172166046229ad1e90a6a21dc3f845398bba176c0a290b3061e425229ac2870c1a1f2429a8201168e14d42ed84ff0a7208040d990b30f7114e610084e70bd6080430a87910e9614ea299c6150f221d2c26e8532836b1e443a581b50a7114d62bb8631040218342f585db0196031c3e486150f4e1e4418e874b0f8a14d430587b90fce1f5c29287ed21661f7a2bbc7d70aee18243fb45778aee17ac100860d0c2a1e443a585dd0f921f1429a829f0f7245ac0858b3189ea4d02592c145102f0c3c18147a5881a075c3d245778c1a031c30780cb0a3e1fdc303860905d601b4035806917ca360473a8e3108f61f9c3e285771445183640b87f7168618345988201050e1f5c2ee8b250fbd1fb62f585d90c2a1ccc3c485ab0e6a1fb474b83e30b412c963d38b25062e04dc8d44b43850e21de5a482008c1b08041438b490c19215e03580691c7a0aec6c8460d8c1a13cc2e891a28c1b032c06388170a4a2cc410082870fee1834305860f00da01ac2548e3d1d222cd43f3460d8c1e183443b858d10ad21de2f5861509ca3c0a40bcb31050e080440b85eb0c2a1e443a58f2e902f181c100848b102e21da598c201050e2d0c5984b4f8222457a40bc5eb102e07ec7c74b4396862d2624587d69687182430385eb0bb618543c486d716862d243e28017004204643f3915f234a13cc237837b01752d262ee80c70042052c6294b4386262d0c5a3c7d70a021f7a5a1c5d123d92cc6598820088ff10bc23f4b358af21cca445c06905763602438c20111161414281887096631fdc28287d6907f20fc282884888ab13b422a485d9c5611f4718481998ce15e463d420190322174100488f8ea21d8c87f859b03e608fc135485d90ba223c2a885ef1fb52176011858d10b92ca618690a29647429c1289264896713d42594247861a091a29fc0e50a7d2c7606c8cb8923b13d448e4b1b89e643c23d1c2890f452c56031921e962301847b34b0f831641ca585c06124711e962bc87a5013d2c260c48a408237016477c811a95af13ac6d84ad58a2a18f2568c3350666034a29ac1b309d214d2566c32706b12b1604e82729587024404a84d8891f139424740e381c6028a560c4df24052af6347865a95770c4c0e39070957310c42294ab789d64c2a559c4110855287e97684fb143e00ca558c4ff21ba0d32554c6331bf51ea627584e716310ff6272931f07fa17143d44aa79c7e33ac6f44aa589ce13ac58d4a47812a291a54bc1ad06052a4e5458e4119ee097c6fc4a91835e05e2545ca8b04b609846774a8b99be09746f74a67861e4342026c04d010124760a1891c94c7013c0404a5f817a4d4252ec4fb2345295e05f903a94a700b48414a4786d600ca520c0f1024d))) (q (q (ReplayFast.packedGroup 6 0xc227b1cca304f2329a7adc63d0bb216826bcc12f19352dde1e69012969318c42db47a3a26a40123cdc009025d1b362bc83a2895f328c1d4cf8d194d0a1601e8361081a0ed42b983a30e0a198c65380df00e907a606e8074835344f4651419f81d6020a004c009180e0f7c05e8082801300246518063030a07a4655819f035206940d68c9f193632748878cb501ba022414284af195e1a241d48ca7195a09e411a803d1ec11a262078cb6895f07a465581a5193a02240d68cb50352326c0048ca3030a102c23e8a0b194d0a161d983d5079a32b4657803d16ee077a0f4cca703d2326c0ce8c9f01ba068c64e8089035632d40048ca3046a0024651828500c6061414d8cb71ece1b320f4c009194607a40f5c235194d07a60048ca3030a48b4094c0df194d019e1e58d148033038406f8c9f0d9e301a006c0df1691002600480cd00ce32a2004c00d193632dc00c80090f3607a203dc63b1955006603d8cb7193600640668f6f0b0e08a2004cc9b001a06140668c0703d203740048cb3095e04a42c2865f00f201cc1dc803b195e471465041e9993e067c65581a1196a066c64e80cd03d208a41138573056e32dc7ad86890e861e8a0f4cc9f033e066c0f581e90611002665b8c0720ba002401d900919410026006879b01ba06146bc8073001244ea6bcc05f001a061406e879b1ec63d8464e8289034a32aa257cc07001a0334659847508ee32d465781a70342327464f8cb701ba47143cd8f630076328203dc0bd019a475a006c0bd019a00348eb8f93095e01ec00644af819a089c00e80bd1d9e003203dc07b0b0e32dc00cccaf081a0adc3678c9f07be00646558d79074b0384653407b817a033403d8228801b0334603800d226a40ba006cc0700be06142b98587196e32bc206800d193606a40d181ab033a32ac64e8cb5193e0a24319808901ba19d2006ccb70b0e32bc2068c07095e003465a81a1074912be066822703c232848168c06874b40ec64f400d995e11f465b8573030a0adc094868b0e0a0e941d38071001a00445888289050612bc65540678596019a82ec40d081232bc658904f87963b621d2c47d07491e6e15b883b194a0a0c04580cd044e0784650801d045a02f47678c070f3610342c38caea077301c804902f994240b611b8ca69af30614144840d1af211f465a81a7193a443c0448b109af32c2c6bc808b201f003465283a70ae644f2804cc0701ba03340f091c5226a32bc2b98cb7081a41bc8858caca00b2d246504ffb9076022c6524e45856e089a257ce451949019e113802d0261006614780eb0d9e327c0c480191d8201fc0338cad003a32d41b0822908fa15cc2578128825715cc1458ca50116329c65b806104ea44dc3a687430d3e16dc06880cd0c6218cc65a85250a52151464f83490375003e0ca8061057604ac7bf8f870d52003c110412b8012002c0954ff984da096c11b89aa9fbf3e4437682b720ed3f6e0c4818b05a7326c1698caa84ef09dc12d82969f9f32c43fb8cae817311f409a4019803202e47674fc7877215046594fc3831609ec3a64fa781160a047bf4ebb86e23aea7d0c06b16fa2d240398ca1006a078401e803306da32b27cac1951f2732a41658c9a9f1f09f465b4135826a326a7b7c07b01820f440188ee69e5b0bf465246cf81d2413a35fc2cb19510a662cb82770116442412d86bf0d721bbc367866f1e5a0c8414c4e45907618ee1638ca8899b022c72242cf994a0bf464e406980b62df40c2818d031606240c38cb51956326c64e84150a8201a404881010a4a147c883863b099a0b3c76d8f6e9f1b08c411a8ca11eea301a7bdc5950b653dce0cc8191196a133c64e4f6f86da00ca725c185026537ce2bc8361081a0e9a6f5c0d3082a18f22bfc5510afd23567258920914f235408888a69bcf37cc6f3827b1bd537ce13b82811be53d9e207874c9e9b01440904d318bce34c27a5c8c3022222925b8c5e705d22dc2796c28322253cae7b58b0b1e4f00441d04f1b81ce283a45fc8c9117e06cc4524e5984520b8a6c5c41514be1492610c5f7266d21d62628c2090cf044472c8f1690c7218c243849110e9218e431848b10cd343e0888d8a8c8f191c6874f19811e024c8174d139a263212785c1f304d93c0e04c84009df713a48954cef83664ab2663c153198d33066608cee9dc71a4c09e4eaf861a09ba756c4f109b13aa60498091067648f2752c15103713a6e015801907213a46049809106160c12746c7951f9a3332732c62109de1db26c6d19b22461d642e08d8c9ca30a8408682b096d313a43b641bd96d206f2723c8e5022222a2720c7511c7f43a461f4e3d899e3b4270cc5f31e4e46f26fdc401231e15c26f7c5cb055d37a637d872a9bc705147444dd39f9e19ea5fac25122012fb656e811112f52f362a8914a96bb174c2d14ac38ba6168c2f38bcd177e2fb45f58bf50b2e15e45ae4a059162044448a40c58c5217540628ac30a3d27b650289ed127d08161288255040936ce2fe92229b2b06840cd90cc9b2303ec3d94d8b89da3c5a6c4c5e9062a415250ac2db05be06a450a812e9b030cb41ab4d6f83fa195a6afd0d71e49355600e90089a9707ec32b4d3b883241d254bc1a7152d12de2f684b69a6717a4279862e9a5f03c40c48f4a959318b413740e38092038a218c4df0862154c1c2856907ca) (ReplayFast.packedGroup 6 0x4a414d8caf0206326c23b8cb303ae32d404f8c9d0042009c0308189032a327c655907d0a8602fc0688fe31da20ccc0a181d080c303bc651829b195e01846558109051a329c6528cb70116076c2bc8f8d23a904260958109196d04ae0818c9b01de328c0308cab053632bc23b8cb3036204e465387b7046a04aa09cc0ef1946027c64e807b099a3cb2030c103193603bc65182bb00c232da095c1391941018603080ef19460a6c657807b0af204241d4879c82130a6c65780ef194615e40eb8cb5013e32740178021004e0024045808d0fd232946588419099e0fd406986730b3e3b52030c0ef1946075c65a809f193a0a6c657802f00120344030808b011a329465884cf07ea32dc293859f0af23b543f44061994e03bc65181031936018403d8f7f0d5232dc14d8caf00f615e47c6821e81df04240778ca70032040c64d828f1956065409540ef83ae32d4084828b194a32dc045807b194e00640818c9b00c20a3c65581950cee1c4c110874d0d3e034400480ef193e0d240ca851f0a5206ea110c09f193a0a6c65784b1099e1e5c65840ef82120a2c652808b00f6329c00c8103193601841478cab032a19dc3898cb701a2075c65a809f193a0a6c65780ef08ee32cc2a186cf1da232c4258879681df042465380190206326c1478cab032a0a2c652808b00f603bc01682208213027c64e8109005e006c0108027005a2df411382290b062842367c4191c79160620c83e1899e0fb2105c021004e002406a8fd483af00b41f08ca304160a3c72283e11946082c14781031936065c14d8caf08fa027c64e807b01de075c7c3808b1e59075e01681d70ae608a2105ccab053632bc077810319361604105868b0e0a1a141f08ca3032e11f4030807b02523e1c7d3900e8b030f846518ca700320adc0818c9b032e00b4115812b044d0f8665381031936065c14d8caf08fa01ec077801907c2301c3678c9f1ed6022c2c08ca48b7315e47c680128b03027c64e829b195e040c64d80ef05fa32ac15d820b1fce41da1f0c0190206326c0cb829b195e11f403d8235002606c62bc8cb680271c0c00983a682730f84603409f996e04e465181031936063c044829b195e01ec2bc840d013e329c00c81b10b72301c15d85811955027e14d8caf0272328c2bc8103193603bc01080270012027c06a80d3082a104465a8e8d1961027e14d8caf081a04e465181031936063c044806100f63e447a28ca71f1a06c404f8c070cdb00147b045b9853632bc20681031936063c03d808901de2c420ebc29b195e040c64d80ef0042009c00480d501a610542088cb519a232c209cc129027216e4016871105160a3c6528cab194e075c336471182723d9a35fc4150a82147a2dcc29b195e0c8e2068cb6827300b409c828f0c76089a09cc129194e15cc6558cb70b0616e414d8caf081a0a6c6578103193602240c780ef00f63e1c23b8cb308fa32d40308f910dda19bc3478b0f064604e464f8347029a3fa2336c29b195e040c64d8089031e03bc03d8f8708ee32cc23e8cb500c23e44376866f0d1e40d47f8814d161e0d1c7f48c9e8b730a6c6578cb7081a040c64d818f0112018403d80ef005e00b400482b7194e0064113883b0cde3e440688ca50d1e1d0c09e84b122360fd46588597199a16e482c8cb48b030a346538ca5003208d4266450d9956444465244af88260ec214dc413005e4052110cf8703af0adc1154103996e329c0818ca319520b2c7b741039f1a040a0d8c0190af21edc7ba8ca0820700bc081840d0441040e0318019095e06c40808c9d01120414081807b005e3e443698f4503ae32ac2868c070d9e0a6c64f450d895e040464e808900f606c4068802f001214346578579208a1e72286c3b11dce15cc1d9866c83af03441468ca503b6027c0eb8cae895f06c406880bf02023274082810300f600bc0558193030e064465a8c9f19561b3c1478cb7180e329c651823503ae32bc61383b31f8e283a0ebcb7d074906c60828103005e2df40eb81b1095d08162b987f6836332dc1028027004200240eb80d301aa06c465586bf1946040464e807b0af210340768c9f030e02243ce82b71fb912be65783a5879a1602102c6bf095d075e0eb8129840a04a460342058d9e0e9464f41d7836232ac0eb8ca90592392a0ebc4030d7e328c0318101193a022403d8f910e8632dc0eb8417083232bc2bc8f7b0049075e0808c9d011201ec20186bf1946018c05b869301de32c46668415196906c60808c9d03220c5c35f8ca3020601ec0778021004e00b40048cb703ae03540698413082a10446578cb5196215e431984b503621dcc38887df0f2e16547b18ca48363105465a8411196212d405786930e8204ec286814d0a5206c47748c9e83af32dc8028101193a022403d81910d7e328c0318fcf1f221d0c7a2802f03ae32d4102857904432ddc65742058c660c5c35f8ca30206040403d802d00121f7c2ca8f63194a41145b641d79f9e00bc20d8caf10921afc651857900c6040464e808900f606447c88f45062e006c01682b716da088465281d723a608146504fcf881a10247e75005801240143058132a00b040418b8105020600b45be85e50abe0c247b1d1d104ad1afe35f8f629edf00240994f67805a08a27b1c02d044d01ee7b18275005a089c7b18cb7051201ea356d1d10d5a)) (q (ReplayFast.packedGroup 6 0xee76e92ae80330c3c00c402b81ee3eca013c0a302f10086217838509d6113a00cd0b309662a5c97b400f835a1492005c2510b4d001e18785e920a900162f085d905b5000e1898358800300047c78ca6800300040018cb1064601a2001c409196d000600080051946000c31d8f8b180e3cfc8174003804e00040028ca3001e008464d800701aa3e2c603805f1ec2000c01d8b1119420adc00540058002008464d8007001e00640024027800e008464d8019831203b464f4005994e0ea40108c9b000e03540608f8b180e017c3a68f7f1ec2282c32c86a9000a01e410e83b3073e15cc1d78cae801f022c04482ce8003329c0078f8b180e000411b8235005632840f08ca28003001c06a8f8b180e008464d8cab032a00049168ca28003003c7c58c07000200ec650800b83c2001c05f82268003008464d8cab032a3e2c603805f000e03547b0800f1956008464d8007017e022c000800b194a006465081e30056009c32c8f5900d6303c651406b8576086a015c007017e3e2c6038235044e328a013c00701aa3e2c0398c068033003c0108c9b19563e2c60382370032328c15d881080333fec007ccab001e328c00c8089193a0234658808b194a001c0608b7d227a32a42c1860b058a1794268837680330adc00380d51f16301c02f80ed193e2c3c653400f8042326c6558195000e03547c58c0703d648b2004c3b31db1001e03d8007195e01ac03b8cb1196e001c6578413001201b403d800f013e44446528597004e328c0158ca704f23e2c6038235235e09fa007c077196202340038caf082600ac0368ca7004e328c13c8f8b180e08d400c800901721334007850c8173001c657807b00d715cc68a400f8056329c0138ca304f23e2c60382350032003c004806b0f39027e6558413001206640c58cb5193e408c2a2917f0a4901ee003807a80ef001c034c023195d00ae0038caf196e10246588023879a3b62003c00f0012001c05a8022800f003c0048069056e04d403b8069005632ac7c58c07194e009c651823504f206c400c80070012065c0c48cb5193e32a47e3921c80d3009c65181b11f16301c653823504f2087c35786ef00ee006465b8007076e32b41dc8cb3001e00246448ca100d2327c0978c9b032e32d420a8b491fc501de0078009004704bc65b80770ae63e2c6038ca7004e328c64d8279046a00640048c27081a16e41dc8023099a11f46598ca5196a150420a8525222245fa03bcca7004e328c13c8f8b180e08d400c805f196e15e420687e90cda1e82035c2bb1af100ae0ca8102804f00ac1458ca5196e329c00c8f8b180e01ac1d98077194232a41e683db07aa32bc6598cad050a009a03dc3cd195d01de01d823700ee1984369827680d701ac7e28cae80d700ac1458ca501160a3c6558cb704ea329c00c8f8b180e017c206806b00f632c4948836b1d7a16541c88f7300b63e4465086bd221101ee015828b194a32dc035840d051e32ac65380191f16301c02f807b0532328203dc1e1221501ae7c58c07195a0edc035802b05163294653807b17123fe4650407b9f16301c65683b7007a01ac0158cb7081a0a2c652808b051e32ac13a8ca700f6327c04f8237194232a4013861b0a9612b204fc0191f16301c7ca867080d700ac65b840d05163294045828f195609d465380191f16301c2b98583044a027c65880b9195a00f41b083b700d641fa05ccd1b2521027e65b8ca501163e2c60383e30b2e0d9c2d4806b13ae0edc656910b194209b412d89b680d715cc20680191f16301c02f800f001208dc650910b195a0edc1d186ff025e3dfc0ca8c9a805701ac65380191f16301c02f800916fa3dc4658808d005632bc04f840506ce08dc6508ca9196e44d47d48c0f05960b14166827d0ae6160c6558c9b0bca06547bf86ff07461e541d983b9076e32d46598cad1f8e186c90d402b80d6002420980d30056161c257409f80d600241f1809f196a105438380d3194a32dc2cb85a51039027e653800f001232dc04f827d06ce101404680191f16301c02f800f00123dfc37f81090f2a02e41d3410984fa00647c58c0700be421c32c85730f45027e04f81970269040e15b8e4b193503be798822881733e4c05c409f832e0664169407b994e0a0411f808b1fb6037415b806b00be003c03d823719423f7c0f0840301de042403a809f195a016c0814109880601ac0078035007a32b4081ca470a4232c42028cae81df19643749076813f0ecc1db8689195e32d42c3902280f7329c31d8cab00f6024491e407b9fb60adc00c800f054641dc37586ed0cba3ddc7d082d71935009e2068cb304fa00641dc8027194a022c03d8ca31f1a309a03dccb307723ea45c48cab0596326c23b81951e55009e13e8019004e44f47c68ca280c30f341d583ad06ea1682013c3b9184e06a2010c00f0f35004e0c6912c801f00bc14d8caf013e32740078403081610140098cb4801f003c65b401387c232c2007cca7053632bc0778ca30af2075c65a800f041601840818c9b00f600840138f8d0026062483e8c9e801f01840778ca3053632bc0818c9b00f604240948cb70af2003c655828d194e32947c6827f0d5e1c148978df319623af46564109996e04a404f8c9d03ae32d42678cb1096201840778ca3053632bc0818c9b00f615e400791311956165c1468ca480c3) (ReplayFast.packedGroup 6 0x267464387a109020bac5f08be5172e11f46c38aea8e9303dc256925d096703dc27984350e2612cc26c8513029212b410c46f3802e3fb2372c6250c42361c580465394d625dc5a78ad8869f144c31e4021a1c23bdc01040f78c4603dc5778515155e189437286f30e920d3c32983170692460432146538dca1bcc31180f715de1454557834d036625e40038adb0ca63c442528d6117d1194e00b86230c422bcc0038adb0dca1bcc07b8aef0a2a2abc31285bb067a0cfc5368af50922194c782810b09fe18f47ad85d91ee2168c0738a9094db188c19d8a6d067a001c56d858b13a608b4578838d10b70e1410b8bc08dcb188c2e385bb0f161b943098af51e22162c18b833b13a62bc478a8a6c869f188c3108af301ee2bbc28a8aaf06960d3c18b81b30c7e190c4bc85dd0bb2330c40b40f7996e17642ee86230c422bcc42d80cd01a20cf4129911b005e03da42dc017199a188c42d8b0b0c86145c8464b0b802e3334311885b16153336311862115e632dc2ec87c8996f113456a80170c46216c31f8b0b867e423239fc5610e7d1456196863f002e48a465b85130c46188457985150a2e0cb4748830b0bba2c2c12980d303920d6265bc623196e18845798c53a45242742ee85d918a6330e03c85a0996f48a4196830b0a323bc41ac4afb8c42243a2d3c6250c422bec574928d0b4d2a4618b82fd15220d323d2c3610f49194e2dd85c50ca532d67398e2f0af239ea353c3130d4d32ce32780a2996313c43174caf89e6434a656c2331ae532ae1878dda99530c5c5924ca789620fb2652c4b1027505e60be8c7102f1155e311855699470e1474347cd815601d200bc7cd0846005a2a1c54323e5031e0638d7e936311944d84ca18c06187264fc23718d9327612a8306993701649a14c51a18a4322626c4351d410bfe17f85e4989744f46044c499be2186c6fc42b19d0e0ac42e385cd1d0130f627d8470984f43ac0e24c1f81223612603c09900012df612d8cd696f7021c0468cc28997132c20c837696ef0c341804b6d893a2d6e27b847093d3121c24889e89693014c103495989ce256255ec535157a01ca127c563049e168a5a0c30d04a209ba07bc0f706112c9e23a80b4962315440fd856c961f140c2808aec96170cb457bc30b06012b260128712809f013c1ca43e987d22b22566c8e511e2121c4734ac989e2144426b4073807203740394a479d0e0ac20afd29502bd06a614a81f90351287627583851b9a4382505c0b9187927e669d851e8197121477e80cb0779275e4d585511e8d26ae2a8919693470d048bf494983f6307a440c0971e15207611a81f0902344f413647f7805e007c09047df8a9a06743d047a78f4e1a8a344c06d051e1a223d3c68501691e8e08889168f4334440e5854c8f3b247c08888b88f373a8c89347978bc20b4a3cacd830d310ace8a882b28d7b28e45a842a7830e1af209cc2a702711e0e0c387a6844300f411045f78bee46b23b9c4e11a3d10f6016843c8ebf0c4c562474189da42c2396c4e92121143627b850c8e4714f478d40c581ae2202061c0c301891c7e239871e8a6b053c29a471389e642da0f5c16103d51c4607390808e0f13b46a9443d803610f2381c31115991676188827286eb0dd42ce41478a36051a377c4e719cd1bb627a89a286d30da41b9846e8dd72b8c57b850515dd1ba6101820703c62b221e2c3c520191b3e0728d3e80f3133c03c46bd81b23a9210cc119023a016458d40b5831e3392031c47d00c61af405a821704323d8235ec7051616198c10980728137097404d46af80aa0dac1c846a9834a4442344c5db16f519d60cc86330ce919ce147822c8cdb0da47ae463b89ce0e142488d5e8b73376430b45a9943a3a5215fc6e5057d156e282855a8b4f3c0462845838a3218f22adc1b31a2514865cd92111f49143624f846a899b1d4491d44afa3661aac23544ab8aa23b7c8cb44a98bd243d2246c341237d115621a92531ff9113e2898e4288070c441ab43e182221152133c09909de3aac13343a9861e01721d1c4a9084612aa1bac375091a1c8a1bac905090e241a191c9f9269a246216fc54b1de10b6e02c84651df2047a16bc10b1356162c51581fb203e43fa169c2dd05be0a3c077422f851e08ba167c1fb05310b361858d8085771d7c6d942998f06189c3aa86df05310a6e0fe87510dae0a666f7856a851710d4504428789060082142c18903710a063038ad484ff025c12e8aa684ef02fc81f41f1870a07c2138c8b50222246a05ac40b08fa0e9a057c4970e561cb437d86a3074202d405781b8844b102c2978473074237a424b4221877614cc7c481e8843f03cc143418180ae014c0c0421d8efa170c2b4421b862234ca105c0511f7d07ae07d819b0295076e82983ac83af252427984f713da24dc7eb892c83a328e45ad410383f6040c15a41b18362074462682331b81074611b8231189506c66dd8c49046a36e20d4c55b0ad5065628e81ad22fd050e128830d04e104e67449101064e040489e82e2826b170c758412ba4ea17c42f98a850bd604a619d863e82130c540be4103a2ca15b207bcd0d060102e6017801f0231027e04a8419224901ee5938505168101de03b893d123e120c4954079834e3db203bc0771fa6246203bc4911ab901b62ed85e305b901ae3028069990e0b7200cc2a30031))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a44bf4983a27a168a49cc98f130511be45a81b3127109be7ff826e868718241a1846e943b246c243892694230f948c84907920e32aa505c251062e2dda4fcd13d226a09aa036c06d01dd276605e932e86830d0c1a089ce93ab17a42f249d38bd210d42f249cf883e109c069497f93b2122c4ee497d851209f472a497b866e0ce406946ad8a4a069c26c40698546302403486ac92f309ac5a4826e92eb3484235495d925a121c4904951925a122c49f4949835a034a20ec1c10839241e8ce91f2883b13e42a685170839236e64382e290b70cec65547d78c3e3cca159c42f02220acc22847d1861a2c8a3dac4ef12b9046608c8c108f4b1bac281850915c9000e0e3800286f30de483a476f94164caa0f8c6e525f607c21a8c4f7093e3b3480383511e2107c637281f108ab0cec788444f9d1e0b8a0f8c6e50c0207c43b785e909e642d422a844f000e234c47a82e7039e1ed4460476f8f4a1b9430081f104064464240849f000e234c47a81cf05ce1dbc3dac1f91b7a22b40d9890a8f4b1b940f885e9216a13dc6c48f11062e22b447a80f71df6242a3b7c0f713aa274c4e888bf12a214043e8475d8c0218fc72181ad228a18fc126828d05ad1d2621982ea8e7f18fc32185dd0bb2330c18147138bd22972372c6d9122106568d0819513f11b666a588c082b7056c25f459b8e9e1d842cd44b39a320862237c5170c8110c692e8a6084130dec7a78a2283e307c41968f1104110f8608888ac84130f840f841398412182474491990272145c0a543e1865a0e3e8bf8592837f0cb40df83098a7218fa0dfc32d000606fc8b682ff882a190a104c513245107c648284b3156e07c407b820909060b3c4e8420981ee0e1490b89d483e312cc55b82ff01ee08243be87530e4207c45b1858b061107c64a881f107c1082617f830f00ba12cc17f8ab701ee0824237877d0b1610c41c7420981ee14649b18208802f005c60f46a9802e1aa204fc017013d1b3600b8f708ca7005c6f54651802e284231dc01715a1189600b87b48bc3005c50f45c3802e236a0f7c01703dd16fe00b92ec8b6b005c61c45a7802e464a2c4c0172221158e00b911e8a87005c84241c1802e0702069c01701a5107600b841c8067005c019451b802e3a72237c38508dd139612884e48a33429c12885e10bb2169477780790c790bfe2598495156e0bfa259c519096618041c28129022213b430080f72232120485e4519896615bc45645158eba36ca272c24d0c7912ce25984eb122222b40888d97120d12ce27c830f22e612cc4888d65121912ce00b86072342113428b908e88df2b04577420995d2082457144318ea61c841848b9b03e248ba1c7c4e501ee38e451343799db2162217fc38501ee1df48a087210b7e425c17f430995f20a1c573415f8a260d3c0af86430bb6168c17e87d685ff2bf41438aea85f313ac1c2863b0b7a16fc918856885e7118c79242eb83f6154414f90fd1cb50b5e00b908e849b169439f85a284134cfc2184147861a314207bc61f01ee244a005c25124ca002a08cc54321b103de0a38601023203dc2e385c3089a0b5c1d4863f0b160d3c19d822d041209344a489ce849b0e343128483049a194c0888ca285af051c300844d023203dc28a85c7075218fc1a7858b062e0cec1c6822d04120b5c5558975139e06cc0fd86d885af170c1268111143909364be895110b625a2104cadd0c4a25ec537838517da3a1c5a74147823218840a38b010ca2093407b851309fe18840a38b0102322b7c3728111021608242d3424d8c42051c580811915be18942e2899d14e63a7c8338788841325fc0d791f2828f04640a38495094a0824085838d17e24a8c1c28ae08413051c08c80f70c42188c104862d071a093426384c5094a12549598bfd17e20d8c83a85a5180a408c74c840917f22f1c1f38fcb0d9909360a38119092a08244ce91a1023203dc1c681470c4618f47ad84a50bb20eac2648b9517e2300460285a317f22e8c2078e9906c203cc0c98bc70d9a3f3409e4209828e046424a8147023209342528b9516ce18bc85a820922fe0bcc68d4209980a451407b851b0a320464310861f20462fe42068209003a00d416b85a5179e168c26782830bc20e341848ba30b6a2fc419d822f01e61dbc1b0838f178d0b5e00b840d00ca188c12982f905e6034c5d18be901aa02240c880f305123b8c05b4209823230145b382d70bc217642b190270c7e08245f8833b045e2edc5e381fb0f490b5e00b8c05081a019408c91450b46095412982f905e60e3410480d317462fa45f88bb701aa02240c880f3051201141b081f51ead093607b86430c7a176c2e884d505ea18ba0a3c0f7028e057e2ec834e828f03dc27885130c86168c1a782f31b69046607b84f3086a0464237815f15f6015453392530286234c0a388ac82bf2bec07b85e9086a13cc08c846f21b20e441b5836f0e26136428984ad0c020bfc2d2414783fa02645c1411981ee051c227810b0a2a093408c805700a22bec0a182d70c4a057a08cc51501ee051c227824d0216189477a811902922bec86482d702bf23d4456890b013207f40d9815e849b005c0a380f70c02455c21a85e90c4205145308115022e09342f292ed07d6243a126c4f322ae1bcc1bc4147821603dc27984350a2a18942598ed90e92144c12687d7028e) (ReplayFast.packedGroup 6 0x1c0e1893b13760e4e50081fb0f7a154c56c83928f7b2d6417c8b2085070e1488641c383860a0c3de49bb8f7a07241418f970f12187c6028007261a1db249ccb7917b208dc5da41c983861ef43078feb0b3a24e41768249039124e690384031dd203942d341c9864e3a243dc8ee91271070e3de8feb0b3a183c12481c305da0c9c74487b90d9e066c0e4854300363314208814b216a14442ea84d28387481c0e184210a8525362f48afe9277091c3de448b9276122c4944525952e1492197c9fd05f22782146c2ed0d4d0a0e7f58311129a000c146832f08420a0a4a6c1c70c1e28f23dec7bd1ade352c4dd4135826a2d447ce47bd983e001c3de8d4b18111ef63de831309511ef625b8d4b0f7a253260fcd4b183d28064f282f91401307e30f8f970f1212dc4d684eb0ed930264ac8e8a95570c4c5554c05828a1bb45fe84ff0bae310c18b8816980307f4453498f9a96263a5fec31323d919468ab84350ca1236e15188db0605293e3118a4e97f71824186833b18964ac25fcc575172e317a3cbc5df0f2d1f9e75687e709a925ce4b98faf05b1178612a85e097e304447598b4e97db380463f82371c9d2fa6316827297cb13bc1ff4be1834e034a222c4ef0889113e22791d0979f44f499d4bc789e213525e0c09d1e0d2ede51a8a4c97470f9449a4b978aea31ac1188c7286f3181c2c6855f06f12c161318b0525fd166e2cd915a89cb09445cb84e496af3b6c82b418183023fd254dc58d085529fe199917e84df02fc146826e838b0df40e24a55946e290c2418a54911f29fc17c8a9a8a2b154c447851496770e145e649cf86660cd44e74b179d262c5a58fcb3b16ae120c58f499f89062a020f6c22b107607b42d1497f92fe27fc4f7848313c526564cf89890906265258cc3851631000665f8cf7000108be117863e972f17642d1438b871632ba5cac5a30b4a15841f64b5589de12aa5a8c5bd20512d2e30f862316a128e60668257034923fe1808345034b0c040d28306912f067425743eb828a13d421d83eb09b118de0688fb88af715442bd90fb0ad50afe2fc8637057e1eb203dc07b147121f66bb83b9186121b623788fe90c7218c4368897090621f259fd33909a901ee03d8b4b0a022ce251cc07b16a91af61c2891e83a328e40e886bd0a022cfa08dc46502352e0e1dc8cc096f7085c45a4b6789f60e325a4cf3b06ad2cbe49589350a12252a587cee91de12bfe27b8eea8dd714743754a1f97f6287a57ecc6b076a31a2375c6eb1cf11bce2d185a5012a1bca57dcafb23fe48ac6304afb9c4a327c6f24af981ae03746644ae18666194a562cac518d92b3672b8235158b38dc1db8e3a8f4b02fc06681cc8dd71e943758b0f15fd2a46613915a94f700e401b8000837703740dd4a21a046390a50fce6b18fe0edc73948ef8d6208f2065c37f01951dfe73f8c54841310d4104836b09b119fe2758a1e8b9329ec69c421d8c261e243c587510439114e2e484528c9b46c463346118ab216ac6d9452b87ca0712141cf19158a034a0e2d099038a422c1419322884b18842a98569084a1932104c43514420492021c04311de010c10487750be6184c3c486d70f1612048af810b21b2155c49940438412183c0218acd0086082424088e70be214ac454862122463e741bd84e315f114ae021820911ce17c43108481224614ac270837b15f114ae5708d5106f6042c61e4365915e121c4584043841217cc30987890dae457c70c87870dc20a7c1618e650086184c3c487630c42154c84c912303ea1dfc07a83650cfe400a104c20911de082446685f30c221e2436b846383f646f2104c4630412185c3c48751241e35bc4d344638a56118c1048621152234e24dec4f71fc914ae2f484430412118c3108b2f13862bf44a744638412352c30b87890ea218843b6852b09ce118c4de89c3137e127457d4b2f8aa607ec1c948ab915623da591ca5704592c2e11a8dca84f308d413c4b01846a3922221c4f72169082610485f30c221e243a8915b03f6110c4614afd89d234e2104cafd09b6082257ec6211a712bee698864e88873a7c3c386210be60a7c221909695f32c6c474449186e611a217cc49105f1026e06b809a826b16ec09a4a6789ea299a005c30d001510f6017843c95eb02245bd40638816018a433c4ed10cd0b9631090aa80d70b940354af380be3d82578c4e9218d06f606e81bc8a17064c28543fd86fe0ff2577c621228d2b960708fc295c728744a149398336150a104c6170f121b5c3a886210aa608248cd456392721244899439580b20e52221c5532246110c326433d867e0cf42b1499989de13844cc4ae18efa3e743a985bd0ad12b7e27584e713b92a1e0a290f28fb704c47cc84390fb529ee56f8a8714f52b7e248848b14ed2b760858cae930b13ac4c2477389fe1dca368c29f14d90c961a4832484f309e43684adb8922493a543c487150d2b66490849123c12b4601284d6958333ac65d8cc71b2501ee03d8ab78a062cba4c2c4ef13092abe27384eb14f52aae176835692db13bc4b64675881e19d24b6c4e712d92a4627584ef12d5263e275898e948f0a7c0888385148d29e6277895a94e74c741ff426f84de09aa536c4ed0222454a530c11d000129764e58aba94471b543708efe943f138453c49e9819a4b624c7c4ef12a50ec606883b092ff)) (q (ReplayFast.packedGroup 6 0x367c6438d7485e748445cd428d85e62b7c0fb82f30f520a3456f930d22d21b1c5578905861e0a8c0a28cab060e0c5c11f89568d8f0bcc3d4828d15be0a549869169255e404436d83170d8e0c3c0a28ff306091ea64bb87a8847308e45cd47a989b645a418990070f510bce48282f309b645a487387a912ef4c348b48de3037d24168b4890505e61ea4986897710b632ac5528317188613fc6cd4977a61a24143d482f322d2136c0218147828a051a146c4e7051925260d5905a920b0bcc8b484db21cd215e0178857195e0fb2229c72508a51bf60b28eea8d73187c75c46b581ba3d521f0c3e1120908c61188afa8c4b329c09d4611882a25222cdc01d208d15f6045903c860312c428e42419c0a394c1308cfa800b44041298e8906160c9c002862506b10016185910104aa0a8c83a8301064e16842ec8241000915ee08b851a8ad7131c28e43978b560c6a120c30b042b0a8c5e788da842326940f88aed18422b9c2a8839715d216ac4e881fb0ad6166c548857b0e9e1d6411f867b0eb61ad437e87050c2215f435c866314d60854108910104822ab414a81a9018a08f21cbc39715d6352c4e8439793a2179c1cb8aad01ee25dc51390b509b60b3a4bbc9a515ce154407b852103520b3c0ab84db1c1625da1cbc9d103e22bb41cb8aeb037e12dc5fa8a26872f0c2c0f88aed134a2b9c80384db03ce289c1cb8b9a83cf0c2c1288feb12f2079c85349a58b1626944e88ae903e2154c0fd8aed1ace162c57549a595d6164c6b7860d144d268662c8df7077237e2074c0e91d7d266618682512061265e173860505e1265630f88d5171d158e2b18994931f019404684051efd25ce2c8919e92cb06fc021496398fa320425a8c4090cf0e14433454389c2150a4b0cd55221520b634086fb08fa102c79381de8aeb04c4099801b017a3b3a118c82d0aea25841188b9708ee30c24b0cc5f08ee30ba2bac575046e08d490248fd927e23ac18e88fc905b20b423b8d6b195a30ca3f6c7ed1249256600d802f0725255e14a8b0492ab469c865493b9dda283a47fcb7b1151232641d826c917b469c1f6488f9ea609ca43fca39029649ea416cb971bed1ef63398f108f6b244c4a2839f12590cc6304833112e646623d8c4f5167d15562ed85548f3738ac2058e308ee30c5c20147618002191c1da8cc0860344f451283008dcf02e48e346e18912286a343c60517e5192e470811d0f3a029460388b88be708a499a80ee8bc709445948af1062e1ec431c438987122fea2e7d0e11dee0a1a16cc8c9118a232c26688c080db18142f3806d05b117161c288c28b7b187c83645a983fa07ec45e436981720da2035c2a3064e01ac744438b822e0e2a2aac5df0bc62852295c4eb167513361c085a913550e4e1c8846c86770a8c594432f885e17ec2e743198aa215a45e687570b8a3a0a179c4e709d628c2166c2a306762ca2034c609067601a2161c4ed12a90b062eb8566851b13ac55a421395b62c5a0e1c1c317ed083e0188dc8837f07d4307820f099a0b340df420f83ea083c6c484cc841f07d4307831902722aac0f98317051a0e4c2f68f970dce310c3c48787081e1d4436b86e122b60cbc447829f260a3cf48c48eb10ae20b0c1608213041e011407885550b661dc434286490e660bcc434428d8c1e0a340fa431983ea1334307813915560c6429585930626458420f85c28a57094441644cd840604e21bec25111fd0de660d8656863743fc3cd874e8633346c1288202855b00540f9813483eb00540f98656821b07e41324015802a4c3c00a82a3021a13bc270898f1ade07d405d8319055a26640959122855b02ec15689a513423e5c3058789099a274a18cc2a3048e25844b2860b0abe274a0facd6f09c213bc273837b070207d40ffc5e909b642d20fac96112c62f7c3da410d86323a2c6b786570c8608740ff810b06f60df465781f5048e4ae47ce87990be21d844cb887f167a2cb4086852a83eb08741bd8643021632bc6b78e8b149e07d218cce8b1a9608741c289e4855b437c89141f59ade3a2c79c8f9c802b352c00a413d9a3620ec1bc40158272010c32b801509de091c3434015827a195c0fa81ff1ade04e430782e9043a190c1bd838507020df408582ad06320c6c2f9931b0c26188c5b280f70f0e1b8416180150b7a32bc5b689f28b7b27744ed8dc513590c6e6b781390086091c4d3431992a6253c657931b0c46255a09ec139008604e46b78247135100562f986130f261bdc3c486d70d2e39446ea90931e3a0054325831b06321b4c349813d0c8a1cb210ec21d0b7a16ec8a5476f89de291a3afc2a313a50e5e3aa83968e7f13ac27788ae8c8735442dd85c71cb918ee8b18429084218ec32185450f7119d6235897516c211a2104c4f30411018e0cb80628a87188450844b388321dba0adc4e302b50e3e1448674856713b4159401990b6006219ac4f30966436217fc3810175070e1db8bee8273070c5d281c30272183c17f91630ebe2aac19a83330ca6273c303859285ff04e417f810f05fe070c09c832d06261cfa17fc1c3174a04e4307828c8273070c09c81c99fd607242ce42cda2c610a421084230c760e3a0e4c32d04921ee46ca82ff0a8504e609c81c306160cb439f8d4b12b235bc4d989af136e18847c041398c1e070c196917f02720bb416641c38392) (ReplayFast.packedGroup 6 0x49e0158d2d029e03cc717812720060484633412d805634b43488fee824f00ac69680dd0a66087c7188e290aee3af471584b107721e0a08dc4b11d7903fe75d8e2a81b703847e84017882214a404a803701fe370c2a5801704ea036c0cc81971c4e35d4080897b0259036e71780870236036c71041219c52013e1b58ebd21b2013a08dc473081601947bf8a9f0dfe12c438f8ebd1c5103fe043840b00ca00ac6968037031a03640aa8f55037209d435186cd0d0a068c6ba847d148103e60158d2d0a52054c07c8e2f0a96370c61682a681f300ac69680f3081611cc28584b11d7a38a405ac71f1e92400a015c0b51c56104c07f8ee7016a38ac07c811b0056049c1b981230fed03fe211812681ab00f40f440b581f238a408d8e2f0056049c29483b50242110427b846901fe05846ba8477168e1cac37d8681105a19ec05a8e3101aa38b20b0c127024213dc07c811b08d203fc2208e2906c238bc1da8fab1b8608944d6412181f238a40158037206e338c2658037005640dc6718399023638bc093852902c235d423b81210f3615146e181691b22367a0b4c7a7054d058608d8e2f01f238a41da802b03aa319c06286590df61c7c718847b04410486015811b1c5e03e471483b5024e14a423b902b0e02161439780b50936367c00a80fb16d503e608d8e2f00562d0c715871119c603e47168ec118ce0f144d240f9968638ac08d8e2f1d82319c1dc811b1d82319c015871119c62d0c71580591c5e031432c865f0d021a9439781610882048407c80fb1aea367c23b80b482c3046c717802b024e14a45a384971aea11cc07c8fab1c621ecc6cf82a71b85046e08d816102d23eec714416982d2338c265811b02c23b620b4c037005640da08dc161005605a408d8e2882d3049c2a58dc30a8238c40c680371e3e319c06e879b02c238ac0328529076e00f403a86590cbe197441686a51aea06ec07c8f99025e40843e783431c4e3dfc18f891282c3049c015849d023900ae5dd81270056338c01b8051196505467608c66805705846cf81511b8605a4633802b1c52049c16d83a51c5d0b6e06b814d0a5200dc5a18e2b0772031432d865f0cce1a940dc8533031638c471384150d520a1670f809b813638820b0c1511b8605a4633802b1c5201640938529054e1a8c32e80c507660b6c71783b90cda38aa0a8c02b1c52053409381611b3e05440c785450a9638c47178b270d061a3c66f84b1096a3af4716416980563b0471440419c6609f4710402b8056035c06c87a918cd00ae093802b1c5e05a46ba8041029a14a42a58dc3031234044ab8e2082d300ac7178127029a14a401b80f91f5e38c43bb8c670a96370c0c681b90d4619741ec80c4805700dc0158d7502d20a14110cd9f024e14a41dd80c50cbe1a941538fab1b8505a60158d75029a00dc0d1816102d2370c1fc8e2d0d9a1ddc63382211c62133c1f8825324aa1aaa142c77718cd00ae01584771c56049c1fc8e2d02ef108c76c402b829a0a1438081771c560fe47168ecb09620ddc6cf818f00550dde7658127177605a46584285829a049c29485850d4a02d41428d9f02c2370a0bbc361076a0e842068e32824f0ddc0a689b70766049c67183df18ce38844ab8668824f0ddc0bb8bbb2015004637d868107420044093437786ee04724e8d00d230d273e14f8a2322bd26de4db8377064638ba4dbc377094d0f1623984771c623ec46ba4377878a0ddc7168e29136e26ee1fc8ce2936f00dc02890371b123ef21bbc037082210ac1bb89b187b638ba233c51d13da38c21bbc037082210ac1e2848116360fb41bb8ecb005e11a4715846708ee11cc6ba89ad9f5e38c2233c17719c638ac1d98e2907be319c71980c5081a196437d91cc878b0f5401b83c51c561194717846700b22eec52f8a57141e1b347188e2d08e618bc6388ce3134a01fc63349a5877226924d4c3b908ee26966e980c4839b297c0e64977968638aa4abc25904c2080c6ef46c787be1b1a3d4cea71b851d3671783dd0d8f00dc04143d981f226c4714806f076625da1d2c3d905b505467d58d74806f00dc71940d58f66367a01bc0eb18ce039c671803701aa1b1c0a8918700ea0544715840d074a38c4710827d01d6319c02f80e719c6021c0768dc301aa19643d4874d030e367a0a8c1511c5e1b1c71480e719c60f2c4ab43a581da370c0c680e719c603ac633840f1c42054471786c71c52017c679865d07b60e944bbd18712af3b64265c3f91c590e960628c6682a31b1c7148e2104fa03ac633805f01ce338c01b808701da370c06a83bb03d219640a88e31081e06343a6415181aa03ac0738ce301da370c3638e2918ce00dc1dd81e90cbe1a9432d86670cba017c71080c117761ea46cf8151030e0fe404d81b719e638b470f8349081a132c7138e2b05f60dc41d247a98cb6199c32c86c71c52388413e80eb18ce017c0738ce3010e03b46e180d50f522b943a68e27031235d41fc8e2d08f6053404d82fd1c3d1ea620684091c5646dc71646c79c4209f40758c6700be039c6718037010e03b46e180d5168638ac20687a91c5e0ee40f486590d8e1d323d4cb431c561034710827d01d6319c02f80e719c6021c0768dc301aa0f4c3d4866f0cce255c02d83911e6a096458e82db1a59255e0438c67006e226457947a981da370c363c1870312))) (q (q (ReplayFast.packedGroup 6 0x17c01c80dd00ea196432f86fb0df2004c35282750372034c2098e331c560d9c33d888b0a0216b41f340a5802e00ac6968d751d82319c01c80dd00ea196441689768147005c0048e2d005634b425a878302a101960158d2d029a05543888ce2802f00247168017081238ca01fc0091c5a46c44dd40179c66005c713818b001238b4046802b1a5a0a240558e29016a338c01f80d900ca054402f80e280cb02ac71480a31c5e38c41d9806518ce0ee40524065816a338c0158d2d01b202ac71480171c4e0a240c58e31001238b404685771c56019433786671eea06ec58e40b5815638a47188037177603541d98415139602d438840d5802e389c144818b001238b4046802b1a5a0354633805f00720374071cf4103d103560558e291c6200dc5dd841513961c441eb80b5862a3b1c21540ab802e389c144818b014638bc0048e2d011a00ac696837b0896026c63380ab00ca38ac1fc8ce3016a224c61e83cf10a902d61d991b081570024716808d014638bc00b8e2703160a2404d8c67015603647a98ce281570024716808d03160a2404d8c67210e1a7c1fc8ce31126053406d8e208137017c1dd80dd1e82035200bc0a31c5e38c40048e2d006e06b420a85891c3e026c714801718ce017c1dd80dd01aa19741fc8ce3011e38cc2be81870312367c6ba810112f6410a00bce331c6206b401b84150b1200247168e1f0b2e00ac6968037177638841ef8f751bbe07643358ce3002e10aa04dc151014638bc04d83b912ed026e0158d2d007238c40d68037082a162470f81e90cb6199c0558ce302aa026a055c6590d6e06b401b84150b12387c004808f1396184412c918504ea0912052d01d1c55028e71883db006e077204fc0d901ba193467140958d5a147200bc8930c9e038a004c0951b8600248278016812b05a4004404f89620fd2011c1df08fa1a2c382902a801b04047d6400980560024671800d009202540118e29079205e2011c09f029a02541b88417009e367c0118e31032600ac69680f31c5e400c33c868d0c49027e0048ce3001a012401b80a0812b0024671800d009200dc05080231c6238bc715800d005634b40278d9f01e6053405a8120801b008c71883e30019008e20c802b1a5a013c6cf80f30012338c7178037012a38a401180a50146038c0a6801f18ce400c10f83ed0cf202ac2589016804700ac69680951c52011420c804f1b3e03cc044800919c638bc01b825901fe007c024805307da4cac6338ddf0962165402f83bb0f06370c04f82750496387c0ec82430d7619241b0802281ff0254714800919c600dc050814d024e370c0b980fe824f00ac6968e2f009e367c07990030cfa04b207fc315177618ba04ac00919c600dc5dd906110ea4394840404f8012338c1f18037009e38c404a814d11260036633800d018b037c7104095818a132401590d9006e00246718e2f1a5a02545ba87111ffe38a400a844b131202be1869006812b031401b800919c6013c71884111c5e02541f18163123a370c05783ef01fe319c06e800c81ff0124071824f006502be297802b1a5a0d7c1b583711c5238ac22583b508e602ba062c0370012338c0278e31082238bc0158d2d036a470476583ed02c638a4715835f1b86112c1da8224809f133c2c083f1003e158485380a2801300dc0048dc3009e38c40628d9f034e1b3426784111f06094c12640c58012370c0158d2d02aa38bc0798187025a19f480181271c521a8475e868f19490026717802b1a5a1b1c63380d7001238ac1dc80c501fe367c0a9821f0276046c71440ff8d8e0f8c0bb8e31099e355a004c3e30d8e05dc7188c6706e200240b0404f87c605dc0158d2d1c5e03640c681550a5e06e402786a31c521bfc38f80fe82ef319c06b800d9c5a38bc0158d2d18ce00e401b8411001a10ac1d980750cb21bec340870d0e6635d41ea84111c5e00ac6968e2908961c7c715906b1d9643640bb8dc30a5e24620bbc595012a00dc7ec82751c66103c10285b28047008c715400d98ce0034717802b1a5a00e471483bb00ea196437d871f02ee38aa006cc6703aa377c01b8e21113238cc06f827d001a19843698645052e338c12c906083ab017c1ea8529005634b401b8bbb00b610847108191071a3a6c1c88d550cda38cc317827d0a360dac7158c7108d61034671839d05be15046e18e31031a055435a41bb9bbe09847104191885613dc1c6417986d60af47654161818a3b2c2c084b11b3e04ee0158d2d02a603cc32c865b0d1a199c0b0813a82d310441ed82de82c300ac6968153006e064c0c88e311c4e10642d3828481f300dc8068a0f10b9005e7158411006e2eec07c816118ce0f74100842b1c62005c67180490146193c449416181f238ac208802b1a5a00dc03780dd02c2196432f86a502d205340aa8ce3014206d43888b75003e133c8c383ef1c6220b46ba81a3220e1b34128830d24a905a6208803702d20f6c21541698a5215040dc818d1c61058606e802b1a5a00e4037807300ea461c1b58ebd09a2342444c40f99c5606bc0158d2d1b3e03cc0a7818701f2319c01c80dd02c21a8c350865d0d1e01d409d811b230d05860d78e2b01f2319c06e802b1a5a00e46cf8187029e104401b81b90a5210ac1d980750cba04b207ccd9f082200ac01b83dd040210ac718854701f2338c02481790141) (ReplayFast.packedGroup 6 0x99c482890901e613848004267840223d414a80f704ce22b2144c1fb04010a166a5820084df139c16742538ea207ec71f424b91320802122c5910ce906ee58d81450375080610081fe8487090c09641ff825a07fc121c4eb118507fe09688cf0cae07fc2d4412d848604b44618245119e121c4624245825a171446185e70b16232c59d83190c463d2c46384f5248504b610088cf025a0ab446742018b22162c16c856f0401090e12182010486179c2c5859105560b62121c8cf25ba07cc00a85a91b12230c2e285b8840308042c588ca8483080c6ff4201918a15cc1208591118226ac16c874f004a08047218f0d118e1dcc466424191a22294277861f09561644460422592b6271436889de804717e401140db8316036a110cb891191087e1bf848e83ab17640ea421389de3c0a102c4e123750806012875c808303b402041e989be41220efc4df1571077604985e083b3145c16b41d58ba61e5a0e9c5e90ca106ee27887e6837313b45f841b7858a2f3a0dac93b0c7905ce0d1864f061a05cc1378b28834709445ae41939726052a0c7c559065d05e610b82ed02f1061e026888e82f3100c0bbc673001105ce186837c82d307e4469416383f60a5414d88ee82bf0e040fd8c9508c500960af851309e20d3c2ed802509a505860fa879c82a313cc85a414f8b2a24d40719018828f07ec467413b853e23c2096cd890b52195a093c4eb1b623bdc4d5412191021cb2034c2f100d1044e00281be820b10048c789aa820320ec79f826a81ff05ec7ee835881f30f84138839f140903ce48483e5121d03be59a82f081c72e8c4a340d98546113a06bc517091a0b5a06acaa91c0503162d58240816b08b489e923c815b13bc3be40ab90ee22e2052cb0118ed028e0fd81fd134d02864dc8baa813f18ac2eb830681370b540774075828a13d485a85390bae160c5928bc1067901ce3ce8a6080cb085c004404984262c7a01fcc83046a394a01cc819190500de18b88da805713d40a34023852a0c748fb4017a1fe1d6436f82af0b8e0a62009c2e1025e0414236401187763b0c6fa400d9a4a34dc11b8c22801300241e6800c801300340098ee7003e004471480091c5a00dc5dd83f9007e338a009c413001900465a1800d805634b4006801700223b04714883f1c5e30f422589148023004c6e1801718ce008c8c38e2b077238bc008819d1f0a0ecc389838c804700ac696800d001238b4715867b0e0a198c0628a18801b003400bc0110026370c0ce8037039604cc6438e88801b004c6e18011033a005c7d6800d020a04cc2a580131b8600dc01c81d2802f38ac71784731c62004c6e18011033a2eec00b80230266321c2aa803986621ec423340239c5638bc2398e31002e004c6e18011033a00dc0e94017802615146e14011805634b46ba80f1001238b471584050026370c01b80171c520fe4671801118ce461c0118e31008200e423b89b08073011481587010e0a161433187cd148100460158d2d01e2002471684050026370c02488930d9e3b4c0a68d9f1c5e063c1da84772006004433c40179aea38ac00b8ce300720542020c545141d00e60048e2d007226a4717403981ae00ac69680f1001238b420280131b86023401b83d30a96283c07c8e31032e01047b540178026370c5dd8f690e21004e00b818d001238b40158d2d007238a402280410136004c1d983dd0796319c71580dd00ea19744c74013802601040048e2d007238a40158d2d008a005c0c683f919c601cc715809f131e1bfc32e837f00ea19ec0328c6680e700dc5dd9013003e00fe80680a118e2159a009c02b1a5a00e47148045002e002471680131b3e03cc0a784b500e6044a009c01301c23882009c0091c5a00e4714801307f2338c04d803f1aea227404d85470a5201040158d2d007238a402280091c5a005c203818d09fe0234633805f0d6a3dfc0a6865d1d1e01d426991870876404a01fc0130a5201040158d2d007238a402280091c5a005c203818d011a00dc0788d2f07f23dac0a68ce308fa38ac87690128027297c04d8041005634b401c8e29008a00247168017080e063404680130146029467180ab007e319c02f8f7f0cba01d48c38413075e162c25240ab81ba1932052c0391c52002426540a39c520024716802b006e32bc0a5801b014226ea009c091007e053401c803718ce2744009403f807200fc714409b9c5e00e471480091c5a005c05180091c5a023401c8e29002e101c0c680410136319c0158d2d08960d8c1d983cf044a38aa051c08d080e0634020809b007e319a039c2b90a69019600b84730e9900e600b818d005634b403280391aea029458486850b0a1a8c32f80ab015a06dc7608c67014601ca055c017007235d4052802b1a5a03c40048e2d080e02343c28e20814b11f44bb403980720ecc5dd8ec1014a367c05584b11d1e0c3c5b3862e815700e47608c6701ba017c03280091c5a005c203818d011a2d0c71580ab073e010435a8f910a0a1d0c2db8e32815701040048e2d06ce3b0463380dd00be005c203818d011a263c33786770dfe1c3c3a283a707ce143c2d58e32814b319c06e802b1a5a017c03280091c5a005c203818d011a12d455e85350d261a3405b869f036e028e1498e20807301940518d9f012202940d18151002700247168017080e06340158d2d006e)) (q (ReplayFast.packedGroup 6 0x11c203ecf2100fa162c544859102be084203ec5910ae601f41899007003e02047908031045613ec27c83230147083c57d407d80f6067c27a800d0ae608441d6807b09f613e419185e716ce186452b85f3159a0e04645407b8626401a006c07b0c3a176c6508f210b220804051800d064611b4234807d23921e3431681711131028e10081fb0b2201ec062861d0bb6328476680a30d4e048c093811d040634aa051c1fb01461bac6a38e01163603565c991168147351c8cf816880f7087c30e85eb1d9a3c842c880e900f60c4409384030202028c4b08898814727044e480d5138501ee6508f211d9a03a410f807b0aa20dec2f38203014615b43a78ea3061605c444c835d06ae27044e483170c723b244e1421f853e01ec2a8837b018a21c2074c30b01d104b65628afd07760ee471a407d88da11a403e913e80f718742ed800d025a087c0628ca11d9a3c8403d8259040632345518a29053e2eb478b421f89b611a4146407b801a18742f58ca11d9a01ec4fd8a03136a27ac06ac3110a0a164480392070806230426d81af062e1b8203dc00d19423b34790807b15122a8c54c8a1303f6079c550915b0e9e3a8c3b8863880f700340628ca103f63cf436d875522b601ec52881e716a501ee6508ecd128a07ec06292270f563cf436e87250db61d548ad807b18ea04b40068ca10c3a18e42fb83170806080c519821f01a901ee096800d0c3a17746508ecd167228fc59b8fa314161de403d8b1b09ea2c1c3b78990843f2c6c76b412d801a03146508f2106f604b42c8821f04060a4c51f8a2b136a07ec2448e00852703141bd8c9885030ee46ff421f9532294414f81fd108d04b609681bb8b220e32096c12d001a16447789206825b00346c48ee9240d003630e85db001a13dc3538244801b0034093c5e71dd61524903400d824e1a9c08e8203018a003410041278b22067a062c0c5024e32842c888cb02be2432074c0e906b90316093861d0216176c6508f21018a11ac31684db02e2002410b812c818b0314093861d0bba328479081bb1d3207163398af68377002410b88c282e319cc1ab40c59d9a110406281c502e206ea0e2cecd125906ee0628ecd0376120c49f41bb818a049c76688d119423c840dd41718d4e2352062c1c50d4e11040938ca11e42179c0888201042e002474c8673171208ac00e802d06b63f841ab86f31dd605c445b80c5114d071622085910646049c6508f21040206ee10b81fb00122e2470041278b22042c30e85db19423c84093850d11d623b447384cd0045049e79081270b2229a46508a7d14ee133448c86a7037625aa093c5911e420e3447381110b22049c6508f21038a2714538896f03f61a9c10f82ac838b04440e289690d4e15442e78a6e838b12141c18e6a824f187408585db19423b347908a8f1546164453a81c5024e2a0a0e2c9c903f6143426682bc83773c8408888e483132e241d68acd1876325c23e8c8e82570da47734047831204ac4998623008e06ec2f88f9c837724a40c4c18912ca011c745930f12a106260c48047090230ac1bd829316b506260958047104e188c4b2860f0faa0dd403b84811d163e744ae85c10be217bc48a8ae31a1e0a044d1841d06c904ae095860f00ee00944ae80471d1504ae24080fb9636436410480fb028a0862023c12b0312011c012895d1f2e1e243b185ed0c1e0dd43ba912307ee311c2c68a1c82570624023848103ea10d40dd404789c204ac16b89332246184c3c487510902136c3c384250ea2456c023876320f21f7415083f703890b5e270882683130a34240818921b22c6c085837b1b1a122a0c4c4e709c224ba022cc6d191630a461d8c17008a06243328507042e11ba0d8c1b104621fb216ac0bf1c8614f42c88a0e857b164453782ad87020ab44b685710eb21b7c15785cb0b8e3fda156c00712320ab415cc3850ae21d6436f82af0b8e14aa156c58b15310a9e3aa90fe852f0a7c7a8915e84df187c13742938216190a133c3db095908e62a8846303f6459a081c29503f208e207bc2f325fd0136011804d0b16237410085a911ae080c2c58d15073e03dc30d8dfe81ef17ec1cf819f1c26317c1dd8bf9162208343a7875b0afd01362f384430bce193c026820081b3083c1d6404d804607ec1c68381023a162c06c8d431a4e186c026820f1a9e30941dc83ad1a9903662c5802303f603dc1c683810bce09c458887590dbe42d418682af09e2061c14e810302d2265c17381b701b20cdc19c81ee82d3345450f41038bce1f0207bc02303ce08040fd85e7062232c45678381020603dc45b88b322b61d5c38d91ba8207057c03588e481ef0444079c1fb056a040c22986dc80471b9401188d301e623d40fe80f70532136c803831309de22b2079c2890db2244407b802311a6162c48685510402148414c81a909b6055c079900680470a2436c89110bce008c48780f70c1a42d448684db0aa240a2079c30f1159008e01186e503e2244c2d58168804703cc48580230dca179c85a84db061a07c4489826711ea03dc577876d0f32189c11f87ab1e52238c151830715e204dc456863500ba2422079c0230dca179c85a84db061a165465880f32001099e01183110dca080403588e30a2a05a62c5890c80470804372802300d6262c4714023840205a446981f11226165447a802311c6) (ReplayFast.packedGroup 6 0x16a466a412d82da401a083c087011639f440740b18b161fa203ac4fb21cd017603a810700ba10445a08f8280eb01740438075020e0c54046808b19da2bd417e8cff1e2202c48e1818309f604d4096856b1a0504b604680870c663412058c05d010e023457a808b19da0bf467f813f020e0c542918d031b12401c09a816519ea333c1a4884d0a06213a03ac05d00ea04b457a4075820e017418a807501620fcc096817f09f63df2096c16b21cd02c60a1824f1b5d01d60448087011607ac8e18cbd04a23e0a02ec12d00ba1804318809d062a09642f380a901620214044808d00ea401c16a84e525f23da46cc8da50ca60cfc1928dac80bb04b418a8d8900ba04d41468089011a021c0a48885214224620a4c08d010e052484f88648293022404680871926140c39c873b0e321d9c3d783ff21320e144258869190a4324151883c826b30641468089011a2234772886e825b05b4873407b83ee2052001c12d0006003424f87d3001a120409a807b0f7504d6276810d0d323c2439081111ab1043604480870e81000e001889f025a42643b4810d106a04d44a6886a821b42643b586cb103e021c045810c80070c2c0a4883502ea000c405812d01120234043862f196213dc444816910d505d6043808b0bd221ac09a86c918290526001880b025a021c0458311129a21ac12881751962027c5c281491e9a04445c64175901602240468087111205a6844873d0d3a1d0209ac00310160224043869b0e81000e09a8003025a13e4189832b06523bac2eb81ee82bb021c0458c0a826b04d440f4153982a43dc3624135906a04b400184f9062607e4044808b0c5e080c5d382fd173d000e001812d825a1fcc00687e1026a1f4c250802300d61efc0af87c6826b0234044800d09024892096c12d0fca179c09a8bfd0f7504d61858d330fa6022404381110e821a643908c750fb104b6096880b028a13d418980850112023404391a30dda175c5d08b7f0832039c0a9412d912a13a409688a30c3e02240438169106a189c3cf87070d3a1c6c435815d026a2b720b4c12d1146187c099821b10d504ce04480870e0d04b63f2812d026504d61bd808d088904ce185832d10f604cc184880a826702240438d3310d604447898740825b04b43dd86010112023418592d722e234cc26384c5023a1f4c0888d16825b179c5fe410789ea439a07fc84d10a6009442740cb861e413406540e981d2001c0fa40e9851a25940fa8d6f043a04d41c281f3123203a431185bb0c261e443a586430216091c2988a2f23e606bc29d40e9851a4c6c2e440cb87160fac0a281dd0b7e0c1a051c4ff219a2cba03ed251040d01168d88272801b162c2c8819f001a06ec0658f2101d2164452b822d014603fc1018fa3040609640068b93222e3c840658a57045a01f468a8a5f064608040118189159a010420a851f0e46315427a804481ff3c8403e80cb01d2164468a8a57045a08c410040a38196003419180a3040103a6099859114bd0036006831309f6401a006c00d01d2016c1078591072103a62c886e701d2032c5878e43001a1e3401180e9066a032c100807d1e423f0452f90130b1605a43b080fe801b03a419a80cb040201f47908107001a27b40968f9912e607ec0ba412d866a27b4236934f03f635c470d817508ee04b470a417598c635c470d8e1108ee0eec70a83cd004504b61e8817481ff22ec45988b51152187c3a4400d81fe162c79081c5001903fe07f8ec1040201f45a1823081ff3c849a78f990f8a03fa083c0e90c024b5a074c5e7001a041c06584f31dda03a48f8851c820f032c122843513d2147421b8f21020e303c113812d0b3611c2083c0cb048a10d428e8eed086e041c7d18202820f01f40838f211092080409682311e3e11c2083c107203504b603e8f2110920804760812d04621ef42c78a7f1aaa089a096c3c7203504ae61b89751f3611aa065c00d019613dc2f38b73025604b406584f70b220d4433a84351f9104ae09680cb09ee1644062807d1e421f6c10080cd019e06840d6812b0f72162c101822d046104b618985e721ea032e065807b89f201ea065c58b0b2234542c8807d1e42032c4c28271004623b448d829f06fe12148a940cb8b220e340068591033e080403e8f2100461cfc1cf80cb042e071409640cb819623920a9c5c30605041e2c7841a80fb08042c5859100f90406374827281d30d54762407d9a2a3c8400688e701d217f410b807d052e04041088107033e04b2080c3170201041e79088e700fa457c36d875501d20dec588407d81d23c84473821700fa22c4108810b022224540cf817b020e0a4c388818519d205540a98dc71b46066c0b441859d322e241108a9311ad05ee1d68f37238d041e006807d042222c40858111122a067c86c80e91e42239c10b860f020e061410f835302f6355c6ad82a110fa29043458731093214a40e642a1801a0d5479085e7045a43d43d241c59d322e440e2421f842222c40858111122a067c7908185043e1c44149c12d16b62c8a0c2c2111162042c0888915033e3c84307910702d203340678185045a21f4520868b0e623edc24c421f82162e0c6064169a1b2052c7508958820f43642f380bf017a08b4096871101da2b0430c814b020e3a841b6801b0725040674c8b9115ed03a61088f2102be2a22062ca63233e)))) (q (q (q (ReplayFast.packedGroup 6 0x91c0198027008e01ec41240478e2e0442019c0330dae46540014027800e009a019c0470e6a1b5c36180af013a00cc0f982b5055e042c2e68caf01520224046805d105500ce04e80af0006011c3c586c3010e022c00a8033182a155c4154033861e00640428caf028a0fac08b81150b7e3274019409d815e027400180470f161c5c3618019068e0214046808701160dec058801509f60c3c60a80bb0aae0ffc3f4882b09ce157c0a283eb182220bc64d85bf03a62a5c0128a8681630dec0f98e40815f006405781f3048d02be32b80028153021c0458264808f1e2c38b86c30006021c0458111008e07d407480a90c6202bc412807b04c902be00c809d068e09443e8802b0165011e38b81110032000c023886f1ade0b34412404780061c5c08887930dee006404e80870116011c74584ef100200ac4838825021639f2023c78b008d02a64378025008f155c43240198152043c3c487170032044443440198152000c04e83470086023404387510e2e00641bd80bb0ad20ffc3f4854f09c2182c3af888680331cd40238717003202a404680871922217c1c08be5000e2022023c0a901120234216843500ba221a00cc0a9000602741a3804311220be402388690c2e1e2434b8735212621e44048435003102a600180a92131011e023800281531d943c5810c813b000c05880af015202740df81071f2e2e9445040b181620272057c1f303f607f400180a91f2e027441081c9101d02a604e8789015e03fc10d87630d86021c0459099015103fe3b18697213203fa088c08d010e435207fc003037e02240438de3022620243a08868815f000c05781bf011a021c00291011d120c9c13482031726083c8f790cb03362e2c37e814a816300140df80028153305405440af8272000a054c003022620ca04ec09d107202bc0548822815f021c04581528153000c057809d008602a43fe84f90346439204ec0af01521ff427c8003010a02c49878853096e208c18a90e50582174c3e48b41165202744bd40b1815e14a405487fd00060224046885102ba426441187650ed236243c5873b10963e5c84480fe815f02bc058810710a1043e001810d808e185a083d15b21d64262058c84f01521ff400180e91ade208c151930f00562ca4429884d062e375a057c1fb102502a60a6802783ea000e01380030f85009e0fe87f30b16000c10187f3011a021c04587e9004e335466e913d19a633842bc8cdb0b220eaa013c003004e2dd2001c027011a02a405880af0006201440388030a023a5c21987371e124c3c3fd91bd1d6e07cc1238808800702a43f080030f9602c405787f30fca138c044808d212606cc34a869b1e1a1bd485484bc815f1fcc08384db015d041e3f985e708860224046810d0d321a547848f0d020e1fcc05886010152009c40288650222457c0948842821b009c3dd810d0fa5041e84484bf08662182058c7f90162043c0548089110a023408384c110e5041e058810f020e02a444284e318323ad2087c7f3020e02a460c85e702660c3431784f70fa502ce31b8b94816302a460c802701120234059880d100a137405840b3800602a4044808d010e02cc44688530366056c2198882816702a460c80b3212613a434e80a91832189a059c4e90152000c044808d109a02c675a8c928153000c0448087020e02cc054830d1a66212c3a081110f2902a608380b10fe602a405985e700060224046909303661a6434d8f090dea46f41a681f3062e358c18690b504e6131c262853f1b3102c605880a981521fe2059c0a9021e0c340018853020e02cc44d90931a661a644378721022231d444140b3861a02cc3f9410f8fe6179c012812d108a0c3408790b4825b1fcc2f38151020e1fcc2f38003061a42d40878839107a424c08886990e4231d4420410fa566131c4ce4107804e1eea058c0250fc902a60548107016213a4849869d05ed02c601380b1020e1fcc046860d0fd21bbc2c887fe820f187c3f98027061a041a059c4f1200d02c6054830d0c3e1fcc01380b1101213bc80384f101662242058c30d0c3e02c43f98027020f0224043900709e213cc4038707123102c601384e70c3e1fcc04680b3100614147a180b08167430c84940a9861a187c01380030112021c3fe8d330e0e212a02ec4e1097d009e3f98003011a15bc1d48027110a001c43283fd0b222162013c02700ba022404686230152137400380b31dca20f2059c05d004e02a426e80070c4602cc412803b102902ce05484dd0c4602240468ee481530224046882f108a001c48c90890e6e3c24957881a804f0ea402e810f0bce18141518135027e009c05491a7020d02a602e80a9011a021c10185a919b902a6054830f025902a609a82a3056e02a40598089011a205c0a08af51b560b1c1348f531b4236746448c448283009c2f382a30c0a469c09f83a900ba043c09a81078b3e10fc9264027820e0a8c30283a900ba0c3c2f38141256614740a08089011a009c45e89ed1b6d009e0a0801b0182470c013413f89f6041c09a82a30c0a0c3c97a8c8705fa0b742c58214820f0174087813504aa04fc3bd830f020e2bd40b59006820f042c044808d02ce3d4c6d28c451b3a08dc083413f80ba043c09a8255054618141d485e7010a469c2cf924d132615ec21f413580ba080c18782a300ba0c1c043808b025a) (ReplayFast.packedGroup 6 0x8430385d103ea012427c90e503e20a6c17f8a3280cb00842e881f509f243940248d6f0d81012601080250bd618c41d980690c261e2c2ab402180421824074402180ca02ec30089e313de012430086071286154401040bb8c02181c11c894280cb180430389430aa201243048a8100422a32024c60901d218044bf860901c602ec303894301ca01240f6806518a60ba2072c6210c0225fc14681fb2071038e48c8601166610bc3048a9d0c0e250c24a83b30c622c64071862300d218043048a9d123214e40dc856281c70bac4ff4035954e00d45be8cf080670cb4019863e81c32c2c62740ad9e523214207831d053e1bdc36f865506960d348de8eff01c2063405640db8c46410206bc1fd0531032e521818f14b502ee4cf8a8c8147062c13d80db0d4a028a05bc48d0c12194a059d30f0c2617c47cb8d4b13e1000e0018f548163000c1c740638006018a057c0030ce102b600187b68157000c3c240a980062c52053c0030ced028e00180b68127000c7b24011812618c460d801100d2028c101858b25f60ecc51088c711f6248c14a839f1bed028e04988d88023162c97d80930c6201a45638a4903fa080c4fa8163052a01bc6f8861b189200444d0409f813e049a049c0a30c6201a404f82e70766390c49d80d7011f024c047802904d9028e7668f111c8606b435f409f8c36003204ec4a7011b003488c408b86fe29b2043c49f00190216006936480d324dc04281f100d216442c680870846314a043d30f03da021a034c937010a07c42c8858d169a250c4fb8b630eb21b7c0458069000e4a0482840698bd213dc85a8a4d23962a545d28068811727dc0fd8b4d0fde2c4a044cb4519de2b2a043c94313ee0ba40328a94810b02145d281be810b0de4042860f05e20e22042c4e5008501ee0c98e8880e71e8c459404b84ba09846f64047808e097c1308bca808f2e9c12e8ba8806b2a9c13f825f1be100ce30080270c1206fa017c41517c1009e013801f005600ca013c01f051a247c49e802b128e18843be8721050e24aa00fc02b010a00d402380e3004e2384055801f0f3a04743258073017e03040538f83003a34f4694825704b634d200fc02b006a011c27b801f004e02ac07188b909de02144a389b90aa6260466e8fb500f5009e0138903129a012a00fc3f3006200bc00f84370b69012e48f8035117200ac4a381470505011e0a384f1004a00d445c8027120600ac4a38283123e10d4564830b09661444756812b07b63f8c011835907020c9c09d8d0a806b00d41c08423122100d60238145008e00d421a802b04122f1c2a091c8808f00ac0138903038e13e4189893507f6038c023817f012e0ffc38a8f0d1256028c25c40478056021c0138903010a251c09b8167008e1cdc3a991210b3a26e2023c02b126a011c4a34035810e042c0138903038e13e40158947123e0e1401a8097197204dc025893503be3c3c98a404b804e240c0e384f9006a025c0a28cb8806b021c7be8395123e0e1408580271206071c0a680850a5200ac044843d26ae012c08f8ccb1826336401a81fb03790226275802b126a038c53981de810f021c0138903062613e40e3817d026e2aec04b802b128e47cc49a83fb01c602246c4891e81130e1486d9314810f009c48181c71576025c01589470aa626e48f9815907f6038c240898114ba30f435e4085810e009c4818203010a25343ce4085810a1d3c78680870216080c01389030056251c27c81c7021247cc09b89351b124c5448f408783e6407c042c1f30056456c4a3407b86f60e045b68910808f4534495402b808e2384015893d09ce009c4818c53000a252c478861f250901762738104808f07fc01389030c1a00144a1817911e100ae0138903005624d42788047128607fc0fd830b000a468c47882ed17562d2403240479a3607fc0fd8251000a468c10182ed175500ae0138903000a00ac4a5861f11e217e414f80471286108c01189d7086624aa023c8f10b1a07fc0af80228057009c4818ba5004a18ec4788935125626e414f8623086617fc87c813d1285009e0138047128e154c02e802b126a155c3a98d8921c2247a013c05d005624d431188b909c61df4390802710ce26f448f4027808e009a02ec047128e00ac1fd904b11c1011e01583fb126a188c0238d1b0c1a08fc47086270d962afc4674047928600ac49a85570ea62d8c0ff402b808e252c012893d09ce017448f83850562042c3ce84f5068e0094013885b061e051401582ef137206049a28dfc80bb011c4a58025068e009c02e8267019610c202ec0471296009413388b909e6011c4a58025127a139c01390d9066a04ac085821925263a1407e90c90155011e30f804711c2017445c84ef0efa1c84433891f09e610d40a38a0880bb0c343fa84f50056051421e802715a242d42548511013e4d6412481c0808f187c1a387f503fa011c15782b5237a0a7408588f100ba01ec0a291f3164a2cc453380e507d225ea03dc1fd11721e7405684f3051501760fe861f128e009c3f784f1123e046421a8a09015a22e2023c6df1e12189c81280ad09ce247c45c84491279009e4a38033004e247a019c93d09ce251c495826701f6053a013c1470fdd00660fc82950dee1b2c1a5910304c5000e00c8d6f0005006600180190f12184c2f880af1051006600c803303e6)) (q (ReplayFast.packedGroup 6 0x265c21089a103220ad4157810b053a43bc2358005001e177c10285a1016608d40268103120102ce6328c5f0af22e62057c0af18b902b67368e69096a369a042c0ad08aa0212057ce0d0772383a056c6010a8218f2007c00f1179026e007809a814f003c2aa40a1801e255204ac00f16ad024600791a68117003c0ed4089801e32c203dc00f0c9d01e600782d280ef003c1554075801e3cc2039c00f0c5d0086007836c803f003c76d4019801e1792008c557000b006447d800500420034240807311d224bc14f8201002207ec4f68c3f0e8e3cba002c00f0042003400f800500e6008c24f88e9122e08044918ad70e4e1b7c957883111b101ce010806b003223ea023c3ad1d861242017c61f005d005600a91ca803f164401040198042011c00f88d9004200140fe8201052a48dc474830f054600643ac8b63097624c42c78022803f00140108075004200142ae892f09ce01cc00f891680e7011c010401f870a007c0fd8242804300140398937004e001c0104073801e001415580270c3e0014003828d1af5007e30f8ee0802b0c7436a86d71d461bc45588c84800b07d400a801f0402001447d8011126e187c45985910b160134498806981ae15442908157035101961c18022807b003c85a403b9f5e1f7a00ac015007a24da00ac011002900be03280ac802b001400a81f51595005600a81f5168900560fa899b000a00bc9718b4d250202245db899b1df60c5c5b487470c4e1b7c34e85530366005411f82e5007624dc3198536807718c48bf806916aa250a017c1f5005e293401d8519126d00ee4cd803b152a156c595403b8546178c595402f83ea4a044cd8005005e28d4044402f83fa171c5a582af032a1b6c1538942802b0c345bb8305053a04dc09082ae800b00142ca8073005e00ec01380b30f121b5c00a81f3055e0a74185910103c6294c43f400580e600ec013802f006624dc00284b7149501ce0178e890076009c00a8703033601ea01dc06b005f00bc01d81f513362a543b78b12807707d40178a95007627dc4a6928100e6079c5a6407388c63c24310877c807700bc54a803b13ee057c2118022807700bc5268a95250227dc01d863102be01a201dcb4b007500be0068073093e00bc011848100ee2a144c68b03053e022a03bc00d00e600bc2408077116623a414f82b303fa013203bc00d00e6127c48b4073807a011e0088936807b24bc1378200805f00341d984a1094601a4039891712460a3400684810c3e42ba007c00f01d60f7c041800f8ba2003c31f80b6801f029c03b84230186109c20a802f0c52174c2e8862b0bce17a42ea81ad001e0d0457085890a3e168c01084d9219600c41748979014100be053802f00ee108c03c402f80ee00bc05381a70ba2105421384230d5218fc82d402f814e069c0488077015e011c2c683b30bce17a41ea8427005e0a4404a8021091a0ccc5618b7105d200f40508bd10012096413c409580ee108c82d80a6808f17a403b8423051a109c05384150ba6174431585e7012a02dc0108a9b045e3a644a1801d03c2168c1358fbd008e285c51b8a5b14aa0a7c1c28621019502de03b8423014e10542eb862b0a49025603b8423084e029c2e985d10b1a44f42d180c3016e03340d6863f012902de05b905a812b01dc21180a7082a18a42ea82290062432c04a40af879a01de03b80af01922de2057c0a7015e02ec064901d17dd032605385410e1102ee1c08022815f008c2f4838d0176029c2f385410949029e2f480fb014e008c07e80af071a02ee0e183bb07722faa057c0af01fa029c07d80770bd20e345f78fc5103a2f12057c0fd014e008c2f48bd9071a03a2053c5e70bd20e8c21180fb0ba2179c2f483cd014e1904057858d07aa25fc06480bb01be2f545e98bd717ba0e1423986331619037e02f80df046a03945e18bbf177a09ec07a40e5a27a03946f38bb1175e03d45d940bb97b62ee411a8bc9227a0392057cbff079a2fdc20580a717ce06645ec827b01f6037c1d9805f1806163405881050af200f45e280af227a039449c40a78ba20f3420f8423084e0ecc07f80fb00be041c31e810917fe2f645fb8c03081e037c13e80bb173a11f40cb80a7205502ee31485d50592441c26a80ba821317a42f3886312f6170c174410781fe03ec08284230bce17a41ea897f01922f5411a8bb11f522efa082c3d517dd03fe03b85e70bd20e8c5f140fd8bce17a41d140fb8bce17a403b83a316f101de2f385e900ee108c1ba40e58c5607840724047808e2e1c5c0825b170903d60cc840b014e1c7a074cb6f07762f52072c9790405038e87189c68193179c2f481fb12fd02ee2f380e903a1029e38280a68143179c10180a0815b1db431387ab0159019631386df0eda1eac37185f50aa20324794915f063a25c46428f790d7203d42d885af08f202aa024cb6303f647f2021c61b1bf900ae8bd800c804b07ec98482ce80434c3c07480251d520094246802115aa0d0c21480d2804b009401080430c7e2b548a2863d0a2e076412680bf0b110086015804900420094303863100ca124c2438069124e188c26f8b3a80cb182401080250056019401580210ba207cc155801480cb4b744c3867e80570194300802a80cb18043048027008700cc02140498c021824303804912862a0411c89e2809317ac03286150f12) (ReplayFast.packedGroup 6 0x1a2021c0431232009c2c8873f004e021449080d70099010e006873f122a23dc29481b301be02cc08e81cf094e348c012811711a90106046802680570c5c19d89be801b009c006861b004e01bc006802b008645ea015c0270b22009c02b802b011e021c037811d01920034240883f00ce351404a80b7044900ae013808f005610bc0648025010e0034240806f00820a34228871d0e4e3a8c39486df061601ac0b8800911fe2d3c8aa88ed11e623ac2fb85050af211fa020c027011e10bc043806f023a03240068041107e019c6a28095016e22d403581b911d900ae013808f010e01bc08e80c9001a246c0158041016e019c6a2402b804e01bc015408f811e01bc48a408f804e1644043808f09da22c2047c027011e01bc00684a700860392047c08f010e0b0a047c025010e01bc0478027001a12040378f4b217d02b603380ac81cb019407940af808a02ba056cdff1bfa03a462d4087804e037c037800d0d4e129a037c02700de0034230917080df009c00684a10226009c043800d0942001c5878027001a186c9038203004e003430d9207010e02b40378025060216a400f8e02815b009c0038087001a02b477484a11de102b6013858b000e166c02b822b004e003430d92070406092a02bc06b004d0156208804e808b0114056401f803e279c49f401f8a12007a029cab71289014663b8e6301ce034c7308f371cbd01164b180e9022100a6013858b075d007e28189248003009c2c880008027385470d80e71f16318a000c0010136188c26d810280030114013805508ba000401480270c5a13ec27b858b030e297c52b8201002627e40724001804e01542ed861d08ba10dc2ef800d09f613dc0e7809b03e60b9c00f801d00a6014452f8a5701d6313400980250b1608a42d083c1062e015c00086470196330202bc8b511760e5c45b4051804e1174014c58b02f5007e31684fb00aa176c014801f0a35011622d8d5500a2081c01380570c3a1814301862d04d6011474c824a80af009c6aa861912c2162c02b40e5804e00340e781b080ab11a423691c900a2015202dc9c5140600bc4e64055841618b4080405192ea0154028846c80ab25d402a805b17d1015e013800d0c3a0b9c151824701c9014602b805117d1045e05985bc820b31fc73580e91ce502ee05d8bcc80bf028c02f401f820a028c00f4115819a3c8a089c00d0c3633f4185835c822339d46d484b51ce1043e04a8d4281fb0f9407e410d9cbe03a47304109a4b611a2083c19b1839041601682a903ca078c0d28c1c820716a414c40ff8a9a108405840fd80ca07a484d820481f730d46bf80e71af903d66418e6f01d239da078c5510fc5025661180e91a89010e0788b3501ea02540788b3502c20034600820302c20e3405d804281eb01040b040f189f20c4c039405f8136017a077c0a3013611aa075c411194d035e30f80d680470e6c01140e9876e008a073c3b9004501c6038802281a70eec01140cb876a008a05bc39f004502ce2448022816312c4293400589aa0012057c4d7000902ae26c8004813f1324002409d89ea001204dc4f3000902662788004812b027c013405d80ba19ca047c11d13290176147809a806731246ff8d251ada36f4701840b01e211f40554025804e1644300802501864c3c003809c804b00cc011805d261e030c1c081fb02be15c44b687590dbe0092019d30f011e00cc06480c30b22080c05980af01620ba42a88bad20510176047930f00ba030c01980af01620ba41018bad016d017604a930f011e03240618591004602644a789a700ba270a04cc0230aa2363c0654095a61e023c06480b30b2226d44e28599004501761c0809900b9023e04780c30a31023e0478601004d023e31f803d018603a427e8583011e0cfc22680d3007a0c3406480e70c7a3abc13984c305f6083c04a40e981860c3469980270b2206d2072c45b004215944ea40e39ba2186c6ee40df8b22009a03ec01f00f9032e4d789b3099a26d2064c58b004d030e042802681130c34044807713322e4c12340b7850a038a059c285128502c614289b8815f0a142964027850a009a051c4350009025e1518018812732a4002406f995e001202fc4d30009012e09280048083128c0064011a3e60012007c02303f60e040078011033e3172008c02303f60e042b887570e16003c1e184810eb21b7c3a9838d056a042c86c8010801f01040fd8023070215c43aa878f001e0ee430b804b1bfa186c013404b808201bc1c68d550096164c30d849f016e2262025c58b03f6008c1c085710eaa1e3c00783b90c2e009a020c023001e0ee4038805f00de07ec1c085710eae1c2c059871b015e2bec6fc8e011aaa3d7c70e897d1c12103402585730162386c0208dbf25d6062c05182130125012e01185930452003452b8d69052a0132007c02300de07ec1c085710eae1c2c0598e0d077a35542408df717f2032404b80c30b2608a4408913d017e295c025800f11b9032601183810ae21d5c38583bd090238341c68cdb1bf61c4435784e1140e0012061c5731aaa0e346ff802300e2017c0378bf91ebe385c703858b22fe02c470a80ef1b1502ce01183991a2a2d0c1df8587016637d205bca57045102ce11a8de0801f0ecc2b98d1503f6003c700828118b5003e1d981fb070202bc1c685710eb21b7c3ab871b001a))) (q (q (ReplayFast.packedGroup 6 0xa8c19d90c904a200f418b81370b4a136c532809e8007037c2d580270b5e16c407982010fd6237c01481631736013429080f1064201c43a988b7000606bc08580db0021009e30f8026805b315c2bc8c5e805303cc07b88de804f00f426d80ba800b06dc00240238596001200fc2c500090076072800480370b240024019822e003200ac0050232117c92d836f00320a8c020400f8086257a006c0690009002606f800f04020024006400f808622ba006c1f7056a1b6c3aa806522f9002609c80c904e23d2c01288d50c3e013429588ae800b0094004800d001e047c09e80c9002a007c002801d021e047406a807b0b5202b2002c2010012003c006811f0192005408b801b190e0074011913d05a2022c2a08547084202bc04880a1194e168c2ef800480470024007800d023e032400a813d1132083c10183ad00f600fc138401d806a003a00dc0090192007400f81d500360024007813d0192003408f801500f609c446a913d071a03d42d185ab1f3d007e004800f001a047c06481170546022a00ec0090406003c006811f0192005409e85a9071a02b200dc009022e006c04b400f8192003a00dc0a70011003e06f8009003600342538459022e118403e800f0401006e0068067002a129c00d8c871292012c0228411003a04bc1708856803b005400680670036252464384a70096011405e8ab28037006c0048117054601e200dc01d001200340338015094e177c21b84390146029c18082291306006c344401d801200340338015094e045c00e802d00620a9451d8075227a088c22b845901461bcc0398301003601b417a80550089006e643812f008a033c02740158012045c0418081017e007400d8229054628ea004c0090aea032409888371726092a005c09d02690026064800907b60032004c2010046002402e8b23002a080c1078d89026a0274012802314ae297c1d680eb021200fc005894100a603f448d40158046017459188988013003441f80510192007c05f822d0012008c080802513b2048400a80630402080c3e8803d01c202943c080c503ad005600683db01820ebc08084650f1a01bc0568029025208cc00a401f81920034028802302020f6c00f859b017211943c6822b075a01bc0568009025205141198038803f00940648051001a0f6c01181010402009c00488ff00c6083c10183ad007a026c2308fff003e0c04087806f02aa33e2031c24b004f00340118101040200940648481029208b45c48275022a07ec013405181be008c253800c80470324006811f1a2a003405980770046391c1388051023e03e47308177042e3d2a011c00d107e00340598077023a01446a080c30242050c68e811f02760ebc6a28d07021e308c06e87b50a821c446a48a7b08fa023449388e7139e008c0314051801a019c061800d016601dc028811d023e341c02e8c231a8a043c2a0854b0e22352468e8af908fa102c3da808d11ce02a44e7405d907e0032028c8d51c8e0c7409c4035801a02cc08f838c8053043463b4015986a32046378c7b069211f4046400d81be01440648d15018e00340cf8849040203ec0a5802908ee0052014c19f040201fc0648d151c9a31ec11b8240801b01fc07185db01923454063812500d6005405b8f8b084210a4101805d03220e346aa854d00e611ac0a3822b02de08c453c800c802b00a4046807f01c6176c0648d15018e3e2c2108429040601744e58191006a270400a89ae80d701fc07185db01923454063806b01323e2c1018035010a37fa04cc0c91a2a39d473980e30bb6031c0148475013214246be8549220e001203fc0df00fd0316093813e80ff3e2c0648d1500ba01442148421032200f2035d1b1139601760628104805300a408980e28053037c092805d01ae080407180510bba045c551898b16be00a414a814114b100a606f80e30bb2049402e8201022e2a8c4c58b5f0f9200a423186db0d6607ec727806b0479017602e80d901a202fc10080df0052038c08b822b1712355400e807f018a2fb206cc05d045a031e08b80e280bb3e2c1008899007e037c06c403f801200fc01c857923b901467c580c70192038c2ed81171a2a0314591838d1aaa00044ba8207049500d60468125113244f402e8221006a0144506831d1489031e06480df1f16345408280e3022e052c0928b2314ae0e3452f8cb5000212bc08480c71389052e5168b8917d90526115822d00620ec204cc4ff0a1202642a641478002225a062c0c518f6034c73340c58196039c63c405b80020312023c203040216a402340138406009400f85a90025011e5fc8afb01ce032c62e40338192011a006c00d00b5009e019802681130034044403b801a00ea0a2c00d10d9050e0069032828300340b9413f801a23f209ec687004d01b603680268277003431b4139801a22aa09ad0e7004d04ce00687a0825b003413b4129801a22fa093c00d0fe104967668026824300341c3411f8946009a08cc619004d045e30280268227180c0134111801a23da084c00d0689040e00681ca820300340e740f3801a2402072c61b004d038e30e802681af003456940b3893e009a04ac04312a5023e021896a811b003447c40878002028c08480ee810b07f44d7406f804e120430d80e30efe03a46e7406b81ce3932023c001008d01a600682e680af0094490404d8c3e) (ReplayFast.packedGroup 4 0x1e0008009001d000606f800d000e03b40068007004a000400a89d9003d000600e800d000e030405e8025000203bc07f80b10051003600e8032800f001c00682a30032004c2cd80110192050c081812d033a3962008c013001a0a8c010801d0022006c0118c871de6474402c80468023009c008802520b6007e00f801d000200a2008c025003a000409980ff0256028c00880aa804f004c2cd800d05460064066833905c603241144013803a000407780130256009c0144013803a000400682a3005a0ce48e8846b087203bc01881ab0076004a018c00d06720334151801905c6032405a402d803a00040778025020603fc1808029807a004a00ac0c3003a000405e80c11a2202c405180150245009e00e800108d610e4077812b020e1532010c01d00b5004604d80a3003a0044234401f8136028c00e846900be00461b58086800700342b980030022009c06f8f8b0406018410085a9003e00b462f820d019608ec12986b0803f080c00c801d01a6039c7068bf9003e44f401085a50236021c1c6402781be0044001801d0ae63e2c2d4820318c2009c0308e12804f00742b98579016e03a46f28e0f227a272c6fc8a8b11ad004600180df003a18c4151833b21920cdc19c803d04a2004409b80890002169448a832307c6027c0328e228023)) (q (ReplayFast.packedGroup 2 0x7ec00485730016023c08b830d000a00dc18d400b801e004c30f82cf09c2002a009c001001a044400780030bea025400984470016150c27089e10fae00bc015401380020254088800312ce26fc15180118006005c18d84e10125003e0008057001b08040fd82b88013000c10b831d1e520afc3d685cb0575) (ReplayFast.packedGroup 1 0xc9000600040128003128a0a2430f84eb05310006000891a80070034007801303f6000c024829d0022001a001c001001a044400780030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28487 : (runProg 6 (evenMask 217) (s28487,get4 s28487 0) p28487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h102 h104 h107 h114 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4083,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5177 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z6691,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u121 Z3045 121),(R Z7527 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4618 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5471,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,(R Z6845 u28 28),Z2242,Z2242⟩,⟨Z3422,Z7778,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4834 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5703,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2402,Z7009,Z2402,Z2402⟩,Z3647⟩,⟨⟨Z703,(R Z5012 u107 107),Z703,Z703⟩,⟨(R u50 (R u38 Z1724 38) 50),Z6046,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R u116 Z2642 116),(R Z7254 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4187 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,Z5239,Z943,Z943⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6737 u88 88),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7578 u28 28) u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4719,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5499,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2282,Z6887,Z2282,Z2282⟩,Z3470⟩,⟨⟨(R Z491 u90 90),(R (R Z4867 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,Z5785,Z1563,Z1563⟩,⟨(R Z2450 u107 107),Z7075,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3710⟩,⟨⟨(R u71 Z740 71),Z5047,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1787,Z6270,Z1787,Z1787⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7326,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4335 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R Z5281 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2136,(R Z6769 u28 28),Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7639 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5623 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2321,Z6925,Z2321,Z2321⟩,Z3527⟩,⟨⟨(R u93 Z631 93),(R (R Z4894 u12 12) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1597,Z5818,Z1597,Z1597⟩,⟨(R u104 Z2485 104),(R Z7128 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3754⟩,⟨⟨Z788,(R (R Z5093 u84 84) u107 107),Z788,Z788⟩,⟨(R (R Z1843 u40 40) u52 52),Z6419,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z2941 57),(R Z7412 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨Z2173,Z6802,Z2173,Z2173⟩,⟨Z3357,(R Z7734 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4782 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,Z5670,Z1392,Z1392⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6958 u119 119),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3572⟩,⟨⟨Z679,Z4929,Z679,Z679⟩,⟨(R u1 Z1663 1),Z5871,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7193,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R Z5153 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1864 116),(R Z6543 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2962 121),Z7493,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4107,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5209,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1993 7),Z6714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z7535,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4643,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5476 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2247,Z6856,Z2247,Z2247⟩,⟨Z3428,(R Z7802 u119 119),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4841 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5757 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2413,Z7045,Z2413,Z2413⟩,Z3656⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z6074,Z1740,Z1740⟩,⟨(R Z2665 u119 119),Z7268,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4219 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5250,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6744,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3205 126),(R Z7589 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4736 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5508,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6891 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3501⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1581 93),(R Z5792 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2454,Z7089,Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u71 Z748 71),(R Z5060 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),(R Z6358 u88 88),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7355 u28 28),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1051 93),Z5287,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2149,Z6779,Z2149,Z2149⟩,⟨Z3321,(R (R Z7688 u28 28) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,Z5628,Z1373,Z1373⟩,⟨Z2330,(R Z6936 u28 28),Z2330,Z2330⟩,Z3533⟩,⟨⟨(R u93 Z644 93),(R (R Z4900 u12 12) u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,Z5828,Z1614,Z1614⟩,⟨(R u104 Z2495 104),(R Z7134 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3760⟩,⟨⟨Z804,(R Z5101 u84 84),Z804,Z804⟩,⟨Z1848,Z6438,Z1848,Z1848⟩,⟨(R u57 Z2945 57),Z7427,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4575,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5444,Z1108,Z1108⟩,⟨Z2183,Z6810,Z2183,Z2183⟩,⟨Z3375,(R Z7742 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4805 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5676 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z6967,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3606⟩,⟨⟨Z684,Z4954,Z684,Z684⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7202,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R u65 Z849 65),(R (R Z5158 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z6587,Z1911,Z1911⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4131 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z5215,Z921,Z921⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6721 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7543,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4659,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5481,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2254,Z6866,Z2254,Z2254⟩,⟨Z3445,Z7827,Z3445,Z3445⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4847 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1541 126),Z5764,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z7055,Z2429,Z2429⟩,Z3666⟩,⟨⟨(R u7 Z719 7),(R Z5024 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6138,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7287,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4237,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5270,Z971,Z971⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R Z7594 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5608 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3509⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4878 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1586,(R Z5798 u107 107),Z1586,Z1586⟩,⟨Z2467,Z7100,Z2467,Z2467⟩,Z3732⟩,⟨⟨Z773,(R Z5065 u84 84),Z773,Z773⟩,⟨(R Z1817 u107 107),Z6370,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2843,Z7370,Z2843,Z2843⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4455,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1058 93),Z5293,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2159 u58 58),Z6785,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3333,(R (R Z7694 u28 28) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z5637,Z1381,Z1381⟩,⟨Z2339,Z6942,Z2339,Z2339⟩,Z3547⟩,⟨⟨Z654,(R Z4909 u84 84),Z654,Z654⟩,⟨Z1633,Z5837,Z1633,Z1633⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7149,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3776⟩,⟨⟨Z808,(R (R Z5129 u84 84) u107 107),Z808,Z808⟩,⟨(R u116 Z1854 116),(R (R Z6494 u28 28) u88 88),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2949 121),(R Z7446 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4590 u107 107),Z160,Z160⟩,⟨(R Z1127 u118 118),Z5449,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2188,(R Z6831 u88 88),Z2188,Z2188⟩,⟨Z3385,(R Z7748 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4811 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5682,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R (R Z6982 u28 28) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3615⟩,⟨⟨Z692,Z4962,Z692,Z692⟩,⟨(R u65 Z1698 65),(R Z5990 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z7212,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3821⟩,⟨⟨(R u65 Z856 65),(R (R Z5164 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u102 102),Z6615,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3021 57),(R (R Z7512 u28 28) u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z5221,Z935,Z935⟩,⟨(R u71 Z2018 71),Z6731,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3106 116),Z7554,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u38 Z267 38),Z4670,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1206 u56 56),Z5489,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2265 u12 12),(R Z6880 u119 119),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3454⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4861 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1558,Z5772,Z1558,Z1558⟩,⟨Z2441,Z7064,Z2441,Z2441⟩,Z3675⟩,⟨⟨(R u7 Z725 7),Z5032,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R Z2740 u54 54),Z7301,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4319,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5276,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z6757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),Z7609,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,Z5615,Z1355,Z1355⟩,⟨Z2316,Z6909,Z2316,Z2316⟩,Z3519⟩,⟨⟨(R Z620 u29 29),(R (R Z4884 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),(R Z5810 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7120 u88 88),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3738⟩,⟨⟨(R Z780 u12 12),(R Z5071 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1827,Z6390,Z1827,Z1827⟩,⟨Z2851,Z7398,Z2851,Z2851⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4483,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5306,Z1076,Z1076⟩,⟨Z2164,(R Z6795 u88 88),Z2164,Z2164⟩,⟨Z3351,(R Z7708 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4776 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5663 u107 107),Z1388,Z1388⟩,⟨(R Z2346 u125 125),Z6951,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3566⟩,⟨⟨(R Z675 u30 30),(R Z4914 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5849,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u57 Z2518 57),Z7173,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨(R u1 Z817 1),(R (R Z5148 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1858 116),(R Z6518 u88 88),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2955 121),Z7464,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4607 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),Z5465,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,(R Z6840 u28 28),Z2202,Z2202⟩,⟨Z3412,(R Z7763 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1481 93),Z5688,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2390 126),(R Z6998 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3620⟩,⟨⟨Z699,Z4994,Z699,Z699⟩,⟨(R u65 Z1704 65),Z6014,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z7240 u88 88),Z2632,Z2632⟩,Z3825⟩,⟨⟨(R u50 Z877 50),(R Z5171 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u38 Z1931 38),Z6639,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3031 57),(R Z7518 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4047 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4087 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5186 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1977,(R Z6698 u119 119),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z7528 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4619 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5472,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,(R (R Z6847 u28 28) u119 119),Z2243,Z2243⟩,⟨Z3424,Z7797,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4836 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5753 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2404,Z7024,Z2404,Z2404⟩,Z3649⟩,⟨⟨Z704,Z5014,Z704,Z704⟩,⟨(R u50 Z1726 50),Z6047,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 Z2643 116),Z7258,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4203,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z5243,Z954,Z954⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6738 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7581 u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4731,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5502,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,Z3471⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),Z5788,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2451,Z7078,Z2451,Z2451⟩,Z3712⟩,⟨⟨(R u71 Z742 71),Z5052,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z6279,Z1788,Z1788⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7328,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4339,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5283 u107 107),Z1046,Z1046⟩,⟨Z2141,Z6772,Z2141,Z2141⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7644 u28 28),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z5624 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2322,Z6926,Z2322,Z2322⟩,Z3528⟩,⟨⟨Z632,(R (R Z4896 u12 12) u76 76),Z632,Z632⟩,⟨Z1598,Z5819,Z1598,Z1598⟩,⟨Z2487,(R Z7129 u28 28),Z2487,Z2487⟩,Z3756⟩,⟨⟨Z794,(R Z5095 u84 84),Z794,Z794⟩,⟨(R (R Z1844 u40 40) u52 52),Z6422,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2942 57),(R Z7413 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5434 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2175,Z6803,Z2175,Z2175⟩,⟨Z3359,(R Z7737 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4801 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5672 u107 107),Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R Z6961 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3574⟩,⟨⟨Z680,Z4930,Z680,Z680⟩,⟨(R u1 Z1666 1),Z5883,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z7194,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6554 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7494,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4115,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5212,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7536,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4646,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5477 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,Z6859,Z2248,Z2248⟩,⟨Z3430,Z7812,Z3430,Z3430⟩⟩,⟨⟨Z440,(R (R Z4842 u12 12) u76 76),Z440,Z440⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5759 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2423,Z7046,Z2423,Z2423⟩,Z3658⟩,⟨⟨(R u7 Z713 7),Z5020,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z6078,Z1753,Z1753⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7269,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4223,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5253,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6745,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3206 126),(R Z7590 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4738 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5588,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6892,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3503⟩,⟨⟨Z519,(R (R (R Z4874 u12 12) u76 76) u107 107),Z519,Z519⟩,⟨(R u93 Z1582 93),(R Z5794 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2455,Z7091,Z2455,Z2455⟩,Z3725⟩,⟨⟨(R u71 Z749 71),(R Z5061 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,(R Z6362 u28 28),Z1814,Z1814⟩,⟨Z2836,(R Z7356 u28 28),Z2836,Z2836⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4431,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,Z5288,Z1053,Z1053⟩,⟨Z2151,Z6780,Z2151,Z2151⟩,⟨Z3323,(R (R Z7689 u28 28) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5630,Z1375,Z1375⟩,⟨Z2332,Z6938,Z2332,Z2332⟩,Z3534⟩,⟨⟨Z647,(R (R Z4903 u12 12) u76 76),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5831,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2498 104),Z7138,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3762⟩,⟨⟨(R Z805 u76 76),(R Z5117 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1849 104),(R Z6450 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2946 57),(R (R Z7434 u28 28) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4583,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5445 u107 107),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2185,Z6811,Z2185,Z2185⟩,⟨Z3378,(R Z7744 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4806 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5678 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6972 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3609⟩,⟨⟨Z685,Z4956,Z685,Z685⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z7204 u88 88),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u65 Z851 65),(R (R Z5160 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6602,Z1914,Z1914⟩,⟨Z3018,Z7503,Z3018,Z3018⟩,(R (R Z4033 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4139 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,Z5217,Z922,Z922⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6723,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7548,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,Z5484,Z1187,Z1187⟩,⟨Z2256,(R Z6868 u119 119),Z2256,Z2256⟩,⟨Z3446,(R Z7829 u119 119),Z3446,Z3446⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4848 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1542 126),Z5766,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2430,Z7060,Z2430,Z2430⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5025 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u114 114),Z6142,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z7294,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4239,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z5272,Z973,Z973⟩,⟨(R u57 Z2095 57),(R Z6753 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R (R Z7596 u28 28) u119 119),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4743 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5609,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2304,Z6897,Z2304,Z2304⟩,Z3512⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4879 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1588,(R Z5800 u107 107),Z1588,Z1588⟩,⟨(R (R Z2475 u40 40) u64 64),Z7103,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3733⟩,⟨⟨Z774,(R Z5066 u84 84),Z774,Z774⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨(R Z2848 u56 56),Z7373,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),Z5294,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2161 u58 58),Z6786,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3337,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4772 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z5646,Z1384,Z1384⟩,⟨(R Z2342 u125 125),Z6946,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨Z1638,Z5843,Z1638,Z1638⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7154,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3778⟩,⟨⟨(R Z809 u76 76),(R Z5130 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z1855 104),(R Z6498 u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2951 121),(R Z7450 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4595 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5450,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2194,(R Z6832 u88 88),Z2194,Z2194⟩,⟨Z3386,(R Z7750 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4812 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1475 93),Z5683,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 Z2380 126),(R Z6985 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3616⟩,⟨⟨Z693,Z4981,Z693,Z693⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7216 u88 88),Z2613,Z2613⟩,Z3822⟩,⟨⟨Z864,(R Z5165 u84 84),Z864,Z864⟩,⟨(R Z1922 u102 102),Z6619,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3022 57),(R Z7513 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4163 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5235,Z938,Z938⟩,⟨(R u71 Z2021 71),Z6733,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3117 116),Z7561,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z268,Z4671,Z268,Z268⟩,⟨(R Z1207 u56 56),Z5490,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2267 u12 12),Z6884,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3456⟩,⟨⟨(R Z488 u76 76),(R (R Z4863 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1559,Z5773,Z1559,Z1559⟩,⟨Z2443,Z7069,Z2443,Z2443⟩,Z3677⟩,⟨⟨(R u71 Z733 71),Z5034,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,Z6206,Z1768,Z1768⟩,⟨(R Z2741 u54 54),Z7303,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5277 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z6760,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,Z7614,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5617 u107 107),Z1358,Z1358⟩,⟨Z2318,Z6919,Z2318,Z2318⟩,Z3521⟩,⟨⟨Z621,(R (R Z4885 u12 12) u76 76),Z621,Z621⟩,⟨(R u93 Z1592 93),(R Z5812 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7121 u88 88),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3739⟩,⟨⟨(R Z783 u12 12),(R Z5072 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,(R Z6410 u28 28),Z1833,Z1833⟩,⟨(R u57 Z2938 57),(R Z7400 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4484,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5308,Z1077,Z1077⟩,⟨Z2167,(R Z6796 u28 28),Z2167,Z2167⟩,⟨Z3352,(R Z7709 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4777 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z5664,Z1389,Z1389⟩,⟨Z2348,Z6952,Z2348,Z2348⟩,Z3568⟩,⟨⟨(R Z676 u30 30),(R Z4916 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5852,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u57 Z2524 57),Z7179,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3784⟩,⟨⟨(R u1 Z823 1),(R Z5149 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6522 u88 88),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u121 Z2956 121),Z7465,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4615 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5466,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z6841 u28 28),Z2204,Z2204⟩,⟨Z3413,(R (R Z7765 u28 28) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4830 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),Z5689,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2393 126),(R (R Z7000 u28 28) u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3642⟩,⟨⟨Z700,Z4995,Z700,Z700⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R Z7249 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3830⟩,⟨⟨(R u50 (R u26 Z879 26) 50),(R Z5173 u84 84),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨(R u38 Z1942 38),Z6642,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u57 Z3032 57),(R Z7522 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5188 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1990 7),(R Z6699 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R (R Z7530 u28 28) u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z194,Z4623,Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5473 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,Z6849,Z2244,Z2244⟩,⟨Z3425,Z7799,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4839 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5754 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2407,(R Z7026 u119 119),Z2407,Z2407⟩,Z3651⟩,⟨⟨Z705,Z5016,Z705,Z705⟩,⟨(R u50 (R u38 Z1729 38) 50),Z6054,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R u116 Z2647 116),Z7262,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4215,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z5248,Z956,Z956⟩,⟨(R u104 Z2074 104),Z6740,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 Z3182 62),(R Z7584 u88 88),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1276 121),Z5504,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u107 107),Z6889,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3472⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1577 u29 29),(R Z5789 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2452 u107 107),(R Z7085 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3713⟩,⟨⟨(R u71 Z745 71),Z5053,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z6322,Z1790,Z1790⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7347 u88 88),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4343,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u29 29),(R Z5284 u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2145,Z6773,Z2145,Z2145⟩,⟨Z3318,Z7660,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,Z5625,Z1369,Z1369⟩,⟨Z2323,Z6928,Z2323,Z2323⟩,Z3530⟩,⟨⟨(R u93 Z635 93),(R (R Z4897 u12 12) u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1604,Z5821,Z1604,Z1604⟩,⟨(R u104 Z2489 104),(R Z7130 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3757⟩,⟨⟨Z799,(R Z5097 u84 84),Z799,Z799⟩,⟨(R u104 Z1845 104),Z6434,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2943 57),Z7416,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4559,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5436,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2177,(R Z6805 u119 119),Z2177,Z2177⟩,⟨Z3372,(R Z7738 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4803 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,(R Z5673 u107 107),Z1427,Z1427⟩,⟨(R u62 Z2360 62),Z6964,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3575⟩,⟨⟨Z682,Z4932,Z682,Z682⟩,⟨(R u1 Z1668 1),(R Z5915 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u114 114),Z7195,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),(R Z5156 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1879 38),(R Z6559 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7497,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4119,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5213 u107 107),Z917,Z917⟩,⟨(R u7 Z1996 7),Z6716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),Z7539,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4647,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5479 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R Z6862 u119 119),Z2250,Z2250⟩,⟨Z3441,(R Z7814 u119 119),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4844 u12 12) u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5760 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2425,Z7049,Z2425,Z2425⟩,Z3661⟩,⟨⟨(R u7 Z714 7),(R Z5021 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6122,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7274,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4225,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5268 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R u126 Z3209 126),(R Z7591 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4739 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u26 Z1296 26),(R Z5589 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6893,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3505⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5795 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2458,(R Z7097 u28 28),Z2458,Z2458⟩,Z3727⟩,⟨⟨(R u71 Z751 71),(R Z5063 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),(R Z6363 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2838,Z7364,Z2838,Z2838⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1054 93),Z5290,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2154,(R Z6782 u88 88),Z2154,Z2154⟩,⟨Z3325,(R (R Z7690 u28 28) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z5631,Z1376,Z1376⟩,⟨Z2334,Z6939,Z2334,Z2334⟩,Z3545⟩,⟨⟨Z652,(R Z4904 u84 84),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5833,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z7145,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3763⟩,⟨⟨(R Z806 u76 76),(R Z5122 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6462,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z2947 57),(R Z7437 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4584,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5446,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2186,Z6814,Z2186,Z2186⟩,⟨Z3382,(R Z7745 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4808 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5679 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z6976,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3611⟩,⟨⟨Z687,Z4959,Z687,Z687⟩,⟨(R u65 Z1694 65),Z5978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),(R Z7205 u28 28),(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,Z3818⟩,⟨⟨(R u65 Z853 65),(R (R Z5161 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u102 102),Z6606,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3019 57),Z7505,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,Z5218,Z924,Z924⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6724,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7549,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4667,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z5486,Z1193,Z1193⟩,⟨Z2259,Z6870,Z2259,Z2259⟩,Z3451⟩,⟨⟨Z473,(R (R (R Z4859 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R u126 Z1546 126),Z5767,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z7061,Z2435,Z2435⟩,Z3671⟩,⟨⟨(R u7 Z722 7),(R Z5027 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6155,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2719,Z7299,Z2719,Z2719⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4247,Z35,Z35⟩,⟨Z976,Z5273,Z976,Z976⟩,⟨(R u121 Z2115 121),(R Z6754 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3232 u64 64),Z7605,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4746 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5610,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,Z3515⟩,⟨⟨(R Z545 u107 107),(R (R Z4881 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1589,(R Z5801 u107 107),Z1589,Z1589⟩,⟨(R Z2477 u64 64),Z7112,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3735⟩,⟨⟨Z778,(R Z5068 u84 84),Z778,Z778⟩,⟨Z1820,Z6386,Z1820,Z1820⟩,⟨(R Z2849 u56 56),Z7379,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4473,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),Z5296,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2162 u58 58),Z6789,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3339,(R Z7701 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z334,(R (R Z4774 u12 12) u76 76),Z334,Z334⟩,⟨Z1385,Z5648,Z1385,Z1385⟩,⟨(R Z2344 u125 125),Z6947,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3563⟩,⟨⟨Z663,(R (R Z4912 u84 84) u107 107),Z663,Z663⟩,⟨Z1644,Z5846,Z1644,Z1644⟩,⟨(R u57 (R u50 Z2515 50) 57),Z7155,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3780⟩,⟨⟨(R Z810 u76 76),(R Z5131 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6502 u88 88),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2952 121),Z7454,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4596 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,Z5453,Z1129,Z1129⟩,⟨Z2196,(R Z6835 u88 88),Z2196,Z2196⟩,⟨Z3388,(R Z7751 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4826 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1476 93),Z5685,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2384 126),(R Z6986 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3618⟩,⟨⟨Z695,Z4992,Z695,Z695⟩,⟨(R u65 Z1701 65),Z6002,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,(R Z7217 u28 28),Z2626,Z2626⟩,Z3823⟩,⟨⟨(R u50 (R u26 Z873 26) 50),(R Z5167 u84 84),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1923,(R Z6626 u119 119),Z1923,Z1923⟩,⟨(R u57 Z3029 57),(R Z7514 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4176 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5237,Z940,Z940⟩,⟨(R u104 Z2061 104),Z6734,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3120 u128 128),(R Z7563 u119 119),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z287,Z4702,Z287,Z287⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨Z2279,Z6885,Z2279,Z2279⟩,Z3458⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4864 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1560,Z5779,Z1560,Z1560⟩,⟨(R Z2448 u107 107),(R Z7072 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3707⟩,⟨⟨(R u71 Z736 71),Z5038,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1770,Z6218,Z1770,Z1770⟩,⟨(R Z2744 u54 54),Z7314,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5278 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z6761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7627,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z5618 u107 107),Z1361,Z1361⟩,⟨Z2319,Z6920,Z2319,Z2319⟩,Z3524⟩,⟨⟨(R Z625 u29 29),(R (R Z4887 u12 12) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1594 93),(R Z5813 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u104 Z2482 104),(R Z7122 u88 88),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3741⟩,⟨⟨(R Z784 u12 12),(R Z5090 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6414,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2939 57),(R Z7401 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,Z4486,Z88,Z88⟩,⟨Z1079,Z5309,Z1079,Z1079⟩,⟨Z2169,Z6798,Z2169,Z2169⟩,⟨Z3353,(R Z7714 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4779 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,Z5665,Z1390,Z1390⟩,⟨(R u62 Z2351 62),Z6953,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3569⟩,⟨⟨(R Z677 u30 30),Z4925,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1658 u88 88) u128 128),Z5864,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u57 Z2525 57),Z7181,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3786⟩,⟨⟨(R u1 Z825 1),(R Z5150 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1862 104),(R (R Z6530 u88 88) u119 119),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2957 121),Z7470,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4017 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4616 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z5468,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z6842 u28 28),Z2207,Z2207⟩,⟨Z3415,Z7769,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4831 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1487 93),Z5691,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2396 u102 102),Z7002,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3644⟩,⟨⟨Z701,Z4997,Z701,Z701⟩,⟨(R u50 (R u38 Z1718 38) 50),Z6030,(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨(R Z2635 u52 52),(R Z7250 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3833⟩,⟨⟨(R u50 (R u26 Z882 26) 50),(R Z5174 u84 84),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),Z6659,(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7523 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4095,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5189 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1992 7),Z6713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z7532,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4635,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5474 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z6852,Z2245,Z2245⟩,⟨Z3427,Z7800,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5756 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2412,(R Z7043 u28 28),Z2412,Z2412⟩,Z3653⟩,⟨⟨(R u7 Z707 7),Z5017,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u50 Z1732 50),(R Z6058 u88 88),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u116 Z2649 116),Z7265,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4218 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5249 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6741,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z7588 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4734 u12 12) u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1277 121),Z5505,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6890 u88 88),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3498⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1580 93),(R Z5791 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2453 u107 107),Z7087,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3715⟩,⟨⟨(R u71 Z746 71),(R Z5058 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z6354,Z1791,Z1791⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7354 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),Z5285,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2147,Z6775,Z2147,Z2147⟩,⟨Z3319,Z7663,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z5627,Z1372,Z1372⟩,⟨Z2325,Z6933,Z2325,Z2325⟩,Z3531⟩,⟨⟨(R u93 Z641 93),(R (R Z4899 u12 12) u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,Z5822,Z1606,Z1606⟩,⟨(R u104 Z2491 104),(R Z7133 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3759⟩,⟨⟨Z800,(R Z5100 u84 84),Z800,Z800⟩,⟨(R u116 Z1847 116),Z6435,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2944 57),Z7419,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4564,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5439,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2180,(R Z6808 u28 28),Z2180,Z2180⟩,⟨Z3373,(R Z7741 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5675 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6965,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3579⟩,⟨⟨Z683,Z4933,Z683,Z683⟩,⟨(R u1 Z1672 1),Z5939,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u50 Z2570 50),Z7199,(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R (R Z5157 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6586,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7501 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4123 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z5214,Z919,Z919⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7542,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5480 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,Z6865,Z2253,Z2253⟩,⟨Z3443,Z7819,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4845 u12 12) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5761,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2427,Z7050,Z2427,Z2427⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5022 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),(R Z6131 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2700 116),Z7275,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5269,Z969,Z969⟩,⟨(R u57 Z2086 57),Z6750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7593 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4741 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5590,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u76 76),Z6894,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3506⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4876 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1585,(R Z5797 u107 107),Z1585,Z1585⟩,⟨Z2461,Z7099,Z2461,Z2461⟩,Z3729⟩,⟨⟨Z758,(R (R Z5064 u84 84) u107 107),Z758,Z758⟩,⟨(R Z1816 u107 107),Z6366,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2842,Z7367,Z2842,Z2842⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,Z5291,Z1056,Z1056⟩,⟨(R Z2157 u58 58),(R Z6783 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3326,(R (R Z7693 u28 28) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,Z3546⟩,⟨⟨Z653,(R Z4906 u84 84),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5834,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7148,Z2507,Z2507⟩,Z3775⟩,⟨⟨(R Z807 u76 76),(R Z5128 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1851 104),Z6479,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7445 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4587,Z141,Z141⟩,⟨(R (R Z1126 u88 88) u118 118),Z5447,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2187,(R (R Z6829 u28 28) u88 88),Z2187,Z2187⟩,⟨Z3384,(R (R Z7747 u28 28) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z387,(R (R Z4809 u12 12) u76 76),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z5680,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6978,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3613⟩,⟨⟨Z690,Z4961,Z690,Z690⟩,⟨(R u65 Z1695 65),(R Z5986 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7206,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3820⟩,⟨⟨(R u65 Z854 65),(R (R Z5163 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u102 102),Z6614,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3020 57),Z7508,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u84 84) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5220,Z926,Z926⟩,⟨(R u71 Z2016 71),Z6727,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7551 u119 119),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4668,Z247,Z247⟩,⟨(R Z1205 u56 56),Z5487,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2264 u12 12),Z6878,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3452⟩,⟨⟨Z484,(R (R Z4860 u12 12) u76 76),Z484,Z484⟩,⟨Z1553,Z5770,Z1553,Z1553⟩,⟨Z2437,Z7062,Z2437,Z2437⟩,Z3672⟩,⟨⟨(R u7 Z723 7),(R Z5028 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z6195 u28 28),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2735,Z7300,Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5275,Z982,Z982⟩,⟨(R u121 Z2117 121),Z6756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z7608,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4747 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5613,Z1341,Z1341⟩,⟨Z2313,(R Z6900 u119 119),Z2313,Z2313⟩,Z3517⟩,⟨⟨Z599,(R (R Z4882 u12 12) u76 76),Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z5807 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z7118 u28 28) u88 88),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3737⟩,⟨⟨(R Z779 u12 12),(R Z5069 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1822,Z6387,Z1822,Z1822⟩,⟨(R Z2850 u56 56),Z7385,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4474,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,Z5297,Z1072,Z1072⟩,⟨Z2163,Z6793,Z2163,Z2163⟩,⟨Z3341,(R Z7705 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,Z5649,Z1387,Z1387⟩,⟨(R Z2345 u125 125),(R Z6949 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3564⟩,⟨⟨Z667,(R Z4913 u84 84),Z667,Z667⟩,⟨(R (R Z1654 u88 88) u128 128),Z5848,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 (R u50 Z2516 50) 57),Z7167,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5134 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),(R Z6506 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2953 121),Z7461,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z164,(R Z4602 u107 107),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5464 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z6839 u28 28),Z2198,Z2198⟩,⟨Z3390,(R (R Z7753 u28 28) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4828 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1479 93),Z5686,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 Z2386 126),(R Z6988 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨Z696,(R Z4993 u107 107),Z696,Z696⟩,⟨(R u65 Z1703 65),Z6003,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z7220,Z2629,Z2629⟩,Z3824⟩,⟨⟨(R u26 Z875 26),(R Z5170 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1929 38),Z6638,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3030 57),(R Z7515 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4183 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5238 u107 107),Z942,Z942⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6735,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z294,Z4715,Z294,Z294⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5493,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2280,Z6886,Z2280,Z2280⟩,Z3469⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4866 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1562,Z5784,Z1562,Z1562⟩,⟨(R Z2449 u107 107),Z7074,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3708⟩,⟨⟨(R u71 Z739 71),Z5040,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,Z6238,Z1773,Z1773⟩,⟨Z2764,(R Z7322 u28 28),Z2764,Z2764⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4334 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5280 u107 107),Z1023,Z1023⟩,⟨(R Z2131 u107 107),Z6764,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z7633 u28 28) u88 88),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5621 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,Z6924,Z2320,Z2320⟩,Z3525⟩,⟨⟨(R u93 Z628 93),(R (R Z4888 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1595 93),(R Z5816 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2484,(R Z7124 u88 88),Z2484,Z2484⟩,Z3752⟩,⟨⟨Z787,(R Z5092 u84 84),Z787,Z787⟩,⟨(R (R Z1841 u40 40) u52 52),Z6418,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u57 Z2940 57),Z7407,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4499,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5312,Z1082,Z1082⟩,⟨Z2171,Z6799,Z2171,Z2171⟩,⟨Z3355,(R Z7733 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4780 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z5668,Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z6955,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3570⟩,⟨⟨(R Z678 u30 30),Z4927,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,Z5865,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z7185,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3787⟩,⟨⟨(R u1 Z827 1),(R Z5152 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6542 u28 28),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4617 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5469,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z6844 u28 28),Z2210,Z2210⟩,⟨Z3417,Z7772,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4833 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1490 93),Z5692,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,Z7003,Z2401,Z2401⟩,Z3645⟩,⟨⟨Z702,Z4998,Z702,Z702⟩,⟨(R u38 Z1723 38),Z6038,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2637 u52 52),(R Z7253 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3835⟩,⟨⟨(R u50 (R u26 Z884 26) 50),(R Z5176 u84 84),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨(R (R u38 Z1949 38) u54 54),Z6690,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u57 Z3034 57),(R Z7524 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28487 ok28487)
