import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s23661 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067101671478) (lf 155653) (lf 155653)) (node (lf 792728653582860428) (lf 134701181403148) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287348821) (lf 3408215)) (node (node (lf 112711552835717) (lf 8486421108292781178934) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161190) (lf 7969624018563054534664) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101272273) (lf 126454307283046)) (node (node (lf 14563860617) (lf 1035951072483262560) (lf 14563860617) (lf 14563860617)) (node (lf 5973270597) (lf 999913476418420816) (lf 5973270597) (lf 5973270597)) (lf 7584211051) (lf 92369446535208)) (node (node (lf 95119098552453) (lf 1008926169741606998) (lf 95119098552453) (lf 95119098552453)) (node (lf 14966989007) (lf 8781623047872106397734) (lf 14966989007) (lf 14966989007)) (lf 136356019617974) (lf 1053965468576858208))) (node (node (node (lf 1597603) (lf 112161729462348) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 1103496267982045206) (lf 12819243183) (lf 12819243183)) (lf 1558297154224275530) (lf 3391845)) (node (node (lf 1302663) (lf 1080963973643943990) (lf 1302663) (lf 1302663)) (node (lf 11946770586) (lf 7231871349203642138632) (lf 11946770586) (lf 11946770586)) (lf 13208400242012121219142) (lf 954863185889493046)) (node (node (lf 121506572230797) (lf 8855392030659290234956) (lf 121506572230797) (lf 121506572230797)) (node (lf 113813212455107) (lf 7305793441184017317910) (lf 113813212455107) (lf 113813212455107)) (lf 1974385) (lf 105565331357750)) (node (node (lf 127005338443943) (lf 1117021358502264918) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965201) (lf 8191246185913173721150) (lf 7583965201) (lf 7583965201)) (lf 210014640521278) (lf 1008900885806055464))) (node (node (node (lf 7231862348606289805445) (lf 131952938975318) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849705) (lf 1103496269324222506) (lf 132503030849705) (lf 132503030849705)) (lf 15101305045) (lf 3408241)) (node (node (lf 14026940557) (lf 9150639002936354357302) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 7969876220142187741192) (lf 13624713411) (lf 13624713411)) (lf 9076870067985174806694) (lf 131954281341040)) (node (node (lf 12819095703) (lf 1053954470105088076) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921925) (lf 999895885306118192) (lf 44535388921925) (lf 44535388921925)) (lf 1085497268139327664) (lf 126456723374182)) (node (node (lf 128104447402149) (lf 1053965465221365856) (lf 128104447402149) (lf 128104447402149)) (node (lf 6107603027) (lf 7969903275824812474438) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 105564391374888))) (node (node (node (lf 221195) (lf 1117019162968784998) (lf 221195) (lf 221195)) (node (lf 1499315) (lf 1103503967784779846) (lf 1499315) (lf 1499315)) (lf 1008928926708908190) (lf 3506553)) (node (node (lf 14295408787) (lf 1080980471687282772) (lf 14295408787) (lf 14295408787)) (node (lf 116561924366530) (lf 1044957168468213768) (lf 116561924366530) (lf 116561924366530)) (lf 1630361895557480490) (lf 123154362826848)) (node (node (lf 1843393) (lf 8634058127770183745620) (lf 1843393) (lf 1843393)) (node (lf 8707854109071898132676) (lf 7969849215037097885734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2040053) (lf 1080980469271363668)) (node (node (lf 11745468587) (lf 9150666053121420951658) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834406036) (lf 1044957173300052048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457353) (lf 8486511172588747358248)))) (node (node (node (node (lf 1138821) (lf 1116992774689718326) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 1103500665357533196) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526963769431) (lf 3359067)) (node (node (lf 7527046280383705464964) (lf 8043735279319965663286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 450601) (lf 7305586267904576503816) (lf 450601) (lf 450601)) (lf 7181492323) (lf 105564391661608)) (node (node (lf 118757323341960) (lf 126456722931812) (lf 118757323341960) (lf 118757323341960)) (node (lf 5973270537) (lf 130857454174318) (lf 5973270537) (lf 5973270537)) (lf 132507192090855) (lf 100067102130230)) (node (node (lf 92370051022980) (lf 1080983764853276758) (lf 92370051022980) (lf 92370051022980)) (node (lf 16040714443) (lf 8191291210914331230250) (lf 16040714443) (lf 16040714443)) (lf 1121531563521933528) (lf 128653330301028))) (node (node (node (lf 4630585349) (lf 1053954474534322252) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 134703329083460) (lf 16040452267) (lf 16040452267)) (lf 121510733373595) (lf 3359079)) (node (node (lf 1695903) (lf 9150566945342316298294) (lf 1695903) (lf 1695903)) (node (lf 12953575599) (lf 8191102041038283653128) (lf 12953575599) (lf 12953575599)) (lf 135805726957799) (lf 1035927979182309430)) (node (node (lf 1302559) (lf 112156897624140) (lf 1302559) (lf 1302559)) (node (lf 129206375243971) (lf 7969885235038023893014) (lf 129206375243971) (lf 129206375243971)) (lf 1657386792661942320) (lf 981884784794615862)) (node (node (lf 6715398561535624495238) (lf 8634085152666482901082) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132506252353741) (lf 7674737355146901635140) (lf 132506252353741) (lf 132506252353741)) (lf 3227913) (lf 864791195287994408))) (node (node (node (lf 319495) (lf 1035947772606201946) (lf 319495) (lf 319495)) (node (lf 132503030833321) (lf 1103500667773452336) (lf 132503030833321) (lf 132503030833321)) (lf 14832803997) (lf 3506545)) (node (node (lf 1450129) (lf 981896881838440524) (lf 1450129) (lf 1450129)) (node (lf 14161600707) (lf 7674737322161552801800) (lf 14161600707) (lf 14161600707)) (lf 136905372803241) (lf 116557292945492)) (node (node (lf 12953313437) (lf 8855473095452583051340) (lf 12953313437) (lf 12953313437)) (node (lf 1495239061920104516) (lf 972886382169751622) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 203417570787410) (lf 954875281658249292)) (node (node (lf 97318121808009) (lf 8855473106447699329120) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916691) (lf 8781587036667273412678) (lf 14295916691) (lf 14295916691)) (lf 3162411) (lf 1116998271979421736))) (node (node (node (lf 1269899) (lf 954868686333313078) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 134705745313866) (lf 1466515) (lf 1466515)) (lf 1585320401457315920) (lf 3359103)) (node (node (lf 117108525670533) (lf 12885721174) (lf 117108525670533) (lf 117108525670533)) (node (lf 954875284410613892) (lf 8191327223218675843084) (lf 954875284410613892) (lf 954875284410613892)) (lf 1071986469458690218) (lf 1080987064931844192)) (node (node (lf 2886000675) (lf 8486511196778003169364) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 7674728331454972461094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495) (lf 126454307012694)) (node (node (lf 11745452195) (lf 134701181370376) (lf 11745452195) (lf 11745452195)) (node (lf 52232775721043) (lf 1071984269159415896) (lf 52232775721043) (lf 52232775721043)) (lf 3293515) (lf 1053934678895788072)))) (node (node (node (node (lf 1204359) (lf 119859653738586) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 134702926299198) (lf 7449485359) (lf 7449485359)) (lf 8120901717) (lf 3490139)) (node (node (lf 1187979) (lf 8634031089679745056822) (lf 1187979) (lf 1187979)) (node (lf 171531867439144) (lf 7305604282303086018568) (lf 171531867439144) (lf 171531867439144)) (lf 15772442819) (lf 1008898684568207400)) (node (node (lf 10537361555) (lf 1080990367291932774) (lf 10537361555) (lf 10537361555)) (node (lf 5973352457) (lf 8191102048734865047574) (lf 5973352457) (lf 5973352457)) (lf 132507192058031) (lf 11544002646)) (node (node (lf 88858040197222780681601030) (lf 1053965465221333078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297862) (lf 7674737344151785357360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905574121688) (lf 1117019161895043174))) (node (node (node (lf 11074084997) (lf 116559776088148) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 16443572388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 999920078253867162) (lf 3359083)) (node (node (lf 3288473613) (lf 9150593966940080570422) (lf 3288473613) (lf 3288473613)) (node (lf 12819292335) (lf 7674638242969750470664) (lf 12819292335) (lf 12819292335)) (lf 127008828350631) (lf 12886007894)) (node (node (lf 6375858207) (lf 8265123241897275113548) (lf 6375858207) (lf 6375858207)) (node (lf 129207314800843) (lf 8191291199919214952470) (lf 129207314800843) (lf 129207314800843)) (lf 132507192074417) (lf 1080963976596946998)) (node (node (lf 8486322024707295297670) (lf 1053962166686482522) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670284) (lf 8781541999571487998020) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244301) (lf 819747497869492264))) (node (node (node (lf 1368199) (lf 1035951071141085280) (lf 1368199) (lf 1368199)) (node (lf 106114751733905) (lf 1103492972534120516) (lf 106114751733905) (lf 106114751733905)) (lf 53332690034775) (lf 3473779)) (node (node (lf 10134659219) (lf 1080976073640771660) (lf 10134659219) (lf 10134659219)) (node (lf 8338874188302428700867) (lf 8781541966586139164680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136355080093864) (lf 1053958870097805396)) (node (node (lf 1286289) (lf 981901273039814740) (lf 1286289) (lf 1286289)) (node (lf 121509793849541) (lf 999917875538673752) (lf 121509793849541) (lf 121509793849541)) (lf 2007219) (lf 1080976071224852556)) (node (node (lf 792726454291169416) (lf 1053968763756265572) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1531272257522516036) (lf 1044957172628963398) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211569) (lf 8855392010868080934952))) (node (node (node (lf 9887797105876965343236) (lf 105565330898998) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691307031) (lf 1103512764549021776) (lf 3691307031) (lf 3691307031)) (lf 193520556769360) (lf 3473791)) (node (node (lf 10671546515) (lf 136352327729238) (lf 10671546515) (lf 10671546515)) (node (lf 6912925767) (lf 891803995617148966) (lf 6912925767) (lf 6912925767)) (lf 16175177963) (lf 94569275555880)) (node (node (lf 15235063971) (lf 1080980466318475348) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 7969885243834116915238) (lf 5436465223) (lf 5436465223)) (lf 974935) (lf 1008926173768187994)) (node (node (lf 97318390292645) (lf 1103490769484300296) (lf 97318390292645) (lf 97318390292645)) (lf 48934106488855) (lf 3457357) (lf 8855473075661373751336)))) (node (node (node (node (lf 1335435) (lf 128655746760810) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 134704671129688) (lf 7449468967) (lf 7449468967)) (lf 16711885013) (lf 3440993)) (node (node (lf 1695889) (lf 1008906378532274230) (lf 1695889) (lf 1695889)) (node (lf 12013887643) (lf 891802895300214792) (lf 12013887643) (lf 12013887643)) (lf 195719848542276) (lf 12886311051)) (node (node (lf 14698111123) (lf 954875276960628812) (lf 14698111123) (lf 14698111123)) (node (lf 58829979623499) (lf 7969849206241004863510) (lf 58829979623499) (lf 58829979623499)) (lf 1080995317913796782) (lf 126455381196902)) (node (node (lf 96218610196643) (lf 131948912345174) (lf 96218610196643) (lf 96218610196643)) (node (lf 7583965261) (lf 1071984266475061296) (lf 7583965261) (lf 7583965261)) (lf 16376496348) (lf 105564660367400))) (node (node (node (lf 13221601413) (lf 119858310889558) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795094032) (lf 1103496269055787046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15101305051) (lf 3506539)) (node (node (lf 5436219409) (lf 1116992771199893558) (lf 5436219409) (lf 5436219409)) (node (lf 12953567408) (lf 7674701293364533772296) (lf 12953567408) (lf 12953567408)) (lf 9076870068535266394278) (lf 12886007908)) (node (node (lf 1826975) (lf 9150566957436944203852) (lf 1826975) (lf 1826975)) (node (lf 8634058124478226456714) (lf 7674737332057157451802) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1085498367919587536) (lf 12886179926)) (node (node (lf 2751782921) (lf 8855491117547673960538) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670224) (lf 8781587035567761784900) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162391) (lf 954868685393788968))) (node (node (node (lf 11342520453) (lf 128654404042852) (lf 11342520453) (lf 11342520453)) (node (lf 7084346957107568115856) (lf 134705745264708) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 123710025195727) (lf 3408249)) (node (node (lf 12013756563) (lf 1008922877649223764) (lf 12013756563) (lf 12013756563)) (node (lf 6778691653) (lf 1044949471886704648) (lf 6778691653) (lf 6778691653)) (lf 61030076604459) (lf 126452897726550)) (node (node (lf 15100780689) (lf 1053958868151484500) (lf 15100780689) (lf 15100780689)) (node (lf 130306155323589) (lf 7231916401692590342182) (lf 130306155323589) (lf 130306155323589)) (lf 1859795) (lf 1008922875233304660)) (node (node (lf 1044931881915941000) (lf 1117021358502264932) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121510599237829) (lf 1071984268219891786) (lf 121510599237829) (lf 121510599237829)) (lf 3277113) (lf 1035920280117755944))) (node (node (node (lf 112710479126669) (lf 1116998272918945846) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617327796375) (lf 1103512765488545886) (lf 100617327796375) (lf 100617327796375)) (lf 15101321433) (lf 112160655638535)) (node (node (lf 1237141) (lf 1053962172457893978) (lf 1237141) (lf 1237141)) (node (lf 126457193447558) (lf 972885281584382020) (lf 126457193447558) (lf 126457193447558)) (lf 16175177901) (lf 954855490448949288)) (node (node (lf 12013887651) (lf 9150621005030519259220) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 8191291208715307974694) (lf 7449731147) (lf 7449731147)) (lf 7986667575) (lf 1080983767806247002)) (node (node (lf 130303739125901) (lf 1103503963624030216) (lf 130303739125901) (lf 130303739125901)) (lf 103367511432038939215151174) (lf 3424597) (lf 954863188104085558))))) (node (node (node (node (node (lf 286725) (lf 1035927981396901942) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 1103489670241091596) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5973401685) (lf 3424599)) (node (node (lf 112711552966797) (lf 8633995060882726027318) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161174) (lf 882786899952435208) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1013431976714764496) (lf 136349911933048)) (node (node (lf 1220745) (lf 1053965470992777312) (lf 1220745) (lf 1220745)) (node (lf 4765294601) (lf 127557308678224) (lf 4765294601) (lf 4765294601)) (lf 7584211047) (lf 1053934682251280424)) (node (node (lf 774711505958748292) (lf 119853479051350) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16040730831) (lf 1044957170481479718) (lf 16040730831) (lf 16040730831)) (lf 2039929) (lf 1080987066341130336))) (node (node (node (lf 7158066364012550996100) (lf 981896880496263244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 1103500666028621846) (lf 16040468655) (lf 16040468655)) (lf 1558297154224275482) (lf 3424613)) (node (node (lf 1433735) (lf 1116992771199778870) (lf 1433735) (lf 1433735)) (node (lf 104465551409306) (lf 7305658325498614562824) (lf 104465551409306) (lf 104465551409306)) (lf 13208400242012121219110) (lf 100064618528822)) (node (node (lf 10537312397) (lf 9150539935839179931724) (lf 10537312397) (lf 10537312397)) (node (lf 120410416455883) (lf 7674728322658879438870) (lf 120410416455883) (lf 120410416455883)) (lf 62129856716849) (lf 918834390011314230)) (node (node (lf 127005875314855) (lf 1117024657037197398) (lf 127005875314855) (lf 127005875314855)) (node (lf 123709085573325) (lf 7969930293024530235454) (lf 123709085573325) (lf 123709085573325)) (lf 210014103650366) (lf 1035922483570327592))) (node (node (node (lf 1105927) (lf 136350985551958) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 1103489672657010736) (lf 132504104607919) (lf 132504104607919)) (lf 15101305037) (lf 3441009)) (node (node (lf 1187977) (lf 9150666024534118629430) (lf 1187977) (lf 1187977)) (node (lf 14161584323) (lf 8191237149027105013768) (lf 14161584323) (lf 14161584323)) (lf 136905372803303) (lf 136352327852152)) (node (node (lf 14966579351) (lf 1080976068271964236) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921869) (lf 891820489365307460) (lf 44535388921869) (lf 44535388921869)) (lf 974947) (lf 128655746629738)) (node (node (lf 97318121824393) (lf 1080987063388242016) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107619411) (lf 7969930297422576746566) (lf 6107619411) (lf 6107619411)) (lf 3162407) (lf 1035933478686605352))) (node (node (node (lf 352267) (lf 1117021361992040554) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 134705745281094) (lf 12282388643) (lf 12282388643)) (lf 123160269275294) (lf 3187075)) (node (node (lf 10537312389) (lf 1117009268706312276) (lf 10537312389) (lf 10537312389)) (node (lf 954875284410613892) (lf 7674737324360576057356) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411765419) (lf 1035951068658057312)) (node (node (lf 15101075601) (lf 8855419056655101018196) (lf 15101075601) (lf 15101075601)) (node (lf 8117504253868195217548) (lf 8191210143922015158310) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007253) (lf 1117009266290393172)) (node (node (lf 11611234467) (lf 1103458883646619656) (lf 11611234467) (lf 11611234467)) (node (lf 9002984002601856041108) (lf 8781650092559614853200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490121) (lf 8634085125178692206632)))) (node (node (node (node (lf 1204357) (lf 112163072344140) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 134705744805900) (lf 1433647) (lf 1433647)) (lf 8120901719) (lf 3391835)) (node (node (lf 7527046286980976582794) (lf 8265096208204882935862) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 991287) (lf 7674521149379438624776) (lf 991287) (lf 991287)) (lf 15772475619) (lf 105564391694376)) (node (node (lf 1269787) (lf 131954281152612) (lf 1269787) (lf 1269787)) (node (lf 5973352517) (lf 882795696984981526) (lf 5973352517) (lf 5973352517)) (lf 132507192090831) (lf 12886311068)) (node (node (lf 94569074278532) (lf 1117012562409111638) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 7305793455477668479024) (lf 14966972615) (lf 14966972615)) (lf 136905708437736) (lf 131951865233508))) (node (node (node (lf 4630618117) (lf 1117004869317623884) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 134703463301190) (lf 12819226791) (lf 12819226791)) (lf 122610245001371) (lf 3408231)) (node (node (lf 1695919) (lf 1008906378800791606) (lf 1695919) (lf 1695919)) (node (lf 12953575583) (lf 1044926382142177288) (lf 12953575583) (lf 12953575583)) (lf 131407277777095) (lf 1080963975187660854)) (node (node (lf 2080595991) (lf 1035940071327055948) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 8191246163922941165590) (lf 129207314784459) (lf 129207314784459)) (lf 202317723467824) (lf 1008906382558887990)) (node (node (lf 8486285992611741450374) (lf 8855446081551400173658) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085556881) (lf 7969885260326791331908) (lf 123709085556881) (lf 123709085556881)) (lf 3260681) (lf 7822239234749645635624))) (node (node (node (lf 581639) (lf 1053962171115716698) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 134705745100848) (lf 106114751766673) (lf 106114751766673)) (lf 14832738461) (lf 3359091)) (node (node (lf 1712273) (lf 1008918479602712652) (lf 1712273) (lf 1712273)) (node (lf 15235342531) (lf 7969885227341442498568) (lf 15235342531) (lf 15235342531)) (lf 136355549880550) (lf 1008922873824018516)) (node (node (lf 1581215) (lf 9150621000632472748108) (lf 1581215) (lf 1581215)) (node (lf 114912724082885) (lf 127556637720646) (lf 114912724082885) (lf 114912724082885)) (lf 2023669) (lf 112160655835212)) (node (node (lf 128104984289445) (lf 9150621011627589025888) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698569923) (lf 8191327255104513048646) (lf 14698569923) (lf 14698569923)) (lf 3195179) (lf 8265060171711282511912))) (node (node (node (lf 1400971) (lf 105565330784310) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 1103500669920936016) (lf 1499191) (lf 1499191)) (lf 193520556818520) (lf 3383707)) (node (node (lf 954848892909928580) (lf 126456722931798) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 116561924366468) (lf 1044953870201716748) (lf 116561924366468) (lf 116561924366468)) (lf 1071986469458493610) (lf 1117015861950873696)) (node (node (lf 11208532131) (lf 8634085149367948017748) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898083468) (lf 7969876236634862157862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121147479) (lf 128653330301014)) (node (node (lf 15772016811) (lf 1103473177297993736) (lf 15772016811) (lf 15772016811)) (node (lf 48934106587159) (lf 1071984269562069086) (lf 48934106587159) (lf 48934106587159)) (lf 3342667) (lf 1080956277062664232)))) (node (node (node (node (lf 1335431) (lf 123158188621920) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 134703328952388) (lf 3154468903) (lf 3154468903)) (lf 8120967257) (lf 3318163)) (node (node (lf 1187975) (lf 8855392018564662329398) (lf 1187975) (lf 1187975)) (node (lf 12819259563) (lf 7674539163777948139528) (lf 12819259563) (lf 12819259563)) (lf 15772442787) (lf 92368037249064)) (node (node (lf 120407060603027) (lf 1117019164310962278) (lf 120407060603027) (lf 120407060603027)) (node (lf 1477229061658427460) (lf 1044926383081701398) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 131407411994831) (lf 119858311430234)) (node (node (lf 88859811084653856798556166) (lf 1080987063388209238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 7969885249331675054128) (lf 1712209) (lf 1712209)) (lf 2007277) (lf 1080992563899269226))) (node (node (node (lf 13221568645) (lf 1035944474071318612) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 134706147655790) (lf 1450033) (lf 1450033)) (lf 999920078253801626) (lf 3391851)) (node (node (lf 5435957261) (lf 1035927976699265078) (lf 5435957261) (lf 5435957261)) (node (lf 12819292319) (lf 1044931879700398088) (lf 12819292319) (lf 12819292319)) (lf 131407143297191) (lf 12886040662)) (node (node (lf 1302683) (lf 981896875664425036) (lf 1302683) (lf 1302683)) (node (lf 129207314768067) (lf 8781587010278994346006) (lf 129207314768067) (lf 129207314768067)) (lf 132507191877809) (lf 1116992773615976502)) (node (node (lf 1384489) (lf 1080983764853358682) (lf 1384489) (lf 1384489)) (node (lf 1008921229322190992) (lf 7969930296323065118788) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162383) (lf 8486322021404397453352))) (node (node (node (lf 1630343) (lf 1053965469650600032) (lf 1630343) (lf 1630343)) (node (lf 132504104607913) (lf 1103496271069052996) (lf 132504104607913) (lf 132504104607913)) (lf 6510338139) (lf 3506547)) (node (node (lf 10403094675) (lf 1117004870659801164) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 7969903241739952013320) (lf 1613893) (lf 1613893)) (lf 136355549880488) (lf 1117009264881107028)) (node (node (lf 1581213) (lf 1008922871206690900) (lf 1581213) (lf 1581213)) (node (lf 130305886871749) (lf 127557845680216) (lf 130305886871749) (lf 130305886871749)) (lf 2023651) (lf 1117004868243882060)) (node (node (lf 1044931881915957412) (lf 1080990361923141732) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 186922882998354) (lf 8781650087062056714310) (lf 186922882998354) (lf 186922882998354)) (lf 3244337) (lf 9150539916047970631720))) (node (node (node (lf 95117487743109) (lf 1035933479626129462) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307581975) (lf 1103503968992739416) (lf 34638307581975) (lf 34638307581975)) (lf 123710025212113) (lf 3506559)) (node (node (lf 12282159251) (lf 1008926176184107098) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 999890386674237478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726093) (lf 819747501627588648)) (node (node (lf 11476983971) (lf 1117009263874310228) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 8191246172719034187814) (lf 6376005711) (lf 6376005711)) (lf 974903) (lf 119857237229658)) (node (node (lf 97318390292621) (lf 1103492968507588616) (lf 97318390292621) (lf 97318390292621)) (lf 52232641470487) (lf 3490125) (lf 8855491090059883266088)))) (node (node (node (node (lf 1597579) (lf 131954281644144) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 134705073782878) (lf 7449600047) (lf 7449600047)) (lf 16711950553) (lf 3490145)) (node (node (lf 1302667) (lf 100062269718582) (lf 1302667) (lf 1302667)) (node (lf 12752142506) (lf 936838891574001672) (lf 12752142506) (lf 12752142506)) (lf 23891583044) (lf 105565331185718)) (node (node (lf 8043492070650799079562) (lf 8265096220299510841420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99739700883462732043010058) (lf 8191210135125922136086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1080995317913600174) (lf 128654404452458)) (node (node (lf 100616656707747) (lf 136347495727190) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436448785) (lf 7969876249829001691198) (lf 5436448785) (lf 5436448785)) (lf 7449862207) (lf 918828893258481704))) (node (node (node (lf 11074183301) (lf 11543543894) (lf 11074183301) (lf 11074183301)) (node (lf 97318524526761) (lf 1103500667102363686) (lf 97318524526761) (lf 97318524526761)) (lf 14832853205) (lf 3285391)) (node (node (lf 9731940489) (lf 8634112154473037873206) (lf 9731940489) (lf 9731940489)) (node (lf 5033730115) (lf 7969849198544423469064) (lf 5033730115) (lf 5033730115)) (lf 8781695141208057757862) (lf 126456723202150)) (node (node (lf 10671579287) (lf 1008918473428697164) (lf 10671579287) (lf 10671579287)) (node (lf 8634058123378647646346) (lf 7969885237237047148570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1085498367919587504) (lf 119859653607514)) (node (node (lf 3288670217) (lf 9150639022727563657306) (lf 3288670217) (lf 3288670217)) (node (lf 1080987069898653840) (lf 8191327254005001420868) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3211543) (lf 105564391260200))) (node (node (node (lf 11342585993) (lf 136350985551972) (lf 11342585993) (lf 11342585993)) (node (lf 8855234388183685070992) (lf 1103512763743715396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 123160269373646) (lf 3424633)) (node (node (lf 14161240211) (lf 116561118265428) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 8191327221019652587528) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545429098570) (lf 136348502523990)) (node (node (lf 15101075613) (lf 1080980466318360660) (lf 15101075613) (lf 15101075613)) (node (lf 114912724033677) (lf 8191147093527231856678) (lf 114912724033677) (lf 114912724033677)) (lf 1859763) (lf 116558702346324)) (node (node (lf 1400875) (lf 1117024657037197412) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 8191327260602071187536) (lf 119311307415701) (lf 119311307415701)) (lf 3350935) (lf 1080956277062549544))) (node (node (node (lf 112711552868493) (lf 7822338321638029361206) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 134706148212846) (lf 105015642742935) (lf 105015642742935)) (lf 15101321425) (lf 112160655638539)) (node (node (lf 10134659209) (lf 1080983770222166106) (lf 10134659209) (lf 10134659209)) (node (lf 126457663250566) (lf 999906879348654148) (lf 126457663250566) (lf 126457663250566)) (lf 15906480301) (lf 92369446420520)) (node (node (lf 15235113123) (lf 8855491114249139077204) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 1044949473899970598) (lf 6375989319) (lf 6375989319)) (lf 16712130791) (lf 1117012564825276506)) (node (node (lf 97318390243469) (lf 134705744773128) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215151126) (lf 3473749) (lf 100067101556790))))) (node (node (node (node (node (lf 286739) (lf 1053942379906416694) (lf 286739) (lf 286739)) (node (lf 1062946280693907596) (lf 1103490769752735756) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882133) (lf 3473751)) (node (node (lf 6346382602072256233604) (lf 8855355989767643299894) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107986125593821334) (lf 891794099207192584) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6913040483) (lf 136349911965816)) (node (node (lf 1777813) (lf 1080987068757049440) (lf 1777813) (lf 1777813)) (node (lf 5973352519) (lf 127557845549144) (lf 5973352519) (lf 5973352519)) (lf 7449960551) (lf 1080956280015552552)) (node (node (lf 94569275629730) (lf 1035947767908483158) (lf 94569275629730) (lf 94569275629730)) (node (lf 13893198023) (lf 1071984265803972646) (lf 13893198023) (lf 13893198023)) (lf 206716307161176) (lf 1117015863360159840))) (node (node (node (lf 1089541) (lf 112161729577036) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 134701315817510) (lf 11745452199) (lf 11745452199)) (lf 1558297154224209946) (lf 3457381)) (node (node (lf 1695879) (lf 8265123229802647207990) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 7674593206973476683784) (lf 1564735) (lf 1564735)) (lf 13208400238163494748198) (lf 1008906381149601846)) (node (node (lf 14832345229) (lf 981896874993303628) (lf 14832345229) (lf 14832345229)) (node (lf 129206509478091) (lf 8781532967083465801750) (lf 129206509478091) (lf 129206509478091)) (lf 202317723713616) (lf 954863187030343734)) (node (node (lf 127005875298467) (lf 1008926170010091610) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178595533) (lf 8191327250706466537534) (lf 132505178595533) (lf 132505178595533)) (lf 3482023) (lf 1053936882079842344))) (node (node (node (lf 73735) (lf 1008926174841929818) (lf 73735) (lf 73735)) (node (lf 106114751766697) (lf 1103490772168654896) (lf 106114751766697) (lf 106114751766697)) (lf 15101304989) (lf 3457393)) (node (node (lf 11879456905) (lf 954875284074168396) (lf 11879456905) (lf 11879456905)) (node (lf 15235326147) (lf 1044942874816839688) (lf 15235326147) (lf 15235326147)) (lf 132506789404841) (lf 954875280248963148)) (node (node (lf 14966841503) (lf 1117004865827799116) (lf 14966841503) (lf 14966841503)) (node (lf 42336231399437) (lf 999906880422395972) (lf 42336231399437) (lf 42336231399437)) (lf 974931) (lf 131954281513072)) (node (node (lf 128104984289447) (lf 1117015860944076896) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698586323) (lf 8191291226307494019142) (lf 14698586323) (lf 14698586323)) (lf 3227943) (lf 1053947877196120104))) (node (node (node (lf 614411) (lf 1117024660526923888) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 1103512763877933126) (lf 12282388627) (lf 12282388627)) (lf 122610177917086) (lf 3219847)) (node (node (lf 14295474325) (lf 119859653066838) (lf 14295474325) (lf 14295474325)) (node (lf 112163408068740) (lf 7969885229540465754124) (lf 112163408068740) (lf 112163408068740)) (lf 129207851638955) (lf 1035951068926492768)) (node (node (lf 1008911880251736208) (lf 9150566961834990714964) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8707800064226900869260) (lf 1044939578295173158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543) (lf 123155772080214)) (node (node (lf 129204227498147) (lf 134700107628552) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002017000365523092) (lf 1071984268622544976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195211) (lf 9150593959243499175976)))) (node (node (node (node (lf 1335429) (lf 116561118855252) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 16443015316) (lf 3288719399) (lf 3288719399)) (lf 6510288981) (lf 3440987)) (node (node (lf 7527046286980775231620) (lf 954863183272247350) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120623145) (lf 7969669054559328321544) (lf 8120623145) (lf 8120623145)) (lf 15504007363) (lf 954855489039663144)) (node (node (lf 1270031589404983306) (lf 136352327729252) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 5436383241) (lf 7305658333195195957270) (lf 5436383241) (lf 5436383241)) (lf 132507192090799) (lf 112161730035788)) (node (node (lf 94569275629700) (lf 123152013983830) (lf 94569275629700) (lf 94569275629700)) (node (lf 16040714439) (lf 7674728336952530599984) (lf 16040714439) (lf 16040714439)) (lf 136905708437720) (lf 136349911810148))) (node (node (node (lf 9463472261) (lf 116559775973460) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 134704134389840) (lf 16040452263) (lf 16040452263)) (lf 120410684874907) (lf 3424615)) (node (node (lf 7600842271574581133446) (lf 8486511180285328752694) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691372719) (lf 7231916385199915925512) (lf 106115691372719) (lf 106115691372719)) (lf 131407277777063) (lf 1116992772206690358)) (node (node (lf 4228112407) (lf 1080976068271849548) (lf 4228112407) (lf 4228112407)) (node (lf 120410416439491) (lf 1044943975268007958) (lf 120410416439491) (lf 120410416439491)) (lf 132507192107241) (lf 100066027929654)) (node (node (lf 8486322021408760414342) (lf 9150593986731289870426) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178579089) (lf 8191246189211708604484) (lf 132505178579089) (lf 132505178579089)) (lf 3293449) (lf 819747496929968168))) (node (node (node (lf 1122439) (lf 1117012565899018330) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 134705745215550) (lf 132504104607917) (lf 132504104607917)) (lf 8265136760400524181660) (lf 3391859)) (node (node (lf 14027202705) (lf 112163071754316) (lf 14027202705) (lf 14027202705)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 1117024664621465768) (lf 116557293060180)) (node (node (lf 1843359) (lf 9150639015030982262860) (lf 1843359) (lf 1843359)) (node (lf 121510062301387) (lf 972891879727890512) (lf 121510062301387) (lf 121510062301387)) (lf 2007267) (lf 1035940074951065676)) (node (node (lf 128104447385737) (lf 9150639026026098540640) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569875) (lf 1044953874094030918) (lf 14698569875) (lf 14698569875)) (lf 3244331) (lf 8633995053186144632872))) (node (node (node (lf 1663115) (lf 981890284097585206) (lf 1663115) (lf 1663115)) (node (lf 4228309031) (lf 1103503968455868496) (lf 4228309031) (lf 4228309031)) (lf 193520556818512) (lf 3408255)) (node (node (lf 1237015) (lf 128655746220118) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1071984264059142156) (lf 1630279) (lf 1630279)) (lf 1062978719843958954) (lf 126452897726564)) (node (node (lf 11476967587) (lf 8855446078252865290324) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 1044942876830105638) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 131951865233494)) (node (node (lf 15771984035) (lf 1103478674856214536) (lf 15771984035) (lf 15771984035)) (lf 52232775721031) (lf 3391821) (lf 1116985074618499112)))) (node (node (node (node (lf 1597575) (lf 12886311012) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 134703463170118) (lf 7449468971) (lf 7449468971)) (lf 136904298930389) (lf 3375457)) (node (node (lf 1302673) (lf 9150539923744552026166) (lf 1302673) (lf 1302673)) (node (lf 12819259547) (lf 747687707224096776) (lf 12819259547) (lf 12819259547)) (lf 195719848542276) (lf 1035920282332479528)) (node (node (lf 14698127515) (lf 1117021363334217834) (lf 14698127515) (lf 14698127515)) (node (lf 1477229061658411016) (lf 8781397859094644441110) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 131407411994799) (lf 123156846313568)) (node (node (lf 88859811120682653817520134) (lf 1117015860944044118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965263) (lf 1044953872617635888) (lf 7583965263) (lf 7583965263)) (lf 2007261) (lf 1117021360918298730))) (node (node (node (lf 10000375941) (lf 1053958872580833364) (lf 10000375941) (lf 10000375941)) (node (lf 1369121227842846736) (lf 1103489671985922086) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 990912328639266970) (lf 3441003)) (node (node (lf 3288473609) (lf 1053942375477182518) (lf 3288473609) (lf 3288473609)) (node (lf 864796144030826654) (lf 8781442887394336833544) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805189808295) (lf 119859653435482)) (node (node (lf 1302679) (lf 8634058123372137234508) (lf 1302679) (lf 1302679)) (node (lf 8043708269824413548682) (lf 8191327228716233981974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507057856721) (lf 112163072213068)) (node (node (lf 3288670247) (lf 1117012562409193562) (lf 3288670247) (lf 3288670247)) (node (lf 1080978823360118928) (lf 8191291225207982391364) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260687) (lf 8633895973994342301736))) (node (node (node (lf 1122313) (lf 1117015864433901664) (lf 1122313) (lf 1122313)) (node (lf 132503030800529) (lf 1103500669115629636) (lf 132503030800529) (lf 132503030800529)) (lf 6510338135) (lf 3252619)) (node (node (lf 10403111059) (lf 116561118150740) (lf 10403111059) (lf 10403111059)) (node (lf 5704884293) (lf 7969930263337716285448) (lf 5704884293) (lf 5704884293)) (lf 1925227) (lf 119855827861590)) (node (node (lf 1843357) (lf 116554944135252) (lf 1843357) (lf 1843357)) (node (lf 112713566560397) (lf 127558248333406) (lf 112713566560397) (lf 112713566560397)) (lf 2023635) (lf 116558702231636)) (node (node (lf 1044928033423917192) (lf 1117019159478976612) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 186922681647172) (lf 1071984267951456326) (lf 186922681647172) (lf 186922681647172)) (lf 3178809) (lf 1008898681950879784))) (node (node (node (lf 112709673787525) (lf 1053947878135644214) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642841255) (lf 134705745428568) (lf 105015642841255) (lf 105015642841255)) (lf 15101321437) (lf 100066028216374)) (node (node (lf 12282224791) (lf 119859653148762) (lf 12282224791) (lf 12282224791)) (node (lf 113263053914246) (lf 127554490105894) (lf 113263053914246) (lf 113263053914246)) (lf 15906726061) (lf 105564391833640)) (node (node (lf 12013854883) (lf 8634112170965712289876) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 1044943976341749798) (lf 7449747535) (lf 7449747535)) (lf 7986798679) (lf 1035947771532460122)) (node (node (lf 130304007577771) (lf 1103496267042521096) (lf 130304007577771) (lf 130304007577771)) (lf 47834326425623) (lf 3375445) (lf 9150638995239772962856)))) (node (node (node (node (lf 1335443) (lf 136352328155256) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 1103489670912180246) (lf 11879702699) (lf 11879702699)) (lf 136354476007636) (lf 3514795)) (node (node (lf 1433739) (lf 1035927976699150390) (lf 1433739) (lf 1433739)) (node (lf 12752142490) (lf 972867688593031176) (lf 12752142490) (lf 12752142490)) (lf 1892455) (lf 105565331218486)) (node (node (lf 10537361557) (lf 8486457149184428113996) (lf 10537361557) (lf 10537361557)) (node (lf 99740291179273090748661770) (lf 1044939577221431318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080995317645164718) (lf 131952939335792)) (node (node (lf 127004935774371) (lf 1053968763756265558) (lf 127004935774371) (lf 127004935774371)) (node (lf 62128917192781) (lf 7674737351848366751806) (lf 62128917192781) (lf 62128917192781)) (lf 210014640652382) (lf 94569274982440))) (node (node (node (lf 13221666949) (lf 126455380754518) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 134705745018918) (lf 132503030849709) (lf 132503030849709)) (lf 14832853197) (lf 3309935)) (node (node (lf 1187981) (lf 8855473083357955145782) (lf 1187981) (lf 1187981)) (node (lf 5033746499) (lf 7305793433487435923464) (lf 5033746499) (lf 5033746499)) (lf 9076843046387410583718) (lf 128655746457706)) (node (node (lf 12819095707) (lf 9150593979034708475980) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478159274122) (lf 8191327230915257237530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1085498367919390896) (lf 123158188490848)) (node (node (lf 97318121824421) (lf 9150666044325327929434) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728595) (lf 1044953873959813188) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 981890283158061096))) (node (node (node (lf 756683911430455428) (lf 1053968768185483366) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497320592) (lf 1103496271203270726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1008928926708908190) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 1035944475413495892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747289283) (lf 1044953869933281288) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545429098538) (lf 1053962168632688730)) (node (node (lf 1581201) (lf 1117009263874195540) (lf 1581201) (lf 1581201)) (node (lf 121510062301325) (lf 1044931881713664038) (lf 121510062301325) (lf 121510062301325)) (lf 1728691) (lf 1035944472997576788)) (node (node (lf 1342097980609806346) (lf 9150639029324633423974) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121510330671253) (lf 1044953874765119568) (lf 121510330671253) (lf 121510330671253)) (lf 3211591) (lf 1116985074618384424))) (node (node (node (lf 95118293049477) (lf 8265060179407863906358) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505322647) (lf 7305541231908302716936) (lf 135802505322647) (lf 135802505322647)) (lf 15101305049) (lf 10470088790)) (node (node (lf 1237129) (lf 1117012567241195610) (lf 1237129) (lf 1237129)) (node (lf 1035941177349128326) (lf 972886381096009798) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 981877088213221416)) (node (node (lf 8338730055520019054755) (lf 9150639019429028773972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 8191327237512327004198) (lf 14027448523) (lf 14027448523)) (lf 16712130743) (lf 123155772112992)) (node (node (lf 130304007577741) (lf 1103512759717183496) (lf 130304007577741) (lf 130304007577741)) (lf 103367511432038939215052822) (lf 3490133) (lf 981884785868357686))))) (node (node (node (node (node (lf 1106053) (lf 1080963977670688822) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 1103496267310956556) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288983) (lf 3490135)) (node (node (lf 7526974222789667537028) (lf 954863182332723254) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220062870) (lf 7231799291609604079624) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7181475939) (lf 819747500218302504)) (node (node (lf 1777801) (lf 1117015865776078944) (lf 1777801) (lf 1777801)) (node (lf 5436399625) (lf 127558248202334) (lf 5436399625) (lf 5436399625)) (lf 110620845065368920025317422) (lf 1116985077034582056)) (node (node (lf 774711505958748292) (lf 1053962166686400598) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14966972619) (lf 7969885246033140170794) (lf 14966972619) (lf 14966972619)) (lf 136905775456473) (lf 126454307012708))) (node (node (node (lf 872488965) (lf 1035940076024807500) (lf 872488965) (lf 872488965)) (node (lf 12819226795) (lf 134701986906160) (lf 12819226795) (lf 12819226795)) (lf 1558295504352788506) (lf 3506533)) (node (node (lf 1433759) (lf 981884781036519478) (lf 1433759) (lf 1433759)) (node (lf 12953575607) (lf 7969741112153366380552) (lf 12953575607) (lf 12953575607)) (lf 13208400242012120989734) (lf 1035927978913873974)) (node (node (lf 990878240020267148) (lf 1008918473160179788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 120410282221763) (lf 7674737329858134196246) (lf 120410282221763) (lf 120410282221763)) (lf 202317723713584) (lf 100066027814966)) (node (node (lf 127005875364007) (lf 8486511200076538052698) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 8781623061066245931070) (lf 132506252353743) (lf 132506252353743)) (lf 3178761) (lf 1116987276863143976))) (node (node (node (lf 188423) (lf 119858310971482) (lf 188423) (lf 188423)) (node (lf 97318390276241) (lf 1103496269726875696) (lf 97318390276241) (lf 97318390276241)) (lf 14832804045) (lf 3482023)) (node (node (lf 14026940553) (lf 112163071639628) (lf 14026940553) (lf 14026940553)) (node (lf 13624729795) (lf 8781532959386884407304) (lf 13624729795) (lf 13624729795)) (lf 136904835915945) (lf 112159246549068)) (node (node (lf 1302685) (lf 8634112166567665778764) (lf 1302685) (lf 1302685)) (node (lf 44535388872717) (lf 936857585150722118) (lf 44535388872717) (lf 44535388872717)) (lf 811091) (lf 136352328024184)) (node (node (lf 128104447402121) (lf 8634112177562782056544) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916739) (lf 1044949476047454278) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 1080969474960392232))) (node (node (node (lf 1155211) (lf 918839889314283574) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1103496271471706186) (lf 1466531) (lf 1466531)) (lf 1843297) (lf 3416479)) (node (node (lf 14295408773) (lf 123158187999318) (lf 14295408773) (lf 14295408773)) (node (lf 116561454579844) (lf 1044949472155140108) (lf 116561454579844) (lf 116561454579844)) (lf 1071986469458690250) (lf 1053965467167572064)) (node (node (lf 1335331) (lf 1008922871475208276) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132620) (lf 7305793449980110340134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 991351) (lf 10469802070)) (node (node (lf 15772000427) (lf 1103464381204840456) (lf 15772000427) (lf 15772000427)) (node (lf 9003002018649834291348) (lf 1044957173836922968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244363) (lf 1035920280117870632)))) (node (node (node (node (lf 1597573) (lf 12886310998) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 134701315686438) (lf 4228259887) (lf 4228259887)) (lf 66526963769429) (lf 3473755)) (node (node (lf 81605370723245044590002182) (lf 8486457137089800208438) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 991273) (lf 8191029983444245594120) (lf 991273) (lf 991273)) (lf 15504007331) (lf 92368037134376)) (node (node (lf 10671595675) (lf 1053968769527660646) (lf 10671595675) (lf 10671595675)) (node (lf 5973254153) (lf 7969741119849947774998) (lf 5973254153) (lf 5973254153)) (lf 132507192058063) (lf 116559776546900)) (node (node (lf 1368103) (lf 1035951066443415638) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 7969876242132420296752) (lf 16040845519) (lf 16040845519)) (lf 1121531563521933528) (lf 1053968767111741542))) (node (node (node (lf 10000343173) (lf 1008922876307046484) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 134704671260760) (lf 16040583343) (lf 16040583343)) (lf 999920078253867210) (lf 3457383)) (node (node (lf 1140957193) (lf 8855446061760190873654) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372703) (lf 7305703361494888349704) (lf 106115691372703) (lf 106115691372703)) (lf 128108608413863) (lf 116561118552148)) (node (node (lf 6375596055) (lf 1117004865827684428) (lf 6375596055) (lf 6375596055)) (node (lf 129206509461699) (lf 7969930271034297679894) (lf 129206509461699) (lf 129206509461699)) (lf 132507192074449) (lf 1053942378832674870)) (node (node (lf 8486322024707362447494) (lf 1035947767908565082) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 132506252353681) (lf 1044943978355015748) (lf 132506252353681) (lf 132506252353681)) (lf 3178765) (lf 8264961092519480180776))) (node (node (node (lf 1237127) (lf 123156845854816) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 1103490773510832196) (lf 132503030833297) (lf 132503030833297)) (lf 1826911) (lf 3424627)) (node (node (lf 1812127763) (lf 1035940077366984780) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 1044943974328483848) (lf 15235375299) (lf 15235375299)) (lf 131957033582760) (lf 1035944471588290644)) (node (node (lf 15101075615) (lf 9150666036628746534988) (lf 15101075615) (lf 15101075615)) (node (lf 114912724082829) (lf 127557308809296) (lf 114912724082829) (lf 114912724082829)) (lf 2007251) (lf 1053954473460580428)) (node (node (lf 128104984289417) (lf 9150666047623862812768) (lf 128104984289417) (lf 128104984289417)) (node (lf 981901281160872082) (lf 8781623065464292442182) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178801) (lf 8265096200508301541416))) (node (node (node (lf 1155085) (lf 1008911881861857334) (lf 1155085) (lf 1155085)) (node (lf 4228309015) (lf 134705745363024) (lf 4228309015) (lf 4228309015)) (lf 1585320401457315920) (lf 3441023)) (node (node (lf 10256632915856606773254) (lf 131954281152598) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5839052867) (lf 891795199524126742) (lf 5839052867) (lf 5839052867)) (lf 1071985919098699946) (lf 1117019160485757030)) (node (node (lf 12013838499) (lf 9150593983432754987092) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 7674737338654227218470) (lf 5436465227) (lf 5436465227)) (lf 974951) (lf 136349911810134)) (node (node (lf 8633859947400709554314) (lf 1103489669972656136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 52232775720983) (lf 3440973) (lf 8634112146776456478760)))) (node (node (node (node (lf 1204363) (lf 126456723505254) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 134704134258768) (lf 4228243495) (lf 4228243495)) (lf 15101272277) (lf 3408225)) (node (node (lf 1433745) (lf 981884780365398070) (lf 1433745) (lf 1433745)) (node (lf 12819194011) (lf 792723703497883656) (lf 12819194011) (lf 12819194011)) (lf 23891583074) (lf 1035920282600914984)) (node (node (lf 14698143899) (lf 1117024661869101168) (lf 14698143899) (lf 14698143899)) (node (lf 1663051) (lf 7305766419586253045782) (lf 1663051) (lf 1663051)) (lf 1080995317913796814) (lf 11544002660)) (node (node (lf 88859811120685952419553286) (lf 126450683117654) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223437) (lf 1044957171152568368) (lf 6510223437) (lf 6510223437)) (lf 1941725) (lf 1117024659453182064))) (node (node (node (lf 11074117765) (lf 1117009267364134996) (lf 11074117765) (lf 11074117765)) (node (lf 1369155862660497448) (lf 1103490771497566246) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 999919527894007962) (lf 3457387)) (node (node (lf 5435957257) (lf 1080963973644058678) (lf 5435957257) (lf 5435957257)) (node (lf 12953575601) (lf 7305766411889671651336) (lf 12953575601) (lf 12953575601)) (lf 9076870068535266394310) (lf 123158188318816)) (node (node (lf 1564831) (lf 8855419052257054507084) (lf 1564831) (lf 1564831)) (node (lf 8634004080183119200394) (lf 8781623039076013375510) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506789224625) (lf 116561118724180)) (node (node (lf 26940786663433) (lf 8634112174264247173210) (lf 26940786663433) (lf 26940786663433)) (node (lf 8855446076609906966672) (lf 1044949475913236548) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326223) (lf 918839888374759464))) (node (node (node (lf 9740061023700435124228) (lf 126455380754532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132504104607889) (lf 1103503967650562116) (lf 132504104607889) (lf 132504104607889)) (lf 6376087639) (lf 3375481)) (node (node (lf 14161207443) (lf 981901279884951636) (lf 14161207443) (lf 14161207443)) (node (lf 6778626117) (lf 8191291192222633558024) (lf 6778626117) (lf 6778626117)) (lf 61030076801099) (lf 123154362794070)) (node (node (lf 12953297041) (lf 1035944469373567060) (lf 12953297041) (lf 12953297041)) (node (lf 121509793849485) (lf 130857454305390) (lf 121509793849485) (lf 121509793849485)) (lf 2023603) (lf 981901277469032532)) (node (node (lf 1044931881915957384) (lf 1080992560946430052) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 186922882998340) (lf 8191291228506517274698) (lf 186922882998340) (lf 186922882998340)) (lf 3211577) (lf 92365688324136))) (node (node (node (lf 95118293082253) (lf 1080969475899916342) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642841239) (lf 1103512765085892696) (lf 105015642841239) (lf 105015642841239)) (lf 123710025179345) (lf 12886179975)) (node (node (lf 819742003734659206) (lf 1035947773948379226) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1035941177349128326) (lf 891820488291565636) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177933) (lf 918826693429919784)) (node (node (lf 15235080355) (lf 8855473099850629562452) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 7969930279830390702118) (lf 5302214727) (lf 5302214727)) (lf 7986798647) (lf 1053962170041974874)) (node (node (lf 95119232770189) (lf 1103500665089097736) (lf 95119232770189) (lf 95119232770189)) (lf 52232641372183) (lf 3391829) (lf 105565331488822)))) (node (node (node (node (lf 1597587) (lf 954875282731991116) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 1103490770423824406) (lf 11879702695) (lf 11879702695)) (lf 1794139) (lf 3375461)) (node (node (lf 1695883) (lf 1053942375477067830) (lf 1695883) (lf 1695883)) (node (lf 12752076954) (lf 999889286357303304) (lf 12752076954) (lf 12752076954)) (lf 61029808136231) (lf 954863185621057590)) (node (node (lf 10537361549) (lf 8634031101774372962380) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 8781505945485701529622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1076488969238724782) (lf 136350985846904)) (node (node (lf 100617059377319) (lf 1080990361923141718) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096337) (lf 7969885257028256448574) (lf 7584096337) (lf 7584096337)) (lf 210014640652350) (lf 981879288041783336))) (node (node (node (lf 13221798021) (lf 128654404042838) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783081) (lf 1103489672254357546) (lf 106114751783081) (lf 106114751783081)) (lf 14832853149) (lf 3375473)) (node (node (lf 11879456909) (lf 8855491097756464660534) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 7674728314962298044424) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266164902) (lf 128655746490474)) (node (node (lf 14966579355) (lf 1035940071327170636) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 792724804888559654) (lf 1679437) (lf 1679437)) (lf 1085498367650955440) (lf 12886179940)) (node (node (lf 92919941079177) (lf 1035951066443448416) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 8781623064364780814404) (lf 5839167571) (lf 5839167571)) (lf 3293463) (lf 1008911880922333224))) (node (node (node (lf 106507) (lf 1080990365949755494) (lf 106507) (lf 106507)) (node (lf 8855301943827497287824) (lf 1103500669249847366) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 123160269373598) (lf 3473785)) (node (node (lf 10537312403) (lf 1053958873923010644) (lf 10537312403) (lf 10537312403)) (node (lf 117111747289221) (lf 8781623031379431981064) (lf 117111747289221) (lf 117111747289221)) (lf 1630363545428901930) (lf 1117012563415990362)) (node (node (lf 1843345) (lf 981901273710936148) (lf 1843345) (lf 1843345)) (node (lf 121509793800333) (lf 7305766428382346068006) (lf 121509793800333) (lf 121509793800333)) (lf 1108019663920054450) (lf 1053958871507091540)) (node (node (lf 10994736874783047434250) (lf 9150666050922397696102) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406084) (lf 8781623070961850581072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408201) (lf 1008898682219397160))) (node (node (node (lf 112710479093893) (lf 918834386253217846) (lf 112710479093893) (lf 112710479093893)) (node (lf 855784546461073558) (lf 7674476113383164837896) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305041) (lf 123155772432480)) (node (node (lf 1777815) (lf 123158188032096) (lf 1777815) (lf 1777815)) (node (lf 5436399685) (lf 972891878654148688) (lf 5436399685) (lf 5436399685)) (lf 62129856929895) (lf 1008898685977493544)) (node (node (lf 95119098552483) (lf 9150666041026793046100) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027448519) (lf 1044953871946547238) (lf 14027448519) (lf 14027448519)) (lf 16577781943) (lf 1035951070067343456)) (node (node (lf 130303739076749) (lf 134700107661324) (lf 130303739076749) (lf 130303739076749)) (lf 1777753) (lf 3359063) (lf 1008906383632629814))))))
set_option maxRecDepth 524288 in
private def p23661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x333e23d8164999b14dc1dc4ccb888e1662664c2b504c20a82663c4f9040d331615580ac986b051461a4cc38a3a146c660c48b09d932fe28580ac997b034407b4cbb86fe0bea65cc03100b909f61c78c3a84ef09f413b855e986b08bc61a4cb787160bea65ac4f109d932ce29084ce9963111c1f04caf86fe0eca650c2bf05e9322601082e4987f15842cc4c3b845e14722e7cc3b03150bde1c682f68b9b173c2e6466b845e0ad2333c6070a91198e05d805c8cbb03041ad80888ca70afc173464f89ea0812161c2c50586157a326c1ff0b3116e602b85b91919192e30d84688c8f032c1d945cf8b8a173a143c0fd04ff09fc2ab82868c7b0c1c5bc45ad801e3222038c05f00e103be02f80ee863b014c326431b80be16b2179c311187d015e0228056821b0184086419180920642032c0650639012e02582f2832b01240ca41938092064a0cbc049032d077e032831a80c7018c0ef431f80ca0c7a316c65d0c9d188e32e862c8c071974301461d8cba188a2f6c6670bd916a633185a88c37187430d46118c3a1842303c61d0c0d17f630e85fc8be718742f945e38c3a178a31bc6470c6d18be323862e8be3191c2f845e18c8e1782312c6470c4918ee335864a8c6319ac31846298cd618a2309c6130c79176631d85d88a93194c2a446518ca21522325c64b0a91173e02485ce991b033c0238c8c8bcb0dfc2f24c5380a23282618c06b18a530662b08c309827014c60940c7818e3062614c0cb18510cd60368334811b019c046408980ce02220d4c05103510cde0368336867701b419d41b180a206c20d6c051035906ae02881aa835f01440d741ef80d607ba1f0c56307c103de02780f6810f019c043408580ce0212045c06701150f9e2b183e687c7158c1f143df8ac60f7a1f2c56307c9162e2b0858a8b1f15842c74c0380d2300a08dc06902350be602982f885f7014c17d45898af6162261cc2c718712ff60288bfc995b12440114ca389f60d82644c02103150bf624083b8836f014c17e4001836e000241cc0cb076917ae22a88388bb7176c2f54c85803e002c1734987818a0176026805c8fe7034c01141c9806207223f8c13501591996114851e8c9b03341bf80ac80e3321403845e580a2328a2eec9a908aa261a2e7c2130b9d174e2ee85c78cca17922dfc06b043a02b219cc06d067116de12780ac867b01b419e45b38fe214143f945ad804e01c2047c5b7011d16a62d9808e800b199c3268548800302d400040038b52174a000c0450002184c2e38191000a000c6444001808a16b42df800099570624654c16d04093216642808e994f088c29c45b18b5216c2652c3c308a2108a322c0510c89077603181dc994712bc17d4ca1843e06a2322c21f0c89327e1dd846a993b108c336860b8cce182a32dc65d0cb5326e303861d0ce517de33385f699330ea429e4c978a06275a64ac57108aa1682334c66b0cd231da649c84d08ae210a32ac3830159172633185c88b8b19542e245a98caa16a2648cc050c3d172e33285ca990b16cc33185ae81df011c01380af1909000602b800101dd308e0188c228b6b033c2da45bd80da0df405645b5811e16d42de80ee990b015c0478c850b4d323e09b80ac991b04ac07745c38cc6170a2e0c6650b81322e2298990991303bc02b85b98b72198c2d34c878ade313a61bc06d186d18ce336818d8cce18ca0c2c185001a06322e7c169032108d611a808f0b9e321633185b299070144115864582d606a22d2c5a50c8932062b3859f180f301c2c24c178066305a63fc38b09053136209839f189905de0ba81770abd31f620c858c98f7158c2cc4c798ad2161263bc5670b4111be1cf846e98eb132412c4c738aea0bc41fc4c718afa16322c4c5610b1131be2b3858498db15cc2d04c6b8156118a634c5f70cce185a633c3bf07a5319621e85989793140c1788bc88b1b15842c6464f8c9e15222fcc65d0bf1318e2b084c30af6162a630c5f50c1319ac3044c5f8c1219ac32b45898986162262ec5490c1a19743274c5b87f231662fa85ff8cd617fa62bc29d053e099c0f74c5584ae090c0564c53844a07ba628c4f3087a0cac1b04c4f8b3a1494334866b0c7d31362c28c4b88d20eee32d865d0c310ec61d88099077531262018c47877e0f42622c16f02da0a82621c29d054201ac0b6822703dd30761638c1c988301b41c282c7067930fe1828ace85eb014c17a45bd8c7616f261ec09f014a008a61dc16f02e2157a61cc053070a0bd261bc387067930d61c780ac9867110c1b34c318af6163a236c45308d930be221836a985b024c0508164985713ec2cc45918ac21642614c47b184f0e041dc4c2589a6133c2bd858c8393013406281c900b9308e02681cd00b93086064825c983f088c28e4c1d80da0e1419a4c1b88fe1662239c4730b31305603682c11829117e1bf82f780a60afc17b445b88be02a422d4c1986fe0ee260bc04d018e017260ac34b06fa0cd2609c37f05e9304627d854f181f112c2cc4c0d8cb2188633386209817110c2cc4c098aba15540d18284980f195c602c66b0cd1300e06d811a980330044b6840513253006204840f12b52ffe1e383c900452ff60b9822503612fee2288bf9878610825fbc407072e2fb25fac40b0826239a5f9c40b082622625f8c7af08121eb25f7c399073e24f25f6c2f10625) (q (ReplayFast.packedGroup 6 0x181257bcac3060e2eb2302c605020a1a52541c485092918163028015000e0b9c5414a85877e31cc62c8d589507014c5418307061a2bda541c053009a2a1417f8a82968b0e7c35546ed802a001c17346958d2a1814029804d168a2b6c353c30717951a563028b450b1a15f434a83110d1d1a56351830516551a3e029804f009a2b6c54783f115991816302805300a2013c0268b450d1e2b6c5478aa9159a09c41f88c710d451a3e302858d0c0a2d1405280930af615f42c88b5b0d1e13241dc86ed1ac61a9a347c68f0d0e1a541788b2a96b702940498051037206ec5bc8ccd16b52d1605280a108c51b3e05280930766319434fc0a501260ee427b83b28d272f4424f8bea8c0b1b3c34f80a50142014c028804d08c61bb4264860516f22aa45b9853716b606ec34946058d3e1b3c05080a508c61bb4264849d07fe2d146e58537083218125a2c053009a2b5c5e281b90d251bb624e80a50146024c0298051077214745bc8bc5093e2f8a367c69f014a02840498053009a0054003841908c61b3c1dc8ad7178a0b9c1818bb48d9f005400380130992130c36786ed05ce0b640c48b449ac701440278dfc8db3358c30a469f88320ffc55a8dcd0db21a7c35346d9814202942318b2b08320ffc2c585650af61b6417886e30d9e11a430b85f71ab11b6605080a508c6014436b86d908d21854602859d093e2e0a595c05300a2013c595827116e52d9e2d0864b8c9619ca55ac57d0b151a7e35286a31bfe1a7a349c2f10d1d1a3616c8b668c0b005400382e7009a181436786ed0d2a0b640da81b9155918160268605093e0bc434781b503722ad2302ce010d1e1a3434983bf05b231cc18985e10c093806029804d036a06e45574d0f9bc2343a333c5750cce31ca6ffc3bf18e611a42ff86149bfb2de41388b309b9702940498dca9bf710a419a4df98312081a6fbc00d0351139627184e5096d37d62ac855d02f937ce130829c9be311241ef46138132025c28f45e982ee06a2283c0650a0e184c2f44def817a047c0424ded859e157a6f5c09301220b0401e802281af035c07b4de985b2361a6f3c2d70929379609b8d7e9bc7114c6f185470a8a136c319859c9bc7114c6b58dd49bc310346efc2d91a4d377619583689bb7121424a83490be6189a6ecc5011baf121c69884da9bab114c2104dd389f6020c1024dd1882e34aa660c06d00d6330258fc61d0c852c5658f826d162936de04f809d00da01ac2a9857b1b6d373e1cc85249b9b15ec2c54b63963609c45b14dcb8a5e0ee26e4c39708d1371e1cb82d51769371620d858c9b63110c6d84dc3980a167a6dac06d00ce006c00484f31b69370616d84949b7f15246dec5fd07a136ee2fe85489b73112c1b34db789da13bc278851c9b6313dc6d84db585ce0da26d9c06700d609346d24db180da019c1d483669b5f0c642104dad87820f4a6d4c06d00d210ec6d44dab863213826d4c3c50869369e01380569b4b13e41024da38c4a1252661ccc309d5368624384969b3f0ee41b34d9d88a6108a6cdc017013603da6ccc62d0cdd365e11281730355365610f816b037a06aa2e9c039011105ee0bc817b0abd0c7e5fd840908a2182c679404b86ee0af402585d3063d364e2b7859e9b2303246474d8f88860d4c2cc4d8d827202b26c5c38d05f52d7629b837f07692ace6c58ab303722d726c5c1b503762aaa334c6690cad36265f48b7f093e2f326c3c48709311b1e16a82d90d8d36162938d838b4a197a6c0c4b3036135fe0358227015935f60b481dc9af700fc0114d79891a15fc2af4d77849613ec6bac07b040935ce05580990356003402e4d718276035407b4d35870a34d26b7c4dd1adb0a940ed829a9ad71844339860f0c6e140426d85430b390a5614a8cc89ad30a9c130829a9acf11541528c950ce6186c6b2c40708d5358e602859c9ac3106c2c84d5f805e01726aec503189d2c3e1378b0e9ab7121424b4d59877e10041e94d57890a140c24b84a31aab18a430f4d538cda35462428621092d353e2008d4d88aa32546a5c46b1a93186c3394d47992a0f4c2fc866e99ff112467f4d4588820f7a6a1c5010b3d35061528c949a7f089c15a4d3d878a0f7a69dc4151a5534e627885989a6f0e3c28e4d35858e06da699c5550b1934c624a861d0c690bae01e82e485c30b8400782ea9a5f0d3c1d84d2d88a611aa695c43b078a0f82694c65918dd349e2fb8621092a151c1e84d258bee0f42691c3c507c9348627e859c9a3f079c1504d1d87fe120a68dc5fd1a3319842c244df8a02137a68bc5510b31345621e832b085d344e21f8d0c9a2317dc22a8d0f8c2e11a2686c1150861342e22984249a13103c6374d078cb21612074c0e907c9341620783d105a60dac1c984709a070f1421745b7847a16da680c54f0b3133fe07283e099fb079c2744cfb83ce0a6a2f8c5f10c1d33e6126853c99ef196c31a4cf5848a0ae2679c61708d533c624384e099df13d42cc4ced8782109a0c1c00b030533ae21e843499d318bc3284ce78072021a617c339067a0b046174ccf8196333a672c48b09cd338e016808699c313ec1b44cd7818a00cc66b4cad892632b266fc44718f53376224859885970b2c164855e99b70dfc0db4cd98c5a18342104cd7839e017266ac38d036d0496092859899a713cc27647f1809e1fc2668c0ab0765) (ReplayFast.packedGroup 6 0x3a046374693880a1daa1bdc7770d260dec3c2877d0f061dc426f8567090e0f04730437b86f639ec2078de319ed3a4631a8e8b8bf20f4a67bccf70ee539ee6f1877a8eef1d7c3c0877718be1e5272ec4e10c6a196c6374bd3854a042c14e43519cea0c5c72e8e9307120df40158e7506a12bee0c689618c8214923acc45717a51d5e2b785030b390d462b085990886076c18b83510d263a2c1bd8de31cf61dca1bdc37b0f151a4e3ab875886f7121c27086391d221de21a8c5610b320d4422181e303c231041bd8dcd156a06c43c08afb12f625844ba8453073e1a4c5bc4afb95f604142c8437b8ac21664221835106f615ec3c0875f15f604142c64afb95f61ddc3c48453073e0b645da437b8ac2166422187811882133c12282b9054a3a6c1bd897a9d37353c3b54e959d2a25ea74bc0cd04bd3a4e0158e751d263a5a74cc57b096d3a5e18b8e5d8e86397439b4afb93ae25ec57d89b897a70bc45e94e958a0625d23e3c7c7051221da749c33d002a3a4c125814b0b7d3a4e19e801505720aac0ae8d7e9d1739ec3be47578eae378c3b049778a0214144bb4e75805612a473a8e8b08863a32748c6111d1f0f046ea4c5f878237542078c5e9d1b02a404c81649d170e241d28e8a9c13159c70485849d1714f41248c3f0952397a630c3c119da31841e84e8988ae263a742c505180d3a0616c8d270cb1317e2b38c5e9cfb00fc1734e75805612a473e8e7503e630bc19e80150492093c6f28df30e86076c18b873d1d02121c27086390e761ce43088bfa9d031f0414488709ceb078c015833d001e39f474081f703123a1419e82c1002a0dac1d68e749d0b0d347424e878aae0a72742c53d0a8213143324e83839a1502740c02b067a39f400a820900f60d5c73a4e7f8782159c2438c5d1ba939d62cc8de51ce939f6015833d003e39ca62fcc5f0b0939ee24384e10c6a39de30e8de895f7114c16c8afa985f0ea461744a983c201b41268e71067a005400f82cd059e0b047398e771cf216541a6853d0a82283c149855f0952199273cc59906d615441d68cc5053939de1268e7100da01ec1ab80ad0b320aac73ac551053939ce099811a9ce30e94608c3890a7900ae608802a9c13382432c4c11887a045460884309caf398472b4e6f85e21282736c45508d539ae30183f89ccf0b64624402b8056399a734c0ed07f5399e21e8e659a0210c2731c501190119de243800480870a1415a402b80560c8c193806d02c219dc0f18119087a010a730c62d0c69387e2818d928087387c01183ab00f6010a72fc747051e1bd23e2c915051e1f1272ec7450e7e0b646ec4e098bee06341e8854709c12f26203895494370a2c3964a11851621c2507c24d05712566145889086f725d41bd895893ff0a2c397437b873e2f2210bc13302c900ae704843d06460c9c0368119052e078c2cc802b1c3e008c065804386d600fc064820880570cfc00380eb1cba0d2c0298051009a010c4ff8a1b1422284c5078a1513ca04c4015821706f602bc0384e5d8d9a0daa704c07b1c11387e0f081170159382614b81f302660ae40b24cf798de121c67b84e08a0f0de42834df98b2637e2703c56f1c11376e16b8dda800308340004dfd872637f2047c4f51c3d0126024808e9c0b38147034de38a02378a6eec43d1bb92d760668b5c9b2308846c84e55887e3952722c43b1c8931662258c589b6b110c6da4d81845a3602667c1450cd5198e09c8cce863702bc18d402d805a198a726ce4d1cb60222686c339066e0b346864e5b801a003c72cc1ef01560cda72bc48909c1395608a84329ca7165c728c1151c9f10c42ae82a09c9b025c04c81ef00420cda725c38f1c9308a40564e47882e120a722c1151c55390e13082809c83121c31a861d092d38fe20a858c9c7b14042934e3b890a379a71cc4c71b992dee2438de696eb087c0d74b6d803a002c0c4445f86220c3c1848b7b16da117c5ba4e3782d606b271ac27f0d5938ce2ad84bc8c8b157414241bd837a1912718c0c1011511861c7814508c138be16d8d869c0711041f04dfd860e3842179cdfd15b20bcc56e4dfd9c0637f24a3c2d7128d338e58f8526817702ec6714e2d8e1a1c5c16d870e830f05b40c34e2b878a10c2714c55f0586389e2478022980f159c603859c9c4b0afc6094e2389563352618c1731861388627984910652139a28cc16b0361145e28b80ab0a31387e0f38202964700e404246c996461b2c20486c89647103c20286d6950f013c5438303060e2c8a70ec44707c9386e17f8ad69c33047c0434e1787820f4270ac61708e134961e08d2486a70054003835305c9384e2b1841c9c232ebc1868bc69c1f014c53142e3802a001c21e83d905c5383621e83669c17014c0038013031228aa567c4fb010902c6029804d159e2b1417f8ad8811f017c10680b1011d2a1e027804d150e0bfc5454e098a06128225fc4bf0625381e5d7830f1799381618183091779380e184830717b9380656783011589171627c8598832717140c946cd802a001c2b182e68d8f04546f946c58d8e1b1416b86cc9bff0c1c5984dfd978e0c445e64dcb862a12fe2f18660897712fc2a984ba9ac70d7c2cc4ccd8ace1672632c32b09cd316627d808306d52d16052801516892dce15e81de96b7303c08d4b4589ee13c419b4695968a1a92302c6950832))) (q (ReplayFast.packedGroup 6 0x33b4391897d187e10a414f82a104ce09846ba8ea91d260ad26bac09501520cdc00780871ae917e62fc88e292fb0d5c676897d0e463a4c39b497d92fa0d5c67687231d261d0a4bec35719da1c8c74987470e6a1cfc24382db12fa101439c4ead851e1efa754c097015608f419b8205001e021a749c24d0eb6080c1028337006e00840438097018233e42a08e930a3d3046060808693ff0b6c4bec495181a31ba4bac5fd07ad25666938d28923f0a3c3db475b86fa30423a4c3cd023210c2391c1db06ae33b418b875b0e461d2461f843918c6256448f896b1bb625d24acccf10c6a1d743e6c61d1ab51d261ab87230eb63aa4126874912fa3acc4ac474983b633b418b848719e218d43a4878f8c3a379a391c75b1d5209340ed835719da0c5c4ff8c3f087210a43b58c630e463ab426487cd0f021e3c6edc3971bb51f3644182890f991c8e67886350c6e18743388e2f0e461d342b985051d5d27fe3ad8ea9049a076c1ab8ced062e3ad43ca8eb313fd3ad667886350c3a38bc3a98eb30eef0a2c391475b99da1e24676875b03b633b418b8eb518c61e1c3bb83bf0ecd3ad6754824d19da1e3450d8eb3854e0ae2757ceaf0b3d3ac62828d931d5f0a9415c4ead8a8214ec1be86649d5333b475487369d57130c74c4ea983b633b418b87431d4f1cfc39c8571090e33c41df8e609d4b09242a04ea3938a10044cd4e9b84c235e2163c2c7070a0cda676c43f18c304547324357887a00ac728816f805605bc7278c6106ae0814103823d04922db46768cc9015204f419e8c450641332608d8cc899db0a6c14f826719da0622630c02b02de393c18b8e9b0752120c2cc83ff0aa20a8408587370e7e1cec16c8c6098bb31747474d179a2e0a82750c5670ade275274dcc3f005605bc72787370e7a0c5c3a38c5f0e75393e1268203040a39c41ab864d067a154400f82a1069f0a6c09e811a82df01b40158323087a393c08b8e9b069e30b40b74d75840a081c124818882df01b40158323087a393c08b8119064e05ba1a7c3a90b3215442a5829b069e013c02880a300850d3e2db8ea31ae905be2db8d751d42080c102816f069e0a6c751c22f0a793a862db80231d3b02041024e9b887a0c8c0368599049a35dc2a7855104060814218829b069e020408b82a919f21504056851f00263a4e26281889aeb16dc6ba80ac9d17111c1a5837d07be0f1c1e2833c9cf30df41dc4e758a7a092426847598a0a1d6272ec28f0f69382622b84209a1302a415a43bb88d60eec2c247f380da0f7c1f082c10fe533de22a898299db002c007811b01520cf24dac2c10d2503a622382df01d1259614588b692bf18d4373c61d1b0d1a4e20c83de8cb7104c205899089c31b0c145869a89bf0a3c3de43519cae240a190c00f031100ae1a8802b03b60c5c190869309c2137c4708e9d11b517e6145886889bf138434981e103b60c5c37385f909be0c5c4da4639851621b2270c4e10d2607840ed831702b6196c0ed895f0c72378c26f8e9312cd18e60ed897112da33c431c861117f6256a4afc9631d3a257a32dc15b01060c5c32d85f919e2137c72b89c28cb7259426f8635031a196c3208e9b1a1226924b2c9b31cba26aa270c693089613844b28c3f11c525962258317187e056c4bf89651bc625ba4daccf112151b9e47d8e9d11e9138634981e103b6112c61f83170dce17e4270848709be276a373c44b187e0c5c4da8e9d13791a4e0a988df0d26054c04183170dce395c0aa89028dcf054c47c46dd802a39d2349c44b0d261b7461f897c8dbb112c36e8c3f12291b761e0844b062e30fc0ad86dc8d27112c61f89ba864300ac1a881e103b60c5c19086d10d261b9c67688db03b6121c27086350c7218743088cf711b20ea462c82d3092933de5fd88d499db1b4404183170bf2395c678815511fd1b9e368844b187e238c18b85f919e2112c61f83170dce05544e246e788a63a3c3058617081a11aa349c1e10da239e434988d70896076c18b86e70752316424182d307fe3822373c1db062e23cc47a840f090e138431a8e8b0dbf0efc47246d19cf2093467b8e71002a0cf2349c44b187e1b7c67b88fc864300ac1a881e11cf21a4c19086d119ee237a190ce790106112c18b83c10dce30bc1d4832118b2120c16983ff07a20b9c2fa803d0c12049c0858cec8dcf020c18b8e9f1cae1b9c67b89029d3f0f042258c3f062e1b764e684531baa182c30b846b08022682349c6dd0d253a7626f8e939d3618c431f45f9878201b431a85f907aa0b4c62c837d067a00547494e9b8a02376429282d307263162749c0cb1d23051c0564e5d890e103c72e4e7b834612ea73cc44b00da0e2419e8015058231641d680ad0b32043c2a88137053939d6052833c9a0b112c32c86610bee186c6824e578782112c747860d0c1617e430b8d049c831844339859c99ef020c225806d049a33e4738834b075a39e408780ac94f3110c61f4777891215bc72b47718bfa189a349c8f9049a0ae40ae8e711bc9146e2818c8082770a0c06ac13b01aa046a1bdc0cb07710d461a88e7503c200ac18b851b03b60dec22185990d261dc43bb875b1c82137a3bbc777082233dc1e08e9109bd1dde3bd850114f2115c3b747718f2e1d840ed878b0ef2159c24383c11cc213823b5c2a71be5146e1c4851a8d271d7c3ca87890d26) (q (ReplayFast.packedGroup 6 0x121c2a48ec9104617cc1e089af100621442b98c5c8be721146ed88488a9320444d7881686a30d5c01584f9062e17cc18b8357005613e427b833907120cec01080ab03de02a42c983510e9a35a42a48ed51cfe1ffa3a6c02103de0b3c1668c4117723a6c15a829b0aae137e25b84c1098a06a21a8c84710b500ae1ab83510056137c3a6882714f11d361ab83511c9a00ac2b084df0b3205bc2228339071233e43a1435186ae137c01585610e9a1c6c607833906fa310418b8339067602641c4897d0eb6003c16782c104a60d423a6c35709be00ac2b08c41062e16640b78339067602641be83890eb6003c16782c104920d46755805d06a21d3416c88cb08ae322a465caf717691d364e0894108a6371a1a8c9b1135224d46ed89b68057137c1a8802b0e9a209e0ad871a8057137c1a883570056393419c838919f21d360aa874286a3137c1ab8351062e17ce425874d0be627323a6cc5f10a517ce62f886286a30d5c26f85f31c5e09341a845f386720df41c48cf90be50d461ab831709be1d0c04188f906a23a7a2f9c31711f2240c62f891489bf137c1ab8c41062e232c2f98a7913fe056c19c833b015602a41c48021003e0b3c75581ef02360a842ab858d07fe209c24384970c3e18c43a68ed107821c4a413c773135e1e1a2f9c5610be6303c413834d187d209e18b8717104e14e463083891d7d209e2438ebb092e187c76787128be7310418b833906760df41c482cf05823aac38a848710460b6c24a861f0c4e18c42f9817906920e5c4284823904626bc413471592661c5442b89af878212242b78e6102f1232e26f856106ae0c5c2cc816f06720cec05580a906fa0e2400f8cf91196111466481db1d4d05be225816e9197310418b833906760df41c482cf058233e475589af090e232c16d84950c3e189c31885f302f20d241cb89009197232472b8e8f119526be499871511fe3a3c307863702f2242238ac9a50e2a26ba499c933127624fc229856f1cee19b43d049ff82b630ba26fc35709be39344ff8d1c9c9b0df47664d1d9a3a0554617870a9a3b0ce419d80ab0152008400f81ef1a3a20740ad871e9a3b347472f815b1c99397e76983ff090611146644d1d9022056c38949ff89be0d5c015833906fa0e243ad824919f227fc47e83c1121a234c3a38ed1088a34724ffc9ff1da60ffc24184451cbd3b4e1e08c6f0cb217dc1e949ff93fe0ffc24184450e7500ae1d4802b02de316404182c11cfa081a5dcc317177223f44838e8f08a6184433987a112252ee618b8bb9102539de24483c100092ee662f88108f4314142b7859c8e2b141416a83971771137e1ab831709be39dc38a885b0a9321341e08ec7090e183c308863719e2076c6b488090ae6152238ac317108e3b4c73f87a10e2a112c2cc854b1bda1ffe14587fe8f430ce43ad82530f413b4e4228ed30e26112c2cc854b1bda3b5614587fc9da7103c63786591046213e16d8d26908f211c62f884e9aeb0a9c686c1a31ae90f4668685fb07a139de26f8357062e204440e8c5f1025137e1ab84df049a1d6c71783388da3374c0f086d09c5f05bc0158dd289bf0d5c71784df120e0d5c18b890d11fa3a3c72bce770c19137e26f816f0056374c1248eac89bf0d5c18b816f0056020c6e98e570492137a717c3171da6241c48688fd1d1e183430e8e2f11a53b4e76a88f3078223fc76988ca9dab103c62f89ff91ea121c4ff88c89da71044768c2db07a217ec3128e2e9d9f18247474ecd87520ce253cc97d14f20ce2765c10b053d1e8614787a0985f01b42218c2f0b3202ac0548e710aa20adc62b829b023600740f74ec7909a3a3c42a4eaf817a0212617c33d001e30bc0b180849ca7152c2a684b692b30b6420889589a63110c7574cc98236332414f435786ae13e427b8e531a6213e43874ec58f9a18d2698c35709ee13e4729871b06ae13e427b8e531a620d5c27c8ec518c61c7a4bac9750c4d3b161ab84f90b262d1427b85970e921c2c216c42d1d2534c627c83171d8a121c76382db1a621c62764c2611ad20a9c2be8c3105013b1e27b84f90e193b1627c87169cb700346294d319a6205e2216c57f00da1dac6b4842d1cb605ec74d80229d8711542ce4e538b2e010c729463b85161fda2bbc5770c753b0624485051cdd3afe6e6851e9d7b104c4b34eb9854e329e12982b898c3329c2a0442984c215fc14243579d7210a41ab843d18c210f461f871e9d77121c26184970efe187c31881789d7310a421e835718c210f438585990a963a4c6f6cd69054e37b275bc2530a793ad62be832c9d5f0ea42414ea98aba0a8a728c3a90a7138b612a8241015937b66188e429a1b18946c346e7872613f429e44298dce34341ab84290e351d360bc874c88530d5c3738d0d1ca20b1c38b871f1c5a30fc38584291ad237b4150829f0e1219b42ad82a50ae6167c27e85051d561c62728cd0d0e1639366b48e929bdb18846c34d0d887e3942676c28b100931d61668dec92fb026463a432d8992162a0bcc4890a0a136a021c97d1cb63934618806d1a1a045405580a9065a30f4218812718ae05e42aa80f902a6010a373c35703b60c5c676871b19da1b9a749c28b0e111b9e38b8cf10c6a38b43734e59871202b26bac57f1c8531d6055837d07121d6c63a853892fb007400f8e588e4700dc043435786ae) (ReplayFast.packedGroup 6 0x34ce08a8eab0aaa15741508c311d7e26d469f8d331d8b03fc1424ebf822a3aac2ae8831087e054414e82a1002610cc1918de4808710fc08a804308653aee21f81151a2610d44da8d6e9d5704546758d13064626d42314ea7963e14aa687c39f1a1d3a7e1cf8de112c13a3e20682d907820f42166c2cd07f53a2e18c834882f720c4150801d00420f3c0bd4e1785b6385c743c771093539fe2bc83fa9cf702642314339870e0ce273bc40d1a2334446244e6b88aa1d5a324c61b0c91398609b8d3f854234fc14e4e5f8c5218fa72bc5010ae61672727c387066d393614588869a3715ac68d8c489c8b0b546244089824e02f40444d9d87823672717c267053538a620688b08f570a3c14587aa9c130a2c3d74de3882623626edc41111151f266e3887905121f226e3c28f05161ea26decc9518da228a4dac09b1369367e14787b89adf0e1c2314cdd80ce01b4048809f1b3d332e66e840d0826332a695cc5705353476009817d03d202b266ecd1d0822337268ec953081625ba67cc2f5097533de03480191061337620189949997101c4ae4cc98892039420c833b07c1322e735861898f30c645ad49af863226ba630c29d053e01ac62b4c5f80d201ac14f445d8132117262ec84d194a210a62bc26704d2008a629c06900ce049a625c50119991b7618c8de28b6b112436e4047808e16d2620c397082611a2617c4890a0a35bc6c94bd38af631f25dcc545054a137421181db1d952d6e1cb8bd6968b159c6ae4b4388aa2392585c2a71c852bde281852494f3241c145886e93ff12f425c89b7871a0bd24dac0a7028a315a4d8c4550812301a4d7c3c308ae35ac21044278216109a4bec3c31c111b7620c86dc9283131c2c54935898e3062499c02304ce38a247cc57f1bd9211e5a183f716151d661788e068da312146ad861f0c4a3014314865f0eae381c1f68c788677155463e42cf87f20b36301860c80571b443ac82cf06720e241be87ff06760b0416681790056208c3a14845976a2f141818ad68eb31b440bc82cf0056211c38d46dd81ca0f9a19ec4f7187d0b3e01581790ac610ec2cc84f91c8a1c6a0bcc02b067a05e4220841509060df47458e4d066e0f141608d4482f30cf401586dd1882188c19c833b07120b3c755893308920e2418b875906fa0e2418b884511f21ffc3a081790e7123e618b88f90e311d663ac88cb0be61e1a499c6dd00560cf4311833b059a26d247cc5f30bd7114c2f54759931a26fc3ac89a49197114c67b46dd80560cf436e841906ad21163b281790efd1b76015843b0db90cf60158845067a216627c84a98ac6337219ec33d0da20ce41c4837d108a1ffc2548746908b0cf4368802b108a211e19d82cd0582208a422c4a90e3d20d62bf848f0abd20ce22b8453132920c6150829d044e07ba254c33d005612a4311833b05820b34411862306720cec00f80a902361dac1be83890ffe3a4a3d8c28b051e1ec2254c33d0da20cec16082cf059a0ce41c480a90156310401583171062208c00f80210ac6046c25487411d360ad474384de90630cf4368833b05820b34015873f1047112407283e48e9330342c246dd89ee31ea368c02b0c47158c27b8cca8c3b115c4c6442d8ab60a6a19ec33d005610ec2b1859909f2391438f41798ae2121c282817905e218d431184a0867b0cf401585630876166427b8b4509f21d2472283170e2e10b4254871886af10ec1e2835689533b140bc433d867a00ac722870a86af0f7c69582eb85820baa19ec4f90056095e21d8c7a848710ec1e2803f00760f920b7cbd318ed00ae015816f106a00ac0b78357048612a446f4243805605bc41a8357005605bc19c838906fa13e467c88de82df05bc36884f7048600ac1ab86dd188201b44118c3f069a1874261853918c20e2419e8021059e095a411c6d109ee090c2b08c0f00561cda0b7c6d109ee090c2b0816f0b311b46121802b06ae1b4419c838906fa1ffc620833b059e3aac30ec317106605e431a861d10611c5628281790c66364a368c3570672090c19d82cf188200ac40683891d56158418b84f90b321b4422287368da3231446e88db1bb62362121c71500560d5c42384a9106e0d5c27b84a90056090c1c4833d0042007c36880a7055208a414d829f0aa22d6a368c1ef1089095e0f78d690a82094c12b8c531046155c25e424386ae13dc25486dd00da1b441be83ad069a0cf42cc80210aa2208c15482430571208e05681ef05560a6a368c35709ee12a4015853d04861b4441148319b4220c2368c2611ad21dac15381ef18620074010833d0152046c607854b050112a627b86d10952393a368c24d09ee1b42423c71500560d5c19c833b01560df41c480210ffe07bc42387ff106d211e1be83890ffe21166b4882385161fe23ffc4f919f11c5638a802b02aa1cda38ac02b06ae0c5c38a848711ae238c46c84530be6237441184fd0ffd209e6258c6e9047136c3198ccc8fff00ac1ab8c4105160a3c43487b9098a39ea3a6c26105451c5601588da8be705e431987a08a930b641e843519b7a189a015c357005613e427b8339067602ac01081ef06a202a40b0801f02aa33221a8c02b09f20d5c27b833906760b3c1c48c41062e0d44755854910b220a44298ddb10b915261ab802b09ee0cec1678339071231041a88eab09f20b041be83170e2a)))) (q (q (ReplayFast.packedGroup 6 0xb32346c10902a603aa328c4fd1901004e00986eb00a2013c14586a50d6e0fce153827e8027004c1f986d68027004c0298051009e2c344238b1287e7004c302805300a20fdc1f78b7108321b2c0298051002a001c37082e70d19004e30280130d222a1c59686a51d6a2ad437484c70dc61b8424286d70aea0bc41f986510c5e381a596c271150f2cb400986911e2e2ad43528051009a075c05280a30142024c027826d150e0ee412982b516392a1e78b8053009a005400382f31e2a2a1a596cf1700a6013c5964f1780261a44052809300a6013c0268015000e132442383b9164e2a24186831116422ca478ac41905cd211e0098691098e1b8c17886d68027004c14486a480270a3c37586050366014c0278015000e004c63881890dc2106436b86cb05ce0b644234f1389f2093429d4f11810e0822787c23305713c3667e81e7085933f627a8cfc8da71b2436984010dd53c2e2598ec89aaf15bc6ab400184e20002778c4f11de133860418ce09a8f10fc6a34ebf88923afa6eec4f31bb9361621f8d849a7b10ec69e43658afa37121b1c3650b2e0d8a784c0cb0ca93c1e20b8e028cd319a46374f0580ce01b41b44f0380d201b421a4f019c0a2b7277fc0f305093bf62bf81a313fd3bee2ad855305053be60cd817c9def0f041ea4ef586fa0eca714c57f0979376e6ed8e2898a711240728c529d7720cc75d89ac9de7008c0888c608673104419c4ef18a1213a2775c06900d60a825cdceeb17353b9e0368ee69ddf051414e4eed8702118a12cc091013a0962775cbbb0b362efa6c2c1131b093ba62318432830700740c14c6d931631b44d04ee78582008a772c24d0411018e26c80629bb7104c6ed4ee39ade10d276cc22f0a3d2e4605f8ed8971b21b4229886e95632ac45c6830317213b562a08ed50a753b863e9840d0fc93b7e2bf8ed30abd3b7626c85069db70a3c3dd4ed384c63b4a76cc6130a79197601c865c9dab0e0c1d94ed384ca008a765c38107653b2611681aa9d8f0e5c2384ebb88aa262a756c8750a0a21ca748c3c308ae31ca742c0831b710a062ae82809c5338a444a4e819bc6238c20689069bc710446f14e6f81ee042272bc8fd08a6241a425c5671095393609c84629c4f05447484dbd820a049a670c44b19c136767568906998b0e5c6624d85879a10c2662c2d5081a2eca125c2a9198901de03b824b0409353e2808c4e8673102c46a4179867205e26a3c115086933de02184450b3133b626984b6993b0afc17c4c9b890e136a636c319125d317674085849863088415a46df87821b7a4b0c5011b0a31ba4a8c4ff1cdd23e6310896090c7143c29e485b82aa010a425c5710ae6228a424c57108ae0f0c64e859c902333dc02181151062056400980ad0646116472a43ab87560e8c056404382a6010c40a463b9da631ba021c1531022010c130863a9023054c76c466f8ab20f1c4ff45a3891a389a211c48f033a12f2021c1530086204a1fdc2dd07c905be64d83fa8087010c20985a30086054c229880f078605bc63742cd878205be32c86570c1630140b7842281db0f0c07682cc846b03b413f420f841e02e411a45a38b46010c337844910b620441ff840901ca0a2c1f088970aaa37b2408ced51ad230c4585857f1092212a337c5a30086204476a8d6918622c2c2bf884b0cde21262f58e851091204602181150ed60a7415088110812103c7264811822a1dac676843f03b60a9408a8c6f0cb2195c0c68c0519e231dc18b844f0865168e2d1885b1021168e2d188108cdf102420789508b47010c08a8ebb053a0ef415285a30812103c41645a3901a351c40740438b46107c0218ed90cde35a43b58c3102162c2c2bf845310c6184462e48638ce6218c3d088608cdf168c021866f021623e4421466f88a60a741528dbd0cde218c4048843090e3b2a47cc41f07863b222d1c5a30086213442dc3c51d7515b62b5856d112d168e021885b008621540218e571db2218c24388f90aba154413088091d7621341e0862d0c1a18d43378ec70b460c644328dc3105523e602188631a9e21341e0845318da042c6ce860d0c1e184431b8673185e218431688f9101118b62b9862c98db1dac14e8809054a15cc6cc8c6c9a9f010c08a829d054a353c4214ed98086207276bc4f706d5395e02188368c67140472b863309b93b4e42786589da3257c7554ec99d92121c4314ec998ba2024764860c981b16146068da09b8713dc60742cd859a108a2f8c5f1069118fe6e1863e9d9f15c41e18457193a1682766c2d71261010e0a9804310253b262bc862c9a1f10346874bfb8bc6189a5dccd4b0b41202e280859d02f732446d0404382a605ec5dc804308a6202c407881b10320c642f98bfb102e182c2c4861707fe3722021c04310212ee60bd8043177134ce2a284229773204440586dd1031168e22984870a02168c5dc859c82f705ec085844b067a010c40d8b43101e204440c8571194a140472046d98db211aa3fbc45308aa26220bdc8150086116c2b087f704c215f4621817b083234ca3fbc04308960cf45a187f7101e206c40888190ae63b22765c573078618b2764c4871cae0f0c6cc4ebf81ca10641f04b4388a62d0a755c48709b934ce4078811080e26d622b8b50808734cc21f81151d7615542ae8831054200346188089008626d469f80f90509) (q (ReplayFast.packedGroup 6 0x1a445b1413d854204f414d464788fe191a78ec41b08b53c6e006802105cd11b66a4846c9e33331c1a98da49e2f01b40358cb49b6310f46d8809a9e2b0e742384f0f877e10141e94cc780ce01ac6634353801200641a981889dd3019c035864e8137027c04d806d00d23ba2660c4f519813c2627d8c0e9de3068c0eb4da580ce01ac6d24eef813a026c03580691dd60ad414f4e338aae38ca775c2611dd53af627c8c3e9d6315ac3a4c7491b0d37661b5836705a60c5c6ec4ea7804604646304ea3864611642174e5583ce023c10380bf010d040608082849c6b15342a5856109a6132c0e284c09c2327ec7088a6e8203040453a45b18b620c6a70acde11c2938ae1838a2a9c2713042654c2d860e0c346168a629c230c1c5314dff81fe0a0a6fec5611c2536be76d88f09aa70c0c52a4d4b8a62134a6a1c30714bd34ce2a88eea99d702dc05a8a4699d3104c3e74ce3945a14dc5134c8d8ac21f22644c031031205b40c28593005a07241024c878a6e134a63bc1150ed5316e0f38d68985b296401f8b2c980f28ac1838a2c96fb0c3c1888a5296f30c245274b5f80f608225a3c9f1060a27d259ec5610ac6332a59acea312e52cc62088ebc965b158c3294b2b8482067c0eb417b82f6350a58fc4f51623122c27445e9898217a413a855e8bd308ac2f44b0b9a4e341a54dca9b06122d1a57dc00d19112ba60dd8ea709352aa61958e54951f04fc7774a8788a633320b7c57102de1682423c3bf0ae2325422a840102dd1e0e21c844502351e062cb82048ecb37a420887488ddf00f41ef46ed988e0efc62d46eb878636ba374c48b1de11b8e22483e48dc3140c64346db8a123392140c55505011b5e2298c050c1234cc2ce46d589921642369c0cb09051b3e00d82e48d97107c08d46c9819a0ed2362c09501520ed2139c00b003e0b92112c27104e506a60b9822503511ade27c82028d5b0cac67546ab8516219a352c03f03151a8e6cc85a08d3f10fc61f469589e630fa349c50111f23682347c525163e12521b9c10703b1004e37f80130d1e38e41b987848d1f1dfc39e877d1ab6187c602868f0f061a062dc86050d011a3e12984f11d621e02346c2d908221a0e3a4849a8d03140c6718d5a8cff355c13685b88027004c37f467d99d2128233ac48b097116ee245850b99ca30e426040138e7a19fc00983730f0a16ec28587828b77094c2648ca70a8214ec09b82a91e11142e71c877f0a061df42dd8d5b0466338a1b9c73d05161cac1538ca70f0634343bf87650da21df2107c75b0a16139a098c3730262083a31ec62f0ce118161528f0e897f12fc2c245c1845a074a2ddc67f002638e43bf82b9054a04dc2dc87830992150429d822f1e1116e66a98e1e89b7121c312849689772bec26d43f5807e3b9a1f9c621093507ae0f581e100850d4e124818a85c710ec715410d8bee177a049c051009e0432003c2e30126001c2b5801307fe0144027835304fe0a9400983ff1a990d4e14586b707750b8e1f98092819f122c67e40938126001c1ff80a50142118c0098051009e033c370846b0c2a301464a82a50d4a38d2086c2610509033e1718012800f013c02680070211024e35881530cf9001e05280a108c6004c0088007012603ac06784550d1e1814369804f166a01445be81b904e204740918b3d15d202bc013c0270b71033e0088007012603ac0a986b0812702c425d868d0c0a024c36d805105161ac458586a2812712ec3468605014a028423180b10026024c02880cf01ca059436b810d07e22df41388b0b0d59043602784071669033e2b88013081201445be804f166a014c5e583f506a6028400880e502362cf409580cf191a16ec2e0810c8977029405084630d2612ec30283c500261a0c2b8805300a2013c2048bcb16fa2cd41fa835300a22df40298bcb0c7a0f140278cff0d0210a433a44bb8c0a12ea349c0130162115463e84bb8db60fce1f986b0816312ec05885830d0d12ee0588c2d09761a4c2aa83ff19fe1b22349c0b1185a12ec2aa86db07fe33fc369468399fe1a0a25dc0b109761a1e00986c30d0e181225dc0b10976004c343c4550d61160618b84e681631a5434f80b109770a3c14580a50142118c2c185650d26160434384bb0cd11a4e34986c48d2b004c20980b08977014c0288695097613f46034695814a024c028804f009a13142c286ab07721a5432f8b3116f22b5c2d2812d000214aa362c051009e09fa34fc69f08aa004a34fc0b107e70144027828b07e61a8a349c2a50cd118f624f8c0686a71a9463b827102dd0b8e22a860484e709bc5af40b180260d4c05886e1014a028423186db0da6014c028804f05c62df459a8bcb1a9615942d0859d04e6127c356857f0ddd0b8e1a9841d0163181431e85870d1a152c02982e30b321a7c37680b11c2237f41818bb685c7152c02982e3087a1b3c05886c51bfa2eda346c01308aa114c36a463d809e013400880070d190d4e2aa8013014a028423186cb0b2e1a7c31e86e108aa114c36a842f06a61a4a370c4550db518f605280a108c6004c028804d0c0a1b6c36b82f10dde15fc35686e104e218f455446e1809e01346ff8a8e8d971b2c2a5859908921a0a36bc45500a2013c59583f30d591b2e009860508aa114c36a843b187d1ade22a86a28d4b0144027869184de09b458842cd88a6) (ReplayFast.packedGroup 6 0xc2c5644abd97520c4455e4a4194822eaa682c441082a120a0d7c22b035d2c2e16d840f16152fee1df8d048a5708cc1c9852a97ef2fec5fb4f3188aa2d9a797cf0900853cb622a857118993a7627d82991d3a315a795c2d90dd93ca61788f2788aa1bb2792c45316cd32a627c824d19523b92791c5030c7d3c863b88c469cd30ef47348a4c9e17104c64fcc9f18dd3b763b88e669d0b110420a8c711ce7035c65e83e0994730e46514e5b870616a272cc2f917991dc63b884949c5715ec2c64e23890a1282707c4110c7529065208bc28da71b4c1da84829c1735bc5fe829a9bf30b8417380391865278643b828b122d277e6fc89df0a0a27826fcc5010a0627721a2c383068937de24287570c7a381a47cc50111f2361a6cac4ed09ce08a428e463f8c7e1492347c5030d1d364622383de9b1b07b40be4d7b85060a1411581769ae707446b7c22b036135ae2798c0e9abf1b8c2ac86ac9a870b4c7584ca9830a062427c8ca8996b32b465a4d1385b20b5c4904ce5898e2ad2671c1c30355335601d8037024d32fe5ee8bbd061a2b72332c6651db20a6a647c4f5187d095e27c8256991b034c08d4c11806a304263fc0d31ce51b6622986d8926f0e7c1cb893698cb13cc6324c1d89261b8a60bc4f503ce081a605c39d0a492d8e27b8c0a968f0f1c77e44e589e21b6c3748c1d09c92b5628480ce958313e4126854094e3143465f4a6985be3872533c4fb0411296e0368051045a39624d3c06d070e36324c2c98508aa269a528c7f7135529362aa855d05052906068830d1595109618c8d6b08491a3e242868e8be30c642f886ea947f0b4c3a444ff89fe149251ac261144928ce169831719c128966898d47151e35ba506c14508c5281e27a81e709d9280e6ee82dd1403008c24981ed0dc70cac669465580462ffc16e86e28b9313cc27d80428b7f030404245af89f63a122d4c22f191d138e111853304b912de28b851d071213b203fc06700fe3bca258c4f319c911961a583b482ef05dc0d540dd80ba35cc06e427982ea09e40d842fd81960bf21bcc2bf1c450bf6297838305f90d1e1da84430771036e066834681b3036406d835286eb107c2324353896212d42af4347844619521a2c53307710c762598cd48587071c161431b845e388c1c6801b01590b0e2578d73036d09ee02680c5015908661618d7a842b37dc02e41018386396c02e40d181a22b041838bb281a30bfc1818ad480bf12142524045945a28a41a38a00804b112c1b04011849a09240228101191a152c2a8821513ee0044142804f026a034436680250a6216542a6854b0ac2158c2688ccb18fe1302008c101008a004429b89fa80230854080824d0492323400884f900be0694271821880bf32342a88563063a365c02f810904f60a6a10cc101008a08545a389f6842b0404022810513c907ee2688538824712046fe41018ac2092412687c901fa0924091854b0aa20a140808a0c824709241278d5e820300c40b5818881bb003c0db40639a8629aa02fc123057501162b0824909f20404022805f07260094186853100c6134202fc249020201140f884f906f201140f881010b2a158412484f90a42009426885370a6212743748063140e29041b58a710606085406e8a5c808b040450080af00be13e410380450b2a15842b18249049e08cc01284d10a6e14c46718a33061a0c1c1ba8a291456382c17084af067e0d9c512831b070a08642d785bf025216a2080c1fb02020d141868f1f14510d1608081fb1c550aee01a80ea820307ec1198ce30049018e2ca854d03e22d8c2748a5306d628fc52d8307042a293c50184af058e16bc51a8a510b9205a403140f1807a03aa06ec2c714ce0aec1a28edc81a3093c27c85b70b7e019c1a98206802308f400e82490a96154400880d1049a15843e48285035604045b684f9096e138c60340118aa2153c00880f102660372271cf0b095e14e2008c24916da04042718011002e16dc526801f001628b42b182e7061a28a2526c5610ac60e9c20e44e382020154124824d09c51b362b08563074e332a271c56109c60422080c2490016093c02e810089c703cc3e44101820227d425bc53700490406126824900163234079801f0a9615442b0856309c60b9c26889ef05fe27c42578284804b138c0128a6e80e300cc02e40258202296401282490ac60b8460b83a900e10de62b182071bf239f218ecd971b2a081a038cdfd13f6298c1848a74804b1b3408084e30ac6092411e824d14b229bc4fd8c8d05c22cb478f8533008a0cfc1a58009004a282c53d8a69063a02bc1bc812900e20acc10d8a4c820304042718a6f0606298c1bf824d04923234707854b0aa208f47908283096e019c6c84f2186fe03d417a801b063912de080824909c629bc1818a63096e37e460944b783e228c2080c4e30a9a152c2a88249049a13e453789fb191a14cc644802d0d9a12dc1038a631b2e0c040804df98042003c6fc46cd89c60924127805d001e304c53744e38492093c27c83930a72138c17f830d14c627ec02e800f136d138e12484e3005a1b3452c8f1f80722cb2366c3931c21138e27c83930a7216542a88563049e29641708b6306ce081c27186cd071216fc547802a96c716542b182e1007e0d9c16082e694070e4c1b58a03149e0b1c18d834314a119d628486748d23))) (q (q (ReplayFast.packedGroup 6 0x14c027827116521a1e20b86b90d5e121416c83bf1b7d0d4e05180a100a6014402786c30d620d4c2bd857d056a1aec34d82f1096b089458b826d16190d4e3618dc50d0d0a664d58b1884eb11541dd42158382384a0d0c2d70d05037622483e681b3030c083807107cd013617a8215033a06840d1805905320374026809f06fe0e2c61e8103020e30641a9827501b226f41e7cccb143109d6083810304ea2c121a9cbff134109d60838c19015201346658161056a318210ac215034e018414c80dd009a12d413a80c30206041c09b805d1832002400580ad06fe0e2c4dd89bd06a6120c21c8441079d26f62ca8482937726e41a989bb1a7a0f9c2248c030ed605924ddcccb16a526e62b18ccb14e912d610a80fd096a0984141421585ea02ac04c82149367166c5d14299993a00cc59682bf009a0b9c650809f013201740ce8bff05320d4a0dfcbbd179a0bfc5ee4061837e180a023c061008d26b65ff83e4935726ac1fb83ef173d26ae5d083f1174926862ee83e291af0f0c46b4725881e1c92202c405081e1f523b8c0c9056e097209cc13909051cf61b2873d0e7226a439b87710e82318c3a2839f135639da3b8c9a90e6e1cfc4d082d9090a1dc24d5c2d90e7d26a62be8c7c93431cdc733873886bf0d7c6734991940e0e2467e43af875e14f24c5cc01139e268c200897e9307270c22a899883cb13d424981e509d10b0e0f3864e81bb071c16184af0042037404b81aa927f01ac725491d923a0b6449f45a9857205742d449818922124c2ee497584e22c724b2cc571a7d253606683b89273110c1d4854106ce02fc492493785b625d46e0493187da0fbc58b492586ce2c8c1b046eb8806312408683128c2b185423446cf83ca124c77c4677880e0f0c22886668c3313f467145a18ade114c2d04607851221a2301c0c3197117c600486ce81d7007c00780ea8ba700fc329456d82fe060401140af815e369a26ccc051b25135e4e587a1139912c61d4854087f31aac46943db92ca276a14cc2670532157402985dd18ae0f8c1348261053200f401982f5015239ba14cc26705310b3e1e184d6853330e417a8099013e0be44db8419082e0ffc2ad855d05da014c2ee83db059e139c36d84f5096213bc2cb85d305320f946de826105a6136442a88430786212c22883f90c06186423483970ea513662b684d90ace24dc341899889b30a2c44c44d788ae0fe2167c3db082e106402982f5013e177426c82cf0cee0ffc2f882ed078615ac22b83f90c02181c30580050ce6333426b8bf88cef0ffc2f8855d0cee159c4c6874905a60b5c70e89268cef159c17a838b136e304c61c83ff08a615746268c790cee1ffc31188208cef24b470e8a3f133117c62f8899108a63c2a2f8c2ed0adb15ac1e184570dd50b3e1ff82ed059e26844e683c308a215c41fc86030c3234b2167cc3905ea0e2c61b809f18260ffc17680530ada0f0c1678ebb0ae20fe4300867713890b3e0298c3918260bd404f838b0ada0ffc2b88451078615741768053059e0fe43008c57000a29a424389448adb30dc2ae8995124a17c226cc2f5013e1574029892518720bd41c58c3718260ffc17684d90ada0ffc2b3845307751bae1fc86071a3115b62f883c308a215b44a68dc90ae2322a2f8cc6d125e3aec5ad456d88a215c416788d289b330e417a838b186e0ffc17684d9139a265475d893d0ae20b3a26cc90311ce0ffc176856b0786136422b83f90c020014243893a89b315ac1ff82ed09b10b3e1e182ce89b30f0c22b82cf859e1baa25fc451072e17c21edc05305ea027c2ee8c39071630dc17c89b70832105c1ff82ed07b626044d6856709b21b6c25889ab130624c425f44d9986e15744d489a51d620b4c70e898287b730e417a838b00a60ffc20c8c13136e027c2ee83db05f215b436d84d907fe327a2e9c5d31046022a26ccc37015615744dd898b136629a449c839717ae13645c481ef0ffe23f24d9c09f18ad262e04f855d17c60e5c49c892594d2315a2b6cc3905ea0e2c61b82f9136e304c2b68925137626f41cf850117c5249661c82f5071630dc2ae82ed0ace249470e82d3126e26e44c48eb1136524de1cf84be924b30dc49b88268adb30dc258893716010f6e02982f5013e177461c838b186e026417c89b71826106420b83ff05da0f6c75d856d1d760ffc4c5892513062b3a492c455072e24924c5c3ff18de197c2f0898b062515b62ad855d09ce1b6c2cb8a5107ca098416989310ada12fa498c39f073224c24c5c9831196115416b892493073b344d245dd81c2039c01143db986e106420b83ff0aba12c41ed8e1d14d20b4c76985dd159e115444b898b130615cc3a44acf934a3aec4c08eb113510f6e22383db01ce03941b18acf06c138660658e5a9ad735ac7974d7d841a35f2671c5711d85017e2b4805e841f13c41074b7386ee2dca1a2c0cd0689087e10f8ce28203031408044e3819a138a1fdc44707f5347621c8ea29a07093435b4c7f89f23b9261bc43b1a05047608e8c7e8db713c436d483584ce3472131c26310692ea627b8e7095930afc16483e4957f30e4712836689db139c276838d1c911e060c2818902da1e0231cc63911f92af605e8e1886ab00e4160835505c911961be8464948310ac61b46458aaa1912068ca4101a20c241828301157d29065208abd061e) (ReplayFast.packedGroup 6 0x350c43f4e0589d213ac03686b09ae713146b94a9d953a2d341838b489c0700f41734c7d9b6631f21a6c34d1de92d865538b6b061a2dda58ccb19154a0c145514b1986120c445b74b0f961e09c41368b18961f2c3c5b04239954e2dc41838b76800708e400180569c03362c16841bd837a320c15c4add977a2b74780830d19762f724a6c37f129937d660984c0967f06ec0dc8b3e9bcb2ab417f8aae9ae735cc15c4ddb84960ae25cace051c0129465f48b950a462f723fbc7f714a135e62b88ec09a530e5c4a74a519326115c5284b1585b23a1c73346eb85aa1baa46bcd790b462c522b4c5690ad623aa43ac28b11ae21d213ac4090ad609d246bc8d70b0617e450885670ec9235e508828b1a521c8420b80e510d6235c06e4d298b0629e4209828b1a5218846d0887096172fec46f49bd8e6e26f439a4965961625940114c8d8826102c4c746df805a335c10443c9888203641e4419d8dbe06721e4c4171c0604241e4814d01ed312e150813d1919213e463884f11a92596088813712c9258662c8b010b5d14ae29580a0826314044b08e63189604c4292475f8ebe1e2227fc39f09fd37061cf893a98bf0be416483de8ee3010c3854495881e1252167c571059d0886110877087f70f1c1fd4835803220d2360cda90d812c4e62f8b129b7b13d472a4da788163ac26becd7d12252c3662f8b0c884315d4210475f8e9e26f43af4b8f97662e3c2918bbe9a870b6443d48d78816350a0cec8d711a905f60ce817c9af71404671417d83c605f2465c9cb03c635ea30ec8cb0c39368e08b8d93086615745474d93822e10d26bfc00d02fe3c42391c4f90e46340a4c2c98508a63a226bec28b10e5146612981d903ae146411582b89af706746fa4d2b8a8e1262691c723040533366668ed49a3313ec66f4d0785aa250a67cc5a3097133a615c814b1399333606082049973156c6bd4c2f84c230ba65ac0430e31322e4e58c8a995b03ec32243b7812e02ac1db4405880a33a264fc0cb076d322e2ee8f06981711041c78e46856709fc6cb8ec909d103d607a82b304fd0abe1578c0a9903042402d82168e471c8c1024c7d9e262b045918a0e98f30eb41d280ac949b37d400349a5887216620bbca4d02ed187630e89a498db0a3c3ef4c61851e1f5a22ec09508b9315e04a8e7a98ab158c1e2855e98931bbc0114c35885e16542af4c0b81ea09fa601c2b1056602b2600c5930a811fce37787f2927313dc49c4bff888e2fe41f083df05ba17725fcc447078e272c2ee82df07cd2f5e2478bd697c7118c09f843497af156424685dd07c12d8e1018b6304092e9627b8e508ddf1bbc1f04b4781ca2d1a2e7c3c50b9d09960a280ac82770984153813b0ed5096e1328efe834f069c12d45cf8ac6090c2e74ba1854a2ee25c4c28b1bb52d962808c0a8a2b092c58644b189ee12c2213c44b084d144e289851501592d8e01b81888463067c118468790b2158c224868684a3094411f80ac8c63187c3188eaa848f165c104423b8476091c0564b5b84be0802295c52b18b12d1e074865495932b24719435786ae30da4d6c559168d001e00389ac927f001c49f49a1800e26822d4c0070b51260600389808adb001c2b645dd800e17724b2c00712c913b600384ec9647001c70c4b1d800e3a7258dc0071c592c5e0038cb4934f001c4d345a3800e168a538c00714e10c6e003831a80ff001c03f45bd800e16f210cc00704310fd600383f481b7001c06d4655800e195258ac0071dbd2c4e0038ea6961b001c6954b0b800e3bca582c0071c4d2c060038ee68497001c12543ab800e0eaa567c0071da52a5e0038c569267001c49947f3800e1fca51fc0071bc9280e0038d7e8b6f001c2db4a01800e30d24e6c00718a902b600380ac8047001c01149cb800e2ffa05fc6b119f9022e718808b017e14f22a2c1bb1541150e27d8c3e892b0b6c58585430a8a0d461a88494937b213c6834427810633840938317084d26ee29e801116c51a56225869493570a9467a497585ba0b7c35c49518ac634e2361c0070d5a046468a832b09e20a5c65a84eb186a0eb403a8e0c885b079c2168a068d83001c50182df1bb909f613e82970d591af61c7846284fb13cc19586e309d6122c13e46bb9a2a156421e832b0dc60a5c21946b9800e0b94356811914011ac60038cac8d371924605468985ba36422e6c5cd1af910862448950802b103470a4007802a001a1a0c34108411a1e69c804289c30b64112c4851db900560b08014816310ec69140a5883e0cd2051c9ab163502860418a6680a712146d14051882e3512027c48505e212546aa8e06802b028c050804f002a2ad434d82b50d0e02c2027c053002b1b0c27086b10816013c028827f054a0054360851b08521aea029c689098e1ae434d86bb002a1b0405280a30142014c028804f056a1474358850305e2089458a46898d120a3c14486c30d361ae61b280068d6b06d454b46af89a638ac267468780a2013c1a9c26f04da2c4a146c441090502c6028804f012725d45b2401586a6160c270809306a6029402880150aca02c435d857f0d361ac4146840b0d12131467c86b90a12303435e40b181621ac41a9854b00a2013c205868704fe0a943348c8108ae141435a86bd087234e2343c2f106a6102c2b2805300a21a6c357868716e11abe1a982f10816)) (q (ReplayFast.packedGroup 6 0xa9432884ea82571bdc095887502c636a41e287430d5a1ae43a8811901ce16fc3604163825621d437b81630e9e1c2a0b1c12b10ea1bdc6da87430e1504ae37b812b0182058c0b08bf10e49058e14586f7025636a41e2816301822fcc198416382c63474125823e81830f146d486230ac613cc68a86ad134a1d4408c8c2701821b02095c12b0a5a1c223a5c1b51aad1c2638487aa8e4b1c94397c56718191c961458e5c8a5b04ac0b08e090a5a103c3d5452d8dee0584296470982c23824145840f0ace303472e412b825619960b0828b06621c94395433198de197c26d872e82571bdc095833105161992296c74f0a59199637b874f0e110cc621e832b1b4613cc6da89a50e96058c2a681290a263192095c43d09ee329c1298599026e0aa42a785511a6631e40958eb70a8213143328613071e0e3419846b987f60f140588a690d711dde1d48e7517491d7e1d484f30a1226ea2bbc4850aed1d461e2897518a11d3e21e809b0e851d2e27d84431b6a16642a8854d0e4507ee75b81fa8b032a1c2c08dd48e870cac503842d0ab204aa391c1e719f626446bb824a89b3356c26c861e8def1bdc3bb470d95f61a92381c4c518f91bde145828f0e42058420980128d07115441344138ace0b5c209868288230c5c6ea433584ce1c8a025c33500961cfa19ac04b0e6a012c39c804b0e160b5c6d384110e860cd439b467b918a2dec46343d585b60f5231dc7371dbe18ea1f9c28b10d5012e02583f3051e1c021f9c04b07e60a3c37b43f3851e0fca33cc409104d0fce1f9804b02c21bfc37887051d620cd41ce86930e050fce1f9804b16ca17b614786f087e70a3c58e804b80961d2c0b0804b08261df2025c04b082604c60b081b30025012e1f981b302c231bc32f86570b4a301400985ed0e1a012c3a8867b0cf204c419a874e8e1b31bc330861b0e3a3c5438645ed8bda3ae43bb45ed82c206cc009804b98de198430d865f0bc219642f6862100950fce1f981610b062cc41f9874b9ae6058438b874b048a023c6378d830f110fce0d981611afe05846b981b31b1a0914009856718de197c32b85a5180a0fcc3a8867b0cf2023c098875e87e7198430d865907e63c543b04d8d8e1e18ec3864d7f8826004a48ec2d7123935ce0ae8eb904a63a4c27c8c7f18fa35fc05d8d7296f70b642084b438eae0fb47034759890a1d6258ec28b0de514b6637852d0cb11c8e2498d8c82fb123c0be46c38922389a344c3c70d11085610a84d28d772d0c6ce427d849a1c8a0bec26702f904ae361827d0d75011e0958046937315844dc491f923e234a06cc10301b129362b88f3087cb01a458e434f87ca0104526433583ce36f47648ea30016003c05883350ab60d3c68f4335940e264419a4b65854e283a4e6c4f503ce33f409e8513096d1e263be878b16ca1e22025ce3b00950d262818dce8097104c6e4839705ae2dec22984550692012c18943f385b60fca296cddf0e1d0cc668d89cd066210bc1c8854f0a5a1662198c331005527364e68dda9a3701a403684328823104468d4c2f90b61c2a2c0c4fd0b012d1614787c289131d0c39a87410e8a0e64282848908162d1425d844f062e0c6461b88e4831b161432c8657031a30146174ee5851e1a2a771c19b1b193b7e2088736985f1d0c61787409dbb367c68d8eda9973156465c4ed39ad21dac6cb80d504fd38261478e0897e30a3c1458bf09d9b0a2c5f945b18b6202ba764cdbd0072305a761c14d02be29c274bc109026a03da6cac0c300e104a61958c651b2a2ebc1c18924809304a40244cd5972a14bc0684b5b80d6019c048809d16b50ede1db8e968c6318c46d0408999aa0222758c7010dfe1be424a86f69d5713e404b823d044e348c102835d0a79379624384890fcd061e4e58f068307060c0c3469b8d363c525c5c7890a021e2a558cab117163792753c3ab1865312e0f38c4a9b830e646e04e4985e2392207dc0fb04fd3a8e6de8035182d251e2c286590c42126c6068d5b128d3a760048e9c875f09541d7405f85e2017a74ec01b05ce3c1273dce7b1e2d3a560118333162d3a262c18cca894712142514e87871e365273dc5591e0539e62798cde875f184c1d74e719a6a32dc61b41ef814e07bc09e4e6f853604f415a4e63815606c2364c37f0d9119be1f085550cdd14e66c58cbb0a71396e20c86d49cab04d47394e519cf20da2725c05903a134260558d089c9312142508d55092d25de4bb8e94976f15542a982d0975f025c04c851c84bb088c12e4b3581a207340df4b3196622cd20dfc1bf1c922edc1828bae9c930c2c1808bc69c673a3417d49739a4e1902491c9231c6625ca723c41b0da927766ad8d8713b938ce16a82d91289248e16b82d912452aee5d18abb060e2e7a718c2d71a8508fe15c823f029e02b2716c56f1e45389e1948cd29c373b8c2184e199d762faa17bc2f705e5341e683897092370b5c16c891a86c7006c173806719ba01b4048809f068e0d8a65fc1d9095e07425b0c5670d052a865508b60972b2e547804b8b861a0c1c5c54ac5997e2b14187830b15b12b165628311176d2da61cc87ca95c30b6473b4aa596460ae24dbc62305c9142e27885090a1513be61c89b709dd2a865508aa5061e2da2550c31106162a82274cae103722e0a0c3c1871c0912de25b84e89c272b0c70d8acc9a87) (ReplayFast.packedGroup 6 0x2b2079cbf518de196432b8621180a368447689030d7e186467c40df81e60554079805f12b2037c775817c81e7017c2bf81a304b6051c2c180f301f613ec225808319ba061c20e89b91e11061e225857f135a208c5a38abf084503ee2c180f317ea017c0a383b101f610741708bdd177a0ebc68940fb8afe068c12d89ad18a60394224882315f603ec46581d481f7158c2b68ac9043103ce02f857f0346096c0a3858317ea03cc27d80fb083a26e45a98363034615fc0a381810ada168c7148261059503ee68c80f380be037e1fe863a80bf03cc5a28edb00be037c27c81470a72102c1788bcd082e367c16c8edc81e7017c0aa805f028e037c12484b10ad203cc19c89bc81e7017c0a380df049212c4025818102fe13e42a083a70a761eac28f8ed9013a2cac0cf80fb030d037e02f81550ad2017c0a380df1db6102c2c286590bee08d45a282f103ca105c3448e5881bf15a402f81470366037c19f84fb088603cc033806d1d3a3c141b3841705a60e4c359840b15d616142d88dca81e7037c07985690d1a1b4447040f381e601060c0804081e7051c02f84170d120be42218c8b159e066c0bf86cf03a6075428b823301e60b4c0c6840b1b4e3624487418d91da361c31086411c7a23ba079cd91195a0f9a06fc05f009605fc0c0863b082e037c00d8091013e17c40db83b51669037e2b4805f082e11044e5818719160f7c07082d316020b1424d86250cbe1614503848880bf3bac02f80f309f2063406f84950106269206fc18d01e6160c02f8d9d1db610242b485850cae17fc6028c9508aa0a94734882308260b4c06f87490f8907967338d9e831b017c2c18d9d1db6102438440df89f2037a079c58300be367476d84090ad208d427d80f30896020c63d89a481e715a402f85831b3a3b6c204818d04c2146a06fcce3192a115427e82a503ca388473485dd14d2008c0798efb0565017e2b4805f1bc61ba406f84f9084e020c24b8c6f181a23b45858902892f092404182c2884f017c6f181470b06107417089bb1779037e374805f1bc615a42c286590cbe188430585a5094213ec04187510e6a349c169852b1ab6125c2a380df181a243a06fcce101063774194856d01be109c47b46e980be378c2b4818d00be160c374841d0e9e098468f8c4b01aa320228dccfb054a1d0428d874480bf1e2422485630ad22fd42c286590c4233bc6d0805e846b161432c86211ab60684467405f97ea31bc32f862f046a23b40c7805f121d010602c8040828f218c0b08863028e160c76d856b150e367c5868af70eca1f143af8e0f123d2a1e0a388630ac611042e28a8690c7051c57b8b1d09f22cc45a18b0d16f60934507814b055a057463c886301592dee76d8b6196f6367a5a1c14715ee2d9424a4b31828e2bdc68c8b650827160c48f84131b392c766d98ee4961b160c0a384d084fb057413e4af7828e2a1e2c184d2934b10142c18edb1b3a367c2b58bfb0b09157e00c8009031112562c1891f1b3a12546cf41478abe054c2c181470abe231c19c81550143231c0508083067e06cc20e8f09141216c44fb40a1839e073405048c789f6112c63d41478abe054c2af8155028d0ebe1cc867a828f0ebc26281a30afe160c5fa83b1134a0b8420e8c6f0cb2231c27a85bb0956034402d814712e9231e2fb8621150e361c4634a8785b20b5c4624147828e157a4ddc2d70cf526961d78bf50346157c072844918a6269446581d118de12a432c81f503fa18841a782d30935232e0d18c530ac615fc12d805904c2232c46b49a582fe060400382d316c10ebe4d289bb067215a433d82d7075d26ee2c184cb0492157c13082c3023e347a4d2c55f0b062164265423597ea31bc11a865692eb13d466085130b75157e2af85831d7235d4265455f8abe256619c8c6f0cb2377c39b436380120d8a1d7c5850e92196447685f7188e237a142c44309f23b0c1d782850a961712142c2611c860a1450080ff1a61231e4768e6711bd157e4638d1907f905f620b8689088e068c2bf825b0ac62f5c2b6826102fa2fe42af43fd9dd6012c0c0817f034615fc12d85630ada272c74d40418102039c16f804085bb0b7471083291c0108d62ff8c0517ea15a448188ed121e325422a82f1054a08d41fe48c78b06132c2b18789109f11042e247ab888225423c4cbf50e1315a42c286590c421c223a8c90511c22fec47747358cb218846ad88dc8e4b18ac3368b428da3237436888d4894315a46f185850cb217dc4278f0f11ba1284470470f8bee18846ad84970a8e0f4c3ae47099ab61d0231dc63b0e691ba62b48de3137907ae37486db03d60c9458246f780660b9a03cc4f31866139c6698079127d05b60b6818a8227156435881130d591b0674384e68d7b0ca401143318a2a156419846b989e6112c68085148ccb05b40e8458182a604aa250cc6f0cbe169431786590c42159c2428a8315ee140c17f84a08a5b13cc19283830049101614784048a2b0cac6a3433188960cac6328aa91b461af2190cd5314bd0b360108320847f01dc1254163854a16e2095c28b0e420a2c095816117e504ae19886f71cf204ac4ac87aa825719940b0812b0b062e22095c12b02c21bdc27981b318de196432b860b180a058c38980130e1e0f042c0855b0599058e279824503ce023c77486c31aee060428a8b0d064a))))) (q (q (q (ReplayFast.packedGroup 6 0x185c73641d598722afc1b441d383a6075402c85a319f227fc25e8345057e328a0f6cc91150507ae003805f122e238c00a89068317241c4718d5911e104a61788c9d1799037600381290316344c67280dc834b397c210418b8252001c0c58ce50322065454184e10c4219040308349124d06564808015873e00520c8c8dd1506187c314875911a9062e4708b1511dd06061cb8e7682530ec400382e100be039e49181a1083a332c5d940dd923a0b6416b891b123202be1cf84550dc1001e003816100be001c011c36502aa1d1a003c1811d72008c0c089a900be001c12280af1aea132c06f810517fd02c61cf8692815f26a462d81a4811b132c5f040078046017c0d9826b03020a442ea85c30bae171c00380b1011a26a46ba851713be0cfc4d481b304d6132c057841f1ce22f545b98bd9064e0c8c2ee816703360abc5c28251032208345cc40b180460604003805f011a26a46ba8129015f3aec0d9886500260e7c3708790811b001c01180e7011a06044d4805f036609ac14885d90b5635d40d983b10342132c57380af02062b62011c1811d72008a020c4f718f2010430981fa808313dc63c80ad17522492011c1ed030226a402f81b304d60a442ea85c3016207c401184cb0a2e277c584402380820fec0d9826b093a15fc0d1825b01ba008c22d8ebb02ce065457940b180be06044d481ed036609ac14885d70b8e001c0f5833f07f635d4265851713be0be45ea818b083e02c45b982d31bae1c6a0f8c9a9034b35d40d241ed83023ae40c08c5b030226a402f81eb000e35d426581ed08b63aec58341ed89e6111c1e28d150656315c613892483d706044d4805f03420ec46ba84cb160507961e382dc834b145c1d884cb13be2f940d0cbef1a52273a0cfc05f0e8d062e22d8e188303001c02f89a90e8d05fe68a8c650dc61ab462b813f127d04a6223898109e604a2044c4191269001e0a98089118e02240c5817f0302272c67f83ff01ca1124003827307ea3afc2b1805f033e0684224800705a6272c02f895113ba187c3138c050c3628d475d846b09ad06861d884cb19de277c28b864d17ca2f645768bef0686253a0cfc0e5089206040bf800705ca272c2b18e9a8317332404484490ac6017c0c5845b1d76067c42c84cb19de277c28b8bea833f054407284490ac615fc0d188cb01ea07444ba859903ea07f41a782d3120e23c44698915097e23f20c5c3c5146902260a9808881ab13cc68a832b0d81022602f881d083216d449a86d505a6204c40d881700c30e7c347405f80c201a43b5805f0d3201860448161033e017c2f680d500c23a2206ac061033e022463786591aea1c3a030c19f0112017c0c583ff03420a9c3b580d5034a09fc0cd806117fe012a0d0c3ff1a7a0b4c6ba8d6903b6068402580c1191a196c2828ed0834b035408e81088317017c0cf8089031631bc32c860b03661dac08580130e263294388418b833e062c04441a1848605b20c5cc6f0cae301402f8d751d7235a438e872f034203040f6804b0486062a0d0c85d10a639ac41f419f82a602220c6c57f0346131467c40fb8bee0f5a044c089067231bc32c862109360b6402f880c81e70cc442d408980be022438540dd8ac60f1406e8e9b04c6177206ec563078a29a413088d68113022402f858301ca0fec06e815517ea03cc0c28edb0ad630343e281eb168a134417c82f1169503ce04480dd02aa2fd402f80f301ca0fec2bf81a3098a26b477e825b091e2d1a06ec05f01ba055476d840b0ad6161432c86210b06134c0c280e509360b4c058845b0d762d5206ec15517ea017c06e80f38ad203ea06ec05f011205542bf80dd0b9e204c40d839f0bd6209a06ec0e507f615fc06e81a305be096c32a85a3159e3b8c42d40898112017c33d8e0f10190226044805f02aa012c22084170e1a35141f383c70bba05ac07c864481130224079856917ea017c07dc5850cb2354440b40f380be15fc07981850b9e13142728c2e81e7158c02f8583009611240798edb123e0b5c6d38d39103103ce22480e5098a068c0ea81070cdd03760d1857f01b9022602f858301f62fd43858089031a367476d856b01e506360d1818d03a2067c07f822104fd067e67f8221050106360838cff01fa302206ec0e5104603742ae8ec48113017c385844901ca2fd42bf85630b0606140d1808900863434214848b054a0a5c13b89ad078e13bc328821481f715a45fa823480bf017c0b0805f02a603ea0a3c02d00ba00cc1b540fb81f6051c2c1819f080a063420e8b52833f063468c804a831b017c0c681f11ad10636759805e830f0b643e840fb80be35d40a3805f0b06159c07d8ccb02a61614387865881f731f407d84fb088e33742b3824501be2ffc1ff85850cb2188412280df17fe0dcc12280df17fe060424d89cb05a6041470e40fb82a6159c63e80fb030e161432c86211ab606844a4418788161db207dc567048a03ec62d894681f732346ab85b9031e0a9414381d681bf066c0bf81d280bf037c76d8ee500be051c07d818716c2110c2bf84170d122f5c4ff81a517fd061e205856b0b06068448f417d83c638ba07dc0df1db62d8406f8edb0ad6160c6ce84091a3203ce2c286610c36160c763891e81bf3bac02f80df09f209240a3857f0346096c33a81d30302075c079853b0a2215041d3805b029a) (q (ReplayFast.packedGroup 6 0x31bc32c85f702ee24ec722896682ef370434140fb8142001c06f8191000e05dc0a988e9000e05dc0a988ff014203ec49a83ff034503ee0bb815301be03ea0bbc0df0142001c0bb8191938626644a18d07030225c20bbc0df014206440038177126a0ffc47480070efa068e0038dc104a1064611282a719e9037e00380df0322054c48541918142037c1d889a9000e054c47488ff1b820b140d140df800e02844d480df121623a40c888fe834723a4265890905e22f1c69a8cb7186e2f8422888f48323001c2b882c508aa313414140df800e02844d480df138626644a189db13060e5c33c40df800e1d9c11280a1135235d41228007034a0ffc0c881a306ae113c06f41a589960ec40038c5b034a145c52841a38c3a037a0c8c407137d037e28187570ce216942038dcf1275028606f81550141037e00380a102c21cfa050c007044a037c0a984fb0896020c0ea82ad11fe23a420380a1055e10740f5857f034612f412d848d032107ae00388e911fe101c27d81eb05e22422157c8c704490ab611280df0ac23c2207dc00701f6069a06fc00701be0ab447f88e912160e7c157841d05660b161cf840704a3094452642b3880e132c3c38bdd05e232ec5e642af888e158c6158224855b037c4d48ce50e8a001c0bbc77d11d211541cf80fb02ee1e1a06fc225000e03d406f8c5b1aea107466584cb0a2e2e2c5f440df844a03d462d8d75000e091426580df17fe06944c1899913a6083c4eb41a5834a145c26582af020a0ab2157c9bf1e5a265a156c503161106964e2899b13aa06944ec42839d4225144cd89d5073a11546ae428188aa09fe1cf817680e303140384259996e34d417c82c9085d09461528d0c846b0a3c3e04225800e2054003822182a61c5a10cc28f0fd5083e2b887a10c7a3b020fac2fb179506ae30d846e833f10340cf41a79212236c0cfc455150905de2348d490ead04ee1c284ec81f710345e440ed872e250a060cc791dad0246580836680bf06d45cb401582c21d1a003c00702aa017c00a874702c2001e00380150122367407680c10f8a04ec07d8dae8277187c6d040fb84c2005402f8c050c123254152829d0d8e042c65288fc818303b40488015000e030402f82611a3e33ec0858115054a23f47678dae81db024407640c180be005440e809182a6024400a805f16ca1c7a048c091018203ec00a800700be04ec4718261122e067c08a8d1f054205dc3e2419f800e00546ce805f1cae343a09dc015000e36bc224856300be245c6ce857108aa33bc40587c481f7054c06040ed802a067a060c015033e024400a805f0f2e35a462d81db01f61e52048c01500be2074048801500be030411082610ed60a9c63b8855106e15fc421810b0506213464984010ae203b2060c05f002a1c7a048c01500be207402f8007002a06140608153012103066f6857f099a145c4ef8b5681230a9c04884cd1da603040d083b1169d0246130857f0916315409d4015802a027404880090032001c2af80f5034e07d4631805d03560924663825883eb001c07a80150abe2d6c13f41a7802a03d4003868a802b0d9400a418d91f228cc25d417783b603ee2808630802b05dc00389a9002a318c07d818d11b20b64480822511cd06362be858d07fe318c2b0824d141e052c156815d01fe02b465c820f031a0b640d385fb0c4a37a454189c6831b25a44a9896b04a2086207dc235031a00540bb82d90afa16341ff84f918c603ec47584850ade07d4472869f0e7908d60c6801513522354631856111ba008c4628dc30e6d063600a8b6502ed00564d48177046a03d41408015031a103414380fb11dd0a1e2068286831b2354470839f0ae211546278d4f030f13f406788de802b001c157840d002a061c0c687da855f001c3dc40fb88aa0b6407d8cf28523140c3e686430e96149a143c2d91bc20e7c2ef8ae9062905de0bb827f935209fa140c8d9162a239a13fc80d162a203a13bc2d90f71098e72883b084a315bc2b88956834f0b641eb4177800e31c407f81a7054e318c67480ab02ed069e0038ab5099e0a9c63880ff02ba09fc0d382b882ef15f42b0817704fd06ee5a081bb153d092659f86b5152908d655a8007099d044624881110d6215b403e8c1684431dac085805f10aa1c7c432886118ee356c281884d0dae187a10cc5051c9107d61e08dbe83e30b640fa418b8aea37a46aa8ec080470b5c5fb8e3a800f3bac003816100be008c0034129898a2e94258850f00c3053458d4053877e100c2a44007800e014c03080f598e215f413082a71bfd01866ba805f00c22d9462d84cb0a2e277c20e8ccb17d101866ba805f1d72332c03088611086039e16c80f481bb0e7c52640c7873e11a4324852480c3107466584cb12fe25744bc8129018d01661d882e101cd014e02f800700c23ad406e881d0492062c02c85fb00a6244a0c6c1f1188d03d62428f2080b315fc0d184c51de2096c02c805b031a143c28880f5015907ae2258083014207545e640dd85b2238a030c00700c20b4c06e82d9101a1cdc6708c5906fa0dea0d2c1a509fd074e22a8df6832b00dc2df40c7999610744b7895d12f20bc41cf8add179a031c5ee41918ada074a030c00703d6037410c8ce5032206542428a830c4e18842fe806111ce1c9462342198ac235ac3a241f5881a15bc79441f18bee) (ReplayFast.packedGroup 6 0x13dc21e832b1cf6357c60e8cd309d6046408b85590a1a29c463c842f00ea0b7a020c3d700f613dc0fb8219008224e421e809b04620954120892518f20e9408b8427141a10ca118c07b09ee07dc10c843d07ae010449c809b0a76150411884270b8231e2213c1171d52364a118c3ad087a28041178433022e31e2020c4f700f607dc10c83d7087a131426482310c4616641298da31d3a154414d82a9008108c60fb83d7046221d42134231898a13dc03d8219087a110c1d483a5075a14dc297809b18061d3408b823118f1110e27b83671722249210cc115043233da214c6891891109e03d84c910390fd6680842e87af07dc21e84f7005610ac68b41f78c4610f427b81f7065601ec1eb85990aa220c40f48e65151e20441938551151e1544418800d03d201ac63c82e71d5e3b5a1ebc42b005507de27b843d0b3213dc21e854f1b2610bc0fb83d71c1907de2a7843d085e364c0fb83d787523bb20fbc54f1a8e01ec21e84f7018302f4492407b89ee10f421380c11b46166478c801103ee0824101807b03c224fc63c853c83ef030427b843d0b323c643a186231b46109c19e83f503c207dc1eb43f58022154478c844f09ee081414d807b054a280429e853b07260ea41d28c0304960fd426287c887eb3a0443a83a70ade2d9c48340c1884e13dc21e842b064603042cc855100222a3c14e82a1140601ec1d683f48183109c1938323085601b421e84f7003a002c1348b13151e0a8450185b703c201ec10480c100160ff2213c43d1a36109c21e842f0a9e13dc2cc44278e8600aa1fac4f7040a082476b81e307e90636280844b09f60632210ce1f0c7a108211ac2351151107e28980ce829317d460285fb0c5e140c2cf826d094d028608a81490141104e0f082a9053d102e00389e08227044c632418385e21dba05fc4f1017e060a1f9c3f30b6501f603e8204880b101411581370569101620281a91c5d10163e48e2b03590ff64db8e7c87f7001c44582890f9e0ff446c8e39105e05c41fd89668803387c302852687fb25bc003828b11150b1671c82c487f725b43408968840308043f243f38a0614043f743e788f63b2a1f2cbe308b5063624380831bb20e4c0c643db8ac235aa1ebcc791c190eee00385810f610ed62018352874f0e9c12843af800e34221d3c1530f210e760f0820486e733ec0f38f0d085a1b0c14f8389183e0f921b5c4f503ce3c342168389175e307c691434989ea33ec0f3855b096d046608c8e9483570d243ef87eb0fae11541b581ab0ce50d263f587df0fae0ffc20487ed069239ac71587e686d735ec6718e6b0fd213f406787e686931f5c3ef86730c3611546b242f78696305423283b115f60b841398deb1a7507ae17b8ac482372aec030c34903d50056698828d05c234c42418597088a0054025811b00c10a6600385f8802b120c2cb828d1a62005408d82e100c1046e0e48e830c05018656281ef19a9005600a806102c20a12030c0610b21028e051829880c3120c0f785311a620a341708439088a165c06880c301760174104814d001a00240058a710b1a155c08d4015802a14c42c88483088a34c400a8531051a0b840df838d0d0a018200ac483088a165c2a084c900290d960038a1086c711543258ce286af0a2c3ee4353800e0fcc4784265870209920bac19902ea39ba18ecd8100420c721a7c00707b5024e1a9809286930c441848b9c84732c6411c4339883e116a198c07f1b710c564a58757129d0b7e7068ea708b90b7620d8dc50b2215ec26742cb8786115c66c42c98a0a1362162c6d50992041c28c4171899231f201bc4f103ce093468182c316c62db4166803702e2099c6228b1713221c8c6fd42b389ea2c7c0d485ba855f2a7454d8311060a2a62156c0071b8d0a1600387c88507160443a42779d76160430e4275800e21d212dcac519b62e52128c0071af908d635c873283db07b43ab42259a3e156c5034079887e13cc19585151552368c2a7855908e601e210cc5510541083e61c8cbb193a0d82100c289116107be2558d8a814724c405141eb956e0c1455c41a783522dd410041a59cc20a720a8c2770f81046e0f7811b1061025e04b8cd081eb073410440a1887e386a003ceeb000e03d41b280a102a208d4486415182c203d60d380f50142089400381a5046a23fc474890d18c626a446d8151119a060616a818082a323fc485839f09f6020c2258e7705a631640a88262834f028400381a5046a23fc474890d080e26a40d341a582a603d20d1c8451c260c1c1868bac81eb028400380f5034608d4486857d18c626a42c688e907fe069c47f41a381ea2d9411240f58142001c07a8c6d04323cb463040f581ea001c3c640f5800e03d439f4191887a150a0c7cd2d02ef31a46d641298ada0802050c2250142068c0bb8007032223a409488cd081631bc32c85f71c8a236c2b1884e825305dc00380a11d6a064447482250346102c2b584f902521ddc48484fd05e231bc32f862f094e063c14241a382ee001c0c888e904ea23fa0c8ceb9014105de0508eb5000e24340b080a11d6a001c112899b1d6a001c4e2890d1ace283a07dc4071771037e22a820e814302840b08155000e1cfa050c00701be03ec05089c313b6262c2b389830775028607d80df0142001c1d88ccb00b210740bb82e1131a2554662892882ef))) (q (ReplayFast.packedGroup 6 0x19dc3cd817f0f3d062e0f8858d0b22028426481610aaa018424281530aca08e43ea87e31af2062c31583fb0c4236446f387ca8473132411c80fb0df508e63ce80df0f4907c663880a102c2054c14483410472227c0f880d48473037c39340d5913e201444880231a32220a030c5911c5631c403084c91b2a32740a980171d2e03c41ee8ebd030a035429a82ae81db037c3f440d580c231c42c884c91b2a005c74b815301e20f7461f4079913622ac06f88b480c3018402780a10b1a154c2aa8e2b193a2664178807902c2270c4c180df1796275c62b845b184e03540768bc280f326642038161138501860278c7100c201e4403804f00c231c403c88a101421214169858d0aca154c715845d0932187c3148d791c4622fc27e8cfc80f301842c685650b2231c42648d950472123c507824d09f201e415b8249007e0b341fe42b789921eb407d87ae847338ac2c88c9d18e213246ca8061014212141698561030a126430f8c0508ea08e412482b90f5a0a941578c950a6a306c3d742398b2213246ca8e2b193a061429b82ae80c31644638828900c213246ca8153002e3a5c07883dd0b22132475e86f080c30a24050804f0b1a0e740308cf5054a136416484fd0aa6054c67e879280c3013c0a9871c809f018402782d3014231c40b0850304722a0c30f8621180a19042004239913602bc45540618142140c02782d30b2216342b285551c560ee464e806119ae073402d815305720a942cf866d0ce218842d28a831b9e040c11c82e1056e150c38b42b78b2e0d7c104871684730f84658823905e224a2030c5910772013c21081c502a631c415b80171d2e05847158c9d0ac203c41ee852101f21664587817b00c11086638804f002e3a5c0b080a10a060b4c2c685650ac2054c07883dd05720a942cf85990cda18847168a83073e37044c684f30842270211cc3dd1b2a03f40e384a680c308e4136806082f70d641d84017802e09ca0adc26f04e22e7c6b78b7082931a0444d404f82f631c40a480a1015e013c455815b0e59013e05082f1029214842c88c710ac216e40278df7184a0a9416c845719ea1ff469e87f882f7052429080a10b2231c42b08c25113616e41528cf50ff5052629080a10b2216342aa8e2b02920ee4281817b073e02bc06e84891d3e38b44d5883a877316447158cb282f738ac63883b902f50526050858d0aca155424b816101ba0fec0a4867f1319052617881490806319a253caf104e22bba24bc521014238ac63883b90a0605ea1dcce2b0b2207bc5d780d1070605841dc417b82f6125c5e78bbf06062b7a24bc49717620c24563449786020c3c568417b85f232ec17d817b003e02a455080f704e22c9459b830b166505ee17c82fb0042398a06ec10307c50286715858d0aa615940b084970daa155c253817b0142215c4cb8cf5054a03720bdc99f10be11542038ba119e90286715858d0aae154c2b28161092e1b5425386d50b1a15942a98e2b014233d4152817b073e18fc27e80dd19fa2672253c6e5137e21444e48cf5054a1dfc0bd8157055227344e34497894e16342b28e2b02c21f843d187d901f60e7422a869718e21ecc2a9855709421fbc6f284971ada18ca07dc455141e0a9407d44a782c216342b285530aae38ac63882890d52227445988ad1006115425088bb1b42202c30f88bd180a350450744a1991e00dc4c88cfd187633ea050c1610b1a15547158cb50e32217c41e86950142101c22a839f0762116c5ed4497873a1fbc0bd87e6892b09cc1ee8e96891f15842e284f9049a005623f80150a7912264ad84cf12aa16e41528cf5105911f605780df12f625c406a84850cee258a23dc921004625c223ac1af16ea0ae2239ca8d15b60fdc565446f88de058413a446f800e3b32232c24510ad117645e82f1114106d60da8aad03722d620dac1b50a89111600382891101110e27c84c91d490f6e1d380070b0209421a0c72b08860f6c43e858d113215542ab857b115a28944528341115e1a1c58a83fa888710641fd8b151131109e400858110110fe6203836281bb101c06e4017803a005c5ff8c8487eb001c14788a287cf001c30343418786115c37087570cda1884305834115050e7638281530739069e71b81a687af15ac3b243bb800e1aaa1cec0070f8d0dce06583e6855b0eec156436b800e18e21b4c22f1d550cf61c18c0a864f0f046dd8ef68243048416142df9c6e2ff4681426587b20b8212ac4fd0565090e1b9836a8483001c53c423d800e3822118c0070b0229e210cc7bf000e0a244374203847a0e720fbc0070512230a0cac24d199a2b020b6c9fb0233298c1818a5881e714041b140c18a061d6472f852480f71a2417c8bcb0056116a03cc1a91906080a03ac00707f1005623e8475002901061d382f10fb900ae03d804109ee00ac21e80f3022a01e40ca402b808210f403d802b065601d40b685ad04860302015c041087a13dc03d85ad0056046452081958b321544621411980f6010421e84f70b5a337c060c4f7018239f41b0402b887a13dc01583f4818313dc73e819506d1010621e84f703ee01d4020802b064e290468b404183ee36c421e80c100820eb40538117084e09942194041818231e40fb8075008210f427b833d02320aa414240c189ee10f41b381f700f601d410c80c0823316642a8829a80eb) (q (ReplayFast.packedGroup 6 0x53e06d84e3029e0d1211cc26f1cfd08d62b082768377158464341478b2a164c0a341b98ac220720dac155033f03ac70141918ac2145c4ef8a7a831b141464b418793a214044e94181861a29620bfc9eb13e2127c4fe41778c6a05261e0862c81d303a42458990823b010c38f4107846a2302079c62b0949037673e80dc81db0a2c21340df88da168206cc24f16bd031e0168c7e811f23ac41e80c700561f642b0824501b226743b4808f01da0b0a06cc0c700561f640b8899f132e03644c7804f07fe140434d892b031a1da206cc231018f0e9c003828b1139008e00388db004600ac3dc829911c2031c46e893507fe106c46a83fb073e0d8c07981871019031e01188e10cfe21a2011c8db01b20fec06388dd090a026c471802b0f721b5419683ff0aaa154c46a84550cce037c011819d11be05fc46240d98472238c0158e470f71031e6318298817f122c28540b196220e9a03dcba304da2dda02fcd09141900ae0d982ad02ee02fc01580d500f6318c144800700be226c18f888c80bf02fc01580d500be01ec6318289000e02c440180070ff6067c3fc40b181aa318c02781b3000e093416f8191020e0b8471881b480f702fc01580d500be013c1ff8289000e01ec0588455051e09fc401888f0322060422240b180560a24003889d0292228203dc0bf0056017c06a8289000e02c403d8455056502c645b889b111a0e7c0c08e77100206446a1407b805615ec05f805f01aa013c1ff8289000e031c14380b100f62242063c8a1112606044038191110901ee14481b3000e0a1c06382550ff100ae05f8289000e21c4015887705220a1c4398bd307cd00ae0038289017e119c0158871171a318c439886b080e0bc40cf802307ce219c20c807a805702fc144800710e200ac43b828707ce10641e28cff0e4100ae0038289017e21c4631887310d6008c0158866817f158414481b3000e06ec10c841b1b8a16442aa85650af621ac08e843904b206cc003828910e60bc44388c25017e13841f340bf800e0a244398871090a10e434e81b31ba2351437780d901c20b4c541861f0c52129471181b909fa3ab405f8a98823b001c0dd8289036608644358dc50af621cc17882b708ae15942ab8871047a0f9c1e4811d029a34fa11ec4031e5506ee027841b0512001c0a9872a82ef0a2400381b305e60a1206ac419009d017e02f804f03660abc02f804f0366001c15680d5080e058410040d582c2017c02781b3055a0adc003820108a2035422d8be681ab017c02781b30479017e15b800707fe017c0dd84190836161c14480d5068222aa06ac1b3000e0354267817711360ace4508287110d05de22882b3111a22dc1cf817708d10ace22881b3059e224c1cf80c709fa1fe415980f311210b3e2288d0f1d1e385c45f88850d2a1cc206ac00718c60b3c22883c303660c9c350888f111a008c639887b0c0213dc3108da1187e1fe401b80d4864f001c63182cf162a0c7e0cf88b2859f226c44e888705b212141e08350851f001c449819f117906ee0d981bb00be0ffc11ec4d3000e0a2415b81b3047a0abc2288427141e0a944258bb8837706cc1478289000e105c44a82af162a22e202fc1b3055a017c003828911720c9c02f81bb000e06cc156820118fa061415b82af08a2116c5aa405f856e001c20d8dcd1e3a0b3c02f41bb863e106c6e68f1d00be18743fb82911309017e0d9800700be38dc5ba810703750c7e144831e864f105c44a8b15055d0c7e0d982ad000e0bce0a98732847b001c11e88b0859f0a2422984571131017e02f8b54856f0a2415b8007051e22a402788a70832225c58a8888856f0a24003886c80bf13a45c181c900bd01e60168078835715646fa40af815e2aac24e845f16fe041457a40af800e075c5598c7d073a05840d587af015e1eb20d5c1d7156631f41ce816104da16e40d541f783ee0e72157c2af05120d5a157c00707ea1eb2141c1ff05b20a62124c4c50992094c128423f8f2e14043ca42398b060a62118c41b009d044e4c880e989ea079c11f409b800e16042c1856701360a64118840f18b9026e003812b0892160c2c0828309aa08c41a9840908aa26c463784fd0cc2186c11c8c41077603a4124836b0136044a124c40918de198430d84551882195c2ff89b10cd2086c2b382cf063e3a4462682ef0a0d08e62048c6f0cc2186c2c183c51a5a0daa04ec4f7193101ae035806d013a027c66141ff86ca24320f8c74702561cfa0c5c06d0d7905f60be8042824b210c2c0883a81f715d42bc87b281db07fc09240dd85c20b9c01c8a6681430bcc64e8ac480f30824018878080c32f2c65d8bda809f058403c804f0b1a028403080dd12b6266416c84850aca264c193840d131224dc420819112590376027807900c202842c685530aaa38ac06e816107f611f423d40dd8142013c03c84e102c2067c4e1406180f20184027858d0aaa351469e845b0fee364406e83b101da2b6c5ed830d177503b6076830f06162b5a076cbb506222b0a03cc59109920284638816101f6062c03c82890fae03b43ef418b8b2203ec2c684c902a6154c2ab8e2b1b6e128438b40fb8b1a15540b085910992054c05085650aa6155c7158c71031636dc250818501f607c414487fb05e211542038b49196e2d420f8c289068103ee00984c90df6132424280fb0046) (ReplayFast.packedGroup 6 0x7bc2b0856305a6335420e81610505014e25584d0809300fc024802b002230042b084d10022164c29e85610a12014c15687ec80a715842b182ad0fa6014c3fa40498ac20aba022c59507fe120c59e403f80aa012400881d10ac6015c03289ef190a0b8402285950b2639f401f8021058216b41b3896105762792032c04500ae27d403885610ac60bfc4f889fb099612ac4fe8523000e102c1a7815305b204ac4bf405780e201540d98049008a15840488a39041a01945be8a6b14de132c24e8a530052004467580570b4e170c0cb827101fe2882032c0450122158c1708c8500ca39f401f80210b5a25840788a1681230c1c188830d008a01940488a55020a284a048c56305c2321473e803f0ba600842d6896101d62852032c05500920192038c0450022158c52389ed061a0c1c5218a450ba6289a02ac561008a0154038809109a629ba048c56109a630b2038c56109a627ea02ac56109a628c2024c56100e201542668d97146200442c9816b00910156008809100e201540ec4091800e05ac03885511c1501c6022809100e212bc5378c2d146101c6022809100e238440e08c06812301c44fd81c113d101c60578071008a12bc2598a6f012229ea057c045015e12b470840af8a9a152c2b08cec8123148c045c02b073901c602280111496291c4f684af060e2912037c1450569019600881d0808b048c032804513d228ac1848a2e80cb0044032804500de158465f84d280df27ec53a837f194205b2032c0450ac2132c51840558ac2132a024cb63030901161c98045009227bc03282ed06fe01542b0856303fe0a6424d86270bc60ed418940658a9a152c2b08119149e085418482fd14a901262b1803f165a01244f882e100560cfc1274049811600fc03889f3057a0ddc00889ed165a01bc2ca854d0a9615842b1859305c239f419f8e9d06b616b410289e303b627ec0e0821513d613f40258229081607fc14c8e9f0c62090403283ab0bb60122045c56305c200fc596802b0a9a152c2b0833f06b616c41848a0b14120bf410a40718ac60b041a582e8808b0114037c1850abe00442a6854b0ac2001c0158285055a06f402587ed09a602bc25c83da808b15842b1828300220ae409b80cb008a001c699806f038205ac11581b11ca60dfc056406f802201142a6854b0ac2075c02a837f042901560b0837a808b0b4c2ca8593070601140268f05009501362b085630505012e0088aa4808b01140b08c9e808b15842b181ff05320b6c03a4011808a1584008804b038a352a025c011009603344fd4011808a158402680111b160154531800700de091409282f107b6215a037c56104b20d4a02ac0450ac214c42654011809a012c045804d008a088c0258d330a9a152c2b08563097a27fc4fd838d057e09ec52c801100aa09141414055809627ec062804502960972008c0070a96004412980bf10ea06e2026c04b0a9a152c026805513fe27ec007898680ab01142b08d4a809b011402585611b16134453189fb005a02442998383183d01160258561008a013426889fb14f6031402e800d001e087c17c8a3d14c6127c15683a6809b012c02681c500dd0136022854d0b2601340e78055187214e427380710321015602681cf008a15845318a7b147a127c12883db08c90136022804b0a9a15842c9804d00e2139c61c817f13f60924265404d808a012c2ca85610b260e9c02a820f02fd0116025804d008a022e0e581cf13d101c6003856110ea09140764045809a012c2a585610b2606ec2698011030a022c2dd89e9030a0314038802d028e0112045c04d0ac2134c008808b019b001c080408b830a012c4f4404d809615342a584b91ca6022c02689fa80ab012c2b0856300a90136062805d001e0132045c04b00df070c4fd405585c2248c4f7404b80aa16542c9804b03aa3c7c61c806f011634cc1b0837f047615440f9813c80df01542c98c390b2a012c0ea8f1f06c201bc066808a8097022c2b182e101b6072c514856305c2015406d8b5d16fa022c0e58561061a248c0258a6a81b7158c1708055029e1b2406d414f8116015461c85610b26004412985390db609d440e408b80aa022c0dd85610ac6389411e408b80aa30e42ca8593011609dc0ea408b8116158c17080db830229ba045c055187216542b085630b26134c26880110db6061404581d505c2011602285610ac6207c415882510520f5c41040558ac2036c02a8a6309a600440c28a2a80ab015406d8561060e29bc2698011030a28b202ac0db037600ac02a40db836601540e58a2b060e0c2406d8a6b020a285a06dc30306120c1c0d980551a6608cc2b085630a6e38d427e80db0d8a0cfc2d8814f048a07fc205829912e614a202ac0550ac60464170833f1c220d6c2d88a0a849f0d6c2d88a04819b053c71285610ac6033411ec24f02db0c3c52c40cd9826003c06685950b2614dc5ae894d03aa0554042414f847a34cc0b68537029e38d20b6ca0b0cba05b211ec1cf047a15842b18a0b14c6197412a423d8386073c2a6854b197612e411e84e284ef3c7c1b0425985e20942045c56109a614c45168307061a0c4451585950ac2158c2c98c391e3e0d8452a82590115012e025825982aa107212aca590602093e53a8481083908f60b08344812316542b1859314de27ec17f8a5905c2321478d80330121)))) (q (q (ReplayFast.packedGroup 6 0x3b4416c82ff07f60c0423840798366093427c852103b605a41098d03040a07740e6835f0b962ac42e8823680cb001c381819d19ea04dc0ae8153006e36cc27c8b2300960da40568c7906fe09f40c382e117fa332c20e8bab16d6127c5df4037800e058412b824d09f2283c06f80370a7a150426884ab00c6118403c8447030a068c1ec8494806f032c12680df09f2095c0a98a0f006e018c03c80c50c4601c40bc82a907260a940148db3076632bc76a8d23070613440f1884b0246125403285550ab2137a032c9a1176e0192091c3ff1e4900de06f8db3006d037e50781530e06067409187ff0726346413e81e7054a095c01480df0189048e381819d0296057450782a504ae00a40088db314e201c426d80c50ce21682062cd1900e20044120814704ae00a418c824d090e13e416b878f0bde18d474586e7193501c6062812280230044038404980220122083c011020d0476008811c8377004411f41b9802207da0d0c011040101060088040830700440c1419d80220e9a0cbc0110629016600880588323004438f418d802206820c3c011124506160088eba83030044419417f80221a120b8c011134505b6008899482d70044497414f8022253a0a3c011127904f60088706825f00443a9412b80221e12092c0110f2d048e00889148233004443c410580221f92080c011103903fe00889ce81e300443d340ed80221dba06dc0110e6503360088762818b054c00887948183361401440bf831a061a018c3c5005100b601681c9006232aa008c007002102d6217802881630b8c01440af8786338c424866d0216182c208822480e31e340a981fe806f00dc0384065878e1234032409d813a23bc003886b015e023c33f88e8815f00ac3dd8e3906a5027601587bb06a6318c19686d51cb623a4047856507fe008c24282d91b7e067440784f90d3e1ce2000c0011ac5026e0008cee8123000463a4089800235aa041c0011e1101c60008d3880cb00042f440638002171202dc0011265015e0008c0e80ab00046c7404d8002306a025c0010b3100fe21e8028802300fc008809a807f0d940a98581143500a6000804d005200fc0aa88f3073e23ec1cb8dc3119100fe02688f500aa23ec026803f009601347238e5b11e62394570802280ab013447a88e500aa23dc02b804b009a131c0448d6100462b844794057809a00fa02ac04d01822392026c1530051012e014815306d5012627e85030161011616d8d2b07a900fe01587bc80531c4c39d80290ef61dcc02287751c7200fa022c03f02e21a043bc403f80561bf2014c00705161ca2008c1550255000600081550ac200040b08003800e07c2000c5630ac210742b0856319960004001805b145e00046118a74800700ac00085610ac632241568ee1145d0006022801100060004184830f062200fc01483a914b9004659e80028003000c01f801100020ea459e40018006000401f85610ac60b844f78301124627c465b8c390db611ba008c003007e00442c98c010a7a27d4182830b13e20de44f74003800215842b1800313ee01244f8804d13de0bfc02589f4809b000c02689e90ac600e417382e1190a16b404180f113c9013602680030ac60b844fb8011007e158402a809d083901562b182e1007e16542c9852f06ce0b0473e89e8809b000c4fd4049800200fc00885931bfa11dc0244003800601160268045007e00041d485950716153c61c83e4809b00fc0088593009330040f7853c808b0dcc00040038002000c014830d06060dcc52e40298ac60b84000837300ad000e024804500220c0c522803f02320c3452e852f14ca0844290802b00220c0c52280290005011602285630002158402b804b88ee1072024c04914be158c2b0841d08f20002024c001060e012423c8563060e01242b0841c8093000401f85950a9e29ac1c083a906960f92022c321061e2de2000c001008a058407c80ff0ac2158c1e740458ac600fc02280490002012c02682e101f2284a026c5630ac2011401f83a91d02000407f80f91431012e0268029000e366c015852102ba012c07f80550006082c10887f10d9a29da02ac011061e2922001c0b5000500060248045007e000402a8a7300c629842b08563083a0c0c1d482e114ad018e00385610ac60dfc71282fb083a30e452b86db0752058443a892280ab0004024804506122984712830f14ad00060248045000201540318309143d018e712830f143901560008049008a00fc2b0856300aa288c031841d06060ea41708a1c80030124022803f0022164c097805507de0fdc00380631492297c0008a3b063a179429d40638ac2158c20e83930ac2158c1d4816100ea1bac14c4055808a0154008854d0a9615442b0854f000e0d4c699815d057208d461a837d049501560b0856106a501262b0856313f201244f3805513ee0fbc0388cca80ab048c022404981f22792022c049008a00fc00885930a7a30040f7805513ce03fc4fb405580c603fc5108307143d0126008803f009230042c9853d03de015402b80450ac2158c03289f913ee02444f84065802230042c9853d03de13142b0856300ca0c1c5358a6d012310741fb807182c20d4a032c007002215842b1859314c2297c522812f083a00040a6815f146e08b40d88a5b004237e202bca4f14a60c1c4f74055802200fc60085930a7a) (q (ReplayFast.packedGroup 6 0x5c2020c045088e135401880af02f2041c0208d7107ca1b04024838f092613ac0d882970125012e2658011033a012c62b8339184e026c5e382d305e21a3c0b8404b89960674022804103022f4417886e102e101060bc8052805b0584016801b05f2054c265818d076206740c18bc6805b011401b806a803701141e384910036010420b811f005a0b44132804b008a010400d8491082e047c01683c705a20674278817b031a132c5e38153030500b60228cb705f632ec029809f030213c40164041808a0f1c67f801b0922281c0c8402d831a023200dc2c1008a0f1c4118051005a0ca40ba833903020cbc69a801b033a01040c6818317890106020825309e216a40fd402d805a0ca402283b109e201ae2548190805b01040168161048a34bc16140538062052a020c05302c20674008802b03720abc06e804103a5014e022803701e101260538c6a808b02940418059008a091402940458106037c071801509ea01640f38049014a001c06d857302fe0334290864f00d60a94155859f0cda18842fb80970022107c0228d77025d038e0b080a481bf030405280c5805a020a060c059024902be0bc84f3032a061c2ac86c0814b02bc041409584723252043cc47021a2fb200ac015015e00b40dd8081825603b41cf83f880e704f4031406b83ce0a6c13382691e1a10b41c4829f09ea01ac0398095022e021c040818a810f021c00780a4812b079c14d82691e1a10b41c4829f09ea037c3658c1f02f2348a039c1e7053609a414f842d012a01cc3658175152d02be00a8002813700fc0bc8360812304cc365408380b2064203ecae5060e2a0203cc07914fa0c445714079860a0c2453f407780ee2ce41888a9080ef0c141848a9280db01b40c3407582e6120a038ca8f06e901660a98101002b0554044801100ee01c403a815d022a0164016801502fa0a7c6f9829d03b607842ae85570ab6061c0148317058e113c2f98cf1033a18dc08c84df0ce215cc6904059802201dc038848700ea057408a80790ed6212c03e82a500b204ec0c3844f077a1a8a02cc07d00ea045403c815700da092c1c380b100b101f603c8075022a0a742ae819a80f301d40ae81151dde012c03c829f053a07842ae818700520e1c582407980ee01d40ae8115054a01e40f181f90526049c0d28137010604ec0c3846302ca058c03e408380e20c5c38a819d0afe02447278337018201f60718c3c80f30a94038815d022a0a842ae85570ab609840c38029062e0b1c0a28ccf0e2a08ac260819c80ef01d40ae809a80eb01dc03c807503ce089468f829f00da156c00a8113081501d60448077002201c403e802d002a2164041831900e9020e14f81db1be6121c678811902ee008a03ec071011201e40088487018901e6044807d00e201e40a389af02d901e60388011090e1b740b586dd0a420f0c2b88d9900f101f6290807709ea079c68f806b053e01242ad8261022629e4057809c80ef042c041807701fe03a40158105048a02240a3810f00e213d40f382c300fa2af2087c181084903a612080778106042c008807700e2121c0448071018a1b74280884902d503160a78319024605c203bc00708a6043c08584f503ce03142168f0d062e13f468586110ce616742b78573033a046403b80de818b020c0448007021e031403a814918620482062c2a500d200440748113033a03142dc81b88293102c04d86dd00e1020e085802d010601d40168015002209040d18071090e0684306860f0c6e36ac0ed829b10b2098414c81490231068e229801515aa10b4786819d062e13f42b78e411a15068618c8d0b12fa05b20cdc15d0826055c0c389a700510516150829f028a0a5209dc11502ba0622069c0d30d95027e0548099013e04ea078c02b01e1052e0a580b4832f00c40a583e0832b00fc0bc8188805310c40144189886600a20c3c43500510616191802882f30cac0144117822e00a20bac333005105ce22c802882d310ac0144115822a00a20b2c3cb0051058e1e6802882bb10fc014414b887600a209ec4390051048e2b882ca81d3330407440d982e6036208fc49103c903be01580ee8223001c20240df9982107a06ec007034103660cd8174818f111c214400183fa0002062c0690221025e0088521033a058c1214079829e11546718d7b032e13f4067807080cb105c5ff4053805604f200ac02d026e00540038c30802b00540168002802b369400a82a5005a13e4029822f044e0ac4101853f0d6e01f408f8c45031200444b284c5003e067470282c900e1014e6d2802d075e2c1200ac015026e00b4065816500a6089c6e9809680a7001c15a401589f20054031402d82c2054c032802d006e093427c807905c2031420e8052818b00dc03c8187002213e40628071090e031c789819509fa076c4af84dc818f283c297806509a201e401b84f90096113412680cb1a463b2c1a682a703520a5c21b8555079606aa062c07909f20194025824d18fa134436d875b0c8d01e627c8065018e00b412680c500a601e427c835d0095031e01b824d09f2037400782cd195203641af8062805b13e401680c6818b00dc20e4079840a0eb41d28a3f141d014e29e854100a60342032c037002236cc12684f919ea054c0ae8c7d0e0604dc0ce80650a7a13f418d8a7100e215bc6a880630c2e18ac71184a300f2) (ReplayFast.packedGroup 6 0x344010801d003200340678f1b021e016a01bc02101320bd406480bd003a006406f811d025200dc010809905ea030c06580d1001a0b940ac8088823b047406180c917fa199208ec0cf0116108a08cc02f05b20b54057401380261f0208bc0130f850456009877080bf004c02f40038886000a089c0130431044617b8002821f0cec001410d9b8a000a085c0131a11041e0098e8c820b004c61041019a0a000a07fce85000503e636a800281eb24d400140f3802634fa078ce99000503b6009874081d3004c10b40e380261d1206fcc7100050376009866281b7162400140d98836000a06ac5910005033e2bd8002819b132400140c780261ea2062c01312010276009809c8183004c3db40bf8026233a05dc01311a102be00988cc814f004c37a40a580261cfa04fc0131215026e00988fe812f004c15a409580262422049c0131221022e2638002810f004c4394083802621c2040c01310ed01ee009879880df004c40b406b802621ba02cc0131209008e20c8002800b004c011800500d60272011c0030026001420c802308360ffc2bd80591282086202cc013013a001c015806f077e0162037c013000615ec4a087a8800b000c7158013000601bc0038005009202745e182f110e602045bb807b0b210206004800704da09c45d18b2f028239ca002c013000a008a03dc08100de07045a64005802602040378005000e02740418bc305e221cc043808b17be147461d822d00f5022e009800710e602741df808b174602345bb8271108e05bc480844f08ae04f4241408d802603646b7408b800e166c1378bdb165e050c65e8afe810f004c00380ab1a122e8c137826d165e2ddc6b8827917fa0a8a041c0131b1632dc17d8bdf17b634244d94081802601bc002802b000e1f0c3d4839d0222140c5bb8bdf04e209b45978ba3028219aa037c003002601bc2bd89351b8a0864203809c80df01bc0098003013a100c0118009080e001c18482f107e224046e281390aaa39cc1f08103151501be0018013013a100c01180090092001400380811a0a04e42278e73164e01bc43b86e110e501be009800704e209bc5b78b9d045601ba040c013080e241447f886f120237dc2b98503090a0fa433e406d8006004c16e8218800b004c001802b000e318c04e806b0daa1f0c3e087a901f61214178806d080e100c10c80230792012407c8b2707d609c400280f280db004c04e87c305e22f0c64e804902a22eca035c0030026001c1ff84190836008c1df806b10e223fc02cc05908aa1852035c3bf05b2311c2fd85f50bc22fb4034c013000e240402c887280a302fc16c8976809f008454b81e3053500ce054809901560e04019404b8b16000a024c009193a317a022c003082a0a3417b8052807f0bc42678bcc806f004c38540359c7e000a017c023002700bc01b801300d60fea009c04b02a6004c3b680030026012c0a9804f07fe0efc01a845508d6185c2fb8c4705b21e2a01ac003000e00dc024804f07fe270c45789c907a615dc2fa4013808a00dc0d98153007e014401a8012807f011401b81b302a6004c0018049011e140c0368041009e0ffc03480350db21a6c01f892880db000c027803707fe0b5416c8051131a24a4110818f007d01460018045006e012402783ff00a226fc11089ab1a990146001804f07fe0a04028406b8006012c017804902a6013c1ff87610eba0a043aa406982a60e7c38880030092054c02783ff010e1c62028c15302620112025c003000e0b14022403f807e150a022c15300561bec015802f02a61be40158153008a000c2fa83bf00a2012c02783ff00b317fc602845501290146001804b005600bc1188049009e0ffc3f083fb077e0f4c2fa85770fbd012e0158153000e1bca022c003009e0ffc0224049800638e4631808b000638e40a9802f0056012402580350df1012e001802b1c72054c11886fe8093000c71c815300561c02022cc4705b21c02020c56f0ae2023a01dcc63000500de1188002806b000c1cf804f07fe3852019c5bd00a500be06a8002805b0e7c5b4401b951209bc55b400f8006130c17d40098006164400184470b2e26a400d802d099216342aa8009001e0b941ee8273059a1b7c74b402d8d5e000c00d858d0aaa003c1ee89a90892111c2cb82731d2e02ec66b80f48037000c224804f0e15003e6a283df1be2364400d802d0006164449a800f017607340e78246805b000c36a83b080370f7c6a28d9107c637c4004801b000630442cb804f0b2200b43c08208805b14dc1db401b9a8a0f8c6f880030b1a15ec081800f8006013c71980d080171634001400980061bbc2208597001a002400580c7001e013c01983e3005e00ec01a801b048e081c60982f505f2087401680990b12131c12f403380061bbc01983dd001600dc2c6403d978a2f6c1848ad6806f000c2be8e96805b000c2c7857b0141006e001800f007a00ec01a80d1048e0ec429b858904b5005660c8002802301a4036400380b2000c0b0808300b203140088015019e13f404080c0802b020c0628014802301140088161003600dc08e401b82c2004402c8191002b005406040118036067417c802d09e613c4008816109960ec40c68bc705e205ac0b882d70d1d00b6022802d0c46001c016816100360be42658011033a012c020818106722f4417882ff03da))) (q (q (ReplayFast.packedGroup 6 0x354007800b00260bc42ab8017001200bc20182d9003a2eac2278d3105c1002600c800900c500765e5807100e5005e00d809d05e2044c20384551796005c231813f0539006600080150036003404e801905f600fa00dc02b022d0066000801d01390036000809d0056005400680ab021600641a4851707e6006c00ec40700d9006e0158001174e2e0413680c68033042c000809d00560034031800b002600242ab802f053a33ec20182d9077e35c41e88b0f0f69003600a80010032001c03381ad035e00340274019800e000400a81a6802700ac0094005805a0ec400240178216017c0fa401181260e7c0624001800e004407a80f9002e041c00c82d30002145c296801c800300641698011002e041c08580f900020df41d88ce100860ec4225837d013213cc2738e2104c6124c03f40018032004400b8107000203d407c8005003a006c69a8325006d007600081190031006e16985c9004900660088017020e000407c810b015603d400c801b072601641cb839f017600741c2838d071616bc5cd81051e361a9432981b11c9500760088017020e03e400d80f5000201641cb839f0176112c1c98019021602ac028801d09fa145c1c48d370a5a13cc2d78db9007237bc0c480410db1007600e83870b5e04542798e21066100761c88b9b05c20b0437b818508a600f200dc019002e000407c80f500b211c430b85f7013a311c01740198002023200bc00b0aae0044085800102aa006400b82e10746007414e401982aa0354000809d00b600bc008810b00320b6416a801b038e03f458780828037004400080f5003e03441d180ae80330064000809d00b62be200cc001036a040c00585570aaa004405480f501f2055400f80d1185211fc1be80b501a6006a000c009000e000401a855507c20f7c08180208003001c01480110216006400080d5004e065c0848339038e027458783ed0d21009e0728106804300440148109015200d42ab801701ca006c00e86cb0065006e00880a901e50066003800101ea023c043400181ea0124004801106da026407c801900420e4c188801b000e0274085802900d600d40aa833d0aaa0f841ef86ef002e040c00e811b15122b4403b821b008e0e841cd80b30172221403c8aaf0002021200dc0d50032008418880f500920044135810b005212d40e3801a8043006406a80f50092004405580f9000a30a4010826b021600a425a81c70362006c187809d014601ac13783a315f62c82010c00701f202040038011000a00cc07a8087013a115c370401981ea012400880f9000e042c5cf8019000a30a41c18bcb0b362f3a00cc0f50092004400c80e515f900661c98007015200a40308b2902162e7c1b68107021a0cf42aa8bcf1e0e086c08180e11596007405b80471675004606a80f501f206cc003805d004200240248029003205540a6810d02be15542a98f0707be040c0188045002203740568005009a2ca40308acb016e014c0b483551676009c03e405380922b2c0048011015a082c0d98bc100a601940cc81e9106a2dc45c381cb0b9a2e4a029c36f00120f7c0248ce700fa03bc1a1812d110221fc2dc8884809b002400883df008a0274783810302aa0c1c1b8808f05de01540b48ad3009a339c5408343017d013610581b3067e01940ef81670332179c0c98aa6806300241ba8101009a1b4a00cc0d501ea0084024805d000e03e41bd8e4d000a01a45e5801908ae027200cc009006202c40298cff0fe60064074406980520124183809d08e6040c0e689b5032d00a60048e548043017400380f501f20bec014806900420e4c065837b18520d1c0aa814d021a155404e802f05e2018439682d917560c4c08885df1a4a02d2030cb2904de09c45cf8b710456025a010c06901f203d4003805d00520bec010808f1652056c07c80f5000e01a4002808f00ba00a417d807502aa01840818afc811f0bc404e40759c9a01d445088af05e211545e54075873e0fec44c80e7115501a602e80f5011e025401782d9077e01d462380690be901d607a815501d90186084819f01a100a617d80fd026a035c6b880f7002e03441c980cb18520d1c0148061013a115c5dd4061813a00bc16c806105e20252030c45700c1017600380f501f2017409a8074811b016c04e4075813a100c03580ff005d017600380f501f20174002830b06220c1404e840305f600bc004806b02aa0534086815f020215542a983751e0e004408180e3015a02341058a890202113c1cc83950742011c5488169015a023403a887f11662ffc28181e915a2334c28b408d9512006c138822b154501d654481ed010e006c138808d154501ae203805980b201ac062867f0135017604e80f906f604342aa80cb068e20e4201802f009a0f7a02dc403005d01361ac804c804300840db805080ab061c02a82ea803f037c17c801f01d63a5a028cf1b0032003406881bf00ba308c0e3833501a206fc00281c7019a073c28b803700a22e3c5df8bab16d6127c04940518a2e0c145d889770806027201bc51705fe0c2c0288bce803b02a43c1809100e9005600a808b01b61aba00cc02101320bd406180cb006e016c0f5801d0032003405085a301e100de06580c301a200dc78d403d807a02f4566830515b502f618886a6806f016c06580c301a200dc010800d136e133a02dc0cb0186) (ReplayFast.packedGroup 2 0x3444376839305e2000c037400f805e003601180008017033c002808b009500160158009001600ec1ce800501120032005c00d001200ac00d809d05e203ec0448001013a008c017811307fe002c16a8f26801b00ac053400981b200060048001005601ea005c02b018100260038001002a0274006801b0032)) (q (ReplayFast.packedGroup 1 0x115414082f11e56027a002c0c509c2026a001c00f001600040208009001a00141ff809d00060314073809a8007000c16c811909ee015c052400388aa) (ReplayFast.packedGroup 0 0x1c04e80090006003c005804100020ffc002800d0022025416c8d10801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23661 : (runProg 6 (evenMask 217) (s23661,get4 s23661 0) p23661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h114 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u90 := (R u26 Z1288 26)
  have u25 := (R u30 (R u28 (R u26 Z1289 26) 28) 30)
  have u18 := (R u30 (R u28 (R u26 Z1299 26) 28) 30)
  have u10 := (R u30 (R u28 (R u26 Z1300 26) 28) 30)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23661 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5216 u22 22) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),(R Z6046 u18 18),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2243,Z3718⟩,⟨⟨Z292,Z5459,Z292,Z292⟩,⟨(R Z1389 u92 92),Z6727,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u80 Z2498 80),(R Z4102 u14 14)⟩,⟨⟨(R u76 Z581 76),(R Z5633 u32 32),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u36 Z1820 36),(R Z7164 u10 10),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u63 Z2827 63),(R (R Z4915 u14 14) u114 114)⟩,⟨⟨Z902,(R Z5789 u107 107),Z902,Z902⟩,⟨(R u71 Z2012 71),Z7629,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3069 u107 107) u127 127),(R Z5038 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5259 u22 22) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z6214,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2316 u46 46) u61 61),Z3776⟩,⟨⟨(R u71 Z327 71),(R Z5478 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6810,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R Z2634 u52 52),Z4332⟩,⟨⟨Z687,Z5714,Z687,Z687⟩,⟨Z1898,Z7265,Z1898,Z1898⟩,Z2878,(R (R Z4953 u14 14) u32 32)⟩,⟨⟨Z950,(R Z5812 u107 107),Z950,Z950⟩,⟨(R u36 Z2049 36),Z7779,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5066 u22 22)⟩⟩,⟨⟨⟨Z87,(R (R Z5282 u22 22) u107 107),Z87,Z87⟩,⟨Z1215,Z6474,Z1215,Z1215⟩,(R u126 Z2386 126),Z3827⟩,⟨⟨(R u71 Z364 71),Z5504,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),Z6859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2665,(R Z4458 u32 32)⟩,⟨⟨(R u71 Z748 71),(R Z5739 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1925,(R Z7519 u18 18),Z1925,Z1925⟩,(R Z2930 u128 128),(R (R Z4986 u14 14) u32 32)⟩,⟨⟨Z1000,(R Z5839 u114 114),Z1000,Z1000⟩,⟨(R u57 Z2089 57),Z7819,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,(R (R Z5121 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5305 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6642,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2451 u127 127),Z3863⟩,⟨⟨(R u76 Z470 76),(R Z5614 u32 32),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6881 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R Z2744 u54 54) u61 61),(R Z4650 u114 114)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5764,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1971,Z7601,Z1971,Z1971⟩,(R u126 (R u121 Z2992 121) 126),(R Z5018 u14 14)⟩,⟨⟨(R u93 Z1051 93),Z5869,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2185,(R Z7846 u52 52),Z2185,Z2185⟩,Z3656,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5220 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),Z6086,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2248,Z3733⟩,⟨⟨Z296,Z5465,Z296,Z296⟩,⟨(R u28 (R u26 Z1396 26) 28),Z6757,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R u57 Z2518 57),(R Z4138 u32 32)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5638 u32 32) u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u36 Z1827 36),(R (R Z7172 u10 10) u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2852,(R (R Z4922 u14 14) u22 22)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5793 u107 107),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u71 Z2019 71),Z7679,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3118 u128 128),(R (R Z5043 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5264 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R Z6370 u18 18),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2330,Z3784⟩,⟨⟨(R u71 Z331 71),Z5486,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1581 93),Z6815,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2644,Z4352⟩,⟨⟨Z705,(R (R Z5719 u107 107) u114 114),Z705,Z705⟩,⟨Z1903,Z7274,Z1903,Z1903⟩,(R (R Z2903 u52 52) u64 64),(R Z4958 u14 14)⟩,⟨⟨Z964,Z5819,Z964,Z964⟩,⟨Z2070,Z7798,Z2070,Z2070⟩,Z3353,(R Z5089 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5287 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1221,Z6518,Z1221,Z1221⟩,(R u126 Z2393 126),Z3831⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5600 u32 32),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z1700 65),Z6864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2710,(R Z4554 u107 107)⟩,⟨⟨(R u80 Z787 80),Z5744,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7548 u18 18),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z5002 u14 14)⟩,⟨⟨Z1008,Z5844,Z1008,Z1008⟩,⟨(R u121 Z2119 121),Z7826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3517,(R Z5125 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5433 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6666 u52 52),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2475 u46 46) u64 64),Z3880⟩,⟨⟨Z484,(R (R (R Z5619 u32 32) u107 107) u114 114),Z484,Z484⟩,⟨(R Z1763 u114 114),Z7031,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2767 u125 125),Z4662⟩,⟨⟨(R u1 Z823 1),Z5769,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,Z7607,Z1975,Z1975⟩,(R u57 Z3020 57),(R (R Z5024 u14 14) u107 107)⟩,⟨⟨(R u93 Z1060 93),(R Z5974 u18 18),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2190,(R Z7851 u52 52),Z2190,Z2190⟩,Z3668,(R Z5179 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5239 u22 22) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),(R Z6134 u10 10),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u36 Z2256 36),Z3739⟩,⟨⟨(R u71 Z318 71),Z5469,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z6772,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,(R u121 Z2550 121),Z4162⟩,⟨⟨(R u93 Z631 93),(R Z5644 u32 32),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1836 36),Z7224,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2858,(R (R (R Z4928 u14 14) u22 22) u107 107)⟩,⟨⟨Z938,(R Z5798 u107 107),Z938,Z938⟩,⟨Z2024,Z7713,Z2024,Z2024⟩,(R (R Z3123 u92 92) u128 128),(R Z5049 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5271 u22 22) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1177,(R (R Z6394 u18 18) u52 52),Z1177,Z1177⟩,(R Z2344 u125 125),Z3801⟩,⟨⟨(R u7 Z337 7),Z5492,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1590 93),Z6834,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2655,(R (R Z4434 u32 32) u107 107)⟩,⟨⟨(R u7 Z725 7),Z5725,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1911,Z7284,Z1911,Z1911⟩,Z2911,(R Z4963 u14 14)⟩,⟨⟨Z969,(R Z5824 u114 114),Z969,Z969⟩,⟨(R Z2077 u100 100),Z7802,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3375,(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5293 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1225,Z6606,Z1225,Z1225⟩,Z2402,Z3839⟩,⟨⟨(R u65 Z415 65),(R Z5605 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1706,Z6868,Z1706,Z1706⟩,(R (R Z2716 u100 100) u114 114),Z4574⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5753 u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1955,(R Z7561 u18 18),Z1955,Z1955⟩,(R u121 Z2953 121),(R Z5009 u14 14)⟩,⟨⟨(R Z1017 u92 92),(R Z5853 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7830 u52 52),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3546,Z5154⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5437 u32 32) u114 114),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u28 Z1349 28),Z6686,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3884⟩,⟨⟨(R u76 Z520 76),(R (R Z5623 u32 32) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u36 Z1773 36),(R Z7100 u10 10),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u126 Z2800 126),(R (R Z4904 u14 14) u22 22)⟩,⟨⟨(R u65 Z847 65),(R Z5776 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),Z7614,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 (R u57 Z3030 57) 63),(R Z5029 u14 14)⟩,⟨⟨Z1103,Z6002,Z1103,Z1103⟩,Z2198,Z3675,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5243 u22 22) u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R Z6154 u10 10),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u76 Z2284 76),Z3760⟩,⟨⟨(R u71 Z322 71),(R Z5474 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1490 93),(R Z6799 u18 18),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R Z4204 u22 22) u32 32)⟩,⟨⟨(R u93 Z644 93),(R Z5708 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1879,Z7261,Z1879,Z1879⟩,(R Z2873 u127 127),(R (R Z4932 u14 14) u22 22)⟩,⟨⟨Z944,(R (R Z5804 u107 107) u114 114),Z944,Z944⟩,⟨(R u36 Z2042 36),(R Z7732 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5060 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5277 u22 22) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1207 u32 32),Z6430,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u126 Z2377 126),Z3808⟩,⟨⟨(R u7 Z344 7),(R Z5497 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6851,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2661,(R (R Z4446 u32 32) u114 114)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5730,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1921,Z7378,Z1921,Z1921⟩,(R Z2925 u128 128),(R (R (R Z4982 u14 14) u32 32) u107 107)⟩,⟨⟨(R u28 Z978 28),Z5832,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2081 u100 100),Z7811,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3422,(R Z5117 u32 32)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5299 u22 22) u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1229,(R Z6622 u52 52),Z1229,Z1229⟩,Z2429,Z3859⟩,⟨⟨(R u65 Z430 65),(R Z5610 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u36 Z1726 36),(R Z6876 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2735,(R Z4602 u107 107)⟩,⟨⟨(R u80 Z799 80),(R Z5757 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1962,Z7580,Z1962,Z1962⟩,(R u121 Z2961 121),(R Z5014 u14 14)⟩,⟨⟨(R Z1022 u92 92),(R Z5858 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2173,(R Z7842 u52 52),Z2173,Z2173⟩,Z3585,(R Z5160 u107 107)⟩⟩,⟨⟨⟨Z288,(R Z5441 u32 32),Z288,Z288⟩,⟨Z1381,Z6706,Z1381,Z1381⟩,(R u80 Z2487 80),(R Z4077 u14 14)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5628 u32 32),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7148 u10 10),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u126 Z2813 126),(R Z4911 u14 14)⟩,⟨⟨(R u65 Z854 65),Z5781,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z7624,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3034 57),(R Z5033 u14 14)⟩,⟨⟨Z1112,Z6018,Z1112,Z1112⟩,Z2210,Z3710,(R Z5212 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5217 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),Z6070,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u36 Z2244 36),Z3719⟩,⟨⟨Z293,Z5460,Z293,Z293⟩,⟨(R Z1390 u92 92),(R Z6740 u10 10),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2501 u128 128),(R Z4114 u14 14)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5634 u32 32),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u36 Z1822 36),(R (R Z7165 u10 10) u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z2830 63),(R Z4917 u14 14)⟩,⟨⟨(R Z911 u90 90),(R (R Z5790 u107 107) u114 114),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u71 Z2013 71),(R Z7630 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071,(R Z5039 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5260 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),Z6218,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2318 u46 46) u61 61),Z3778⟩,⟨⟨(R u71 Z328 71),(R Z5479 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6811,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2635 u52 52),(R Z4334 u107 107)⟩,⟨⟨(R u80 Z689 80),Z5715,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1899,Z7267,Z1899,Z1899⟩,Z2888,(R Z4955 u14 14)⟩,⟨⟨Z952,(R Z5814 u107 107),Z952,Z952⟩,⟨Z2058,Z7787,Z2058,Z2058⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5068 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z5283 u22 22) u107 107),Z88,Z88⟩,⟨Z1217,Z6502,Z1217,Z1217⟩,(R u126 Z2388 126),Z3828⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5506,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u65 Z1694 65),Z6860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2697,(R Z4462 u32 32)⟩,⟨⟨(R u71 Z749 71),(R Z5740 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1928,(R Z7539 u18 18),Z1928,Z1928⟩,(R u57 Z2939 57),(R (R Z4987 u14 14) u32 32)⟩,⟨⟨Z1002,(R Z5840 u114 114),Z1002,Z1002⟩,⟨(R u57 Z2095 57),Z7823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498,(R Z5122 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5308 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6646 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2452 u107 107) u127 127),Z3866⟩,⟨⟨(R u76 Z477 76),(R Z5615 u32 32),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1760 u100 100),Z7017,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2761,Z4654⟩,⟨⟨(R u80 Z804 80),Z5765,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1972,Z7602,Z1972,Z1972⟩,(R u126 (R u121 Z2997 121) 126),(R Z5019 u14 14)⟩,⟨⟨(R u93 Z1054 93),Z5954,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2186,Z7847,Z2186,Z2186⟩,Z3658,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5236 u22 22) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z6094 u52 52),Z1129,Z1129⟩,(R u36 Z2250 36),Z3735⟩,⟨⟨Z297,Z5466,Z297,Z297⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6759,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R u121 Z2544 121),(R Z4140 u32 32)⟩,⟨⟨Z599,(R (R Z5640 u32 32) u114 114),Z599,Z599⟩,⟨(R u36 Z1829 36),(R Z7207 u18 18),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2854,(R (R (R Z4924 u14 14) u22 22) u32 32)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5794 u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2021 71),Z7705,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3119 u92 92) u128 128),(R (R Z5044 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5266 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z6374 u18 18),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2336,Z3786⟩,⟨⟨(R u71 Z332 71),(R Z5488 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1582 93),(R Z6816 u52 52),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2645,Z4358⟩,⟨⟨(R u7 Z716 7),(R Z5720 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,Z7275,Z1905,Z1905⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4959 u14 14)⟩,⟨⟨Z966,Z5820,Z966,Z966⟩,⟨Z2071,Z7799,Z2071,Z2071⟩,Z3355,Z5092⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5288 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R Z6526 u52 52),Z1222,Z1222⟩,(R u126 Z2394 126),Z3833⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5601 u32 32),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1701 65),Z6865,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2713 u100 100) u114 114),Z4562⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5745,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1951,(R (R Z7550 u18 18) u52 52),Z1951,Z1951⟩,(R u121 Z2949 121),(R (R Z5006 u14 14) u114 114)⟩,⟨⟨Z1009,Z5845,Z1009,Z1009⟩,⟨(R u121 Z2126 121),Z7827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3519,Z5141⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5434 u32 32) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z6674,Z1341,Z1341⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3881⟩,⟨⟨(R Z491 u90 90),(R (R Z5620 u32 32) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7032 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2769 u125 125),Z4666⟩,⟨⟨(R u65 Z840 65),Z5770,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1976,Z7608,Z1976,Z1976⟩,(R u57 Z3021 57),(R (R Z5025 u14 14) u107 107)⟩,⟨⟨(R u93 Z1064 93),Z5978,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2193,(R Z7852 u52 52),Z2193,Z2193⟩,Z3670,(R Z5180 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5240 u22 22) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R Z6138 u10 10),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2259 36),Z3756⟩,⟨⟨(R u71 Z319 71),Z5470,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1484 93),Z6774,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u121 Z2551 121),(R Z4166 u114 114)⟩,⟨⟨Z632,(R Z5645 u32 32),Z632,Z632⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z7225 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,Z2863,(R (R Z4929 u14 14) u22 22)⟩,⟨⟨Z940,(R Z5799 u107 107),Z940,Z940⟩,⟨Z2030,Z7714,Z2030,Z2030⟩,(R u126 Z3204 126),(R Z5051 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5272 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R Z6398 u18 18),Z1182,Z1182⟩,(R Z2345 u125 125),Z3803⟩,⟨⟨(R u7 Z338 7),(R Z5494 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1591 93),(R Z6837 u52 52),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2658,(R (R Z4436 u32 32) u107 107)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5726 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1914,Z7286,Z1914,Z1914⟩,Z2914,(R Z4964 u14 14)⟩,⟨⟨Z970,(R Z5825 u114 114),Z970,Z970⟩,⟨(R Z2078 u100 100),Z7808,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3382,Z5097⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5294 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1226,Z6610,Z1226,Z1226⟩,(R u63 Z2404 63),Z3840⟩,⟨⟨(R u65 Z418 65),(R Z5606 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z6870,Z1712,Z1712⟩,(R (R Z2718 u100 100) u114 114),Z4582⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5754 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1956,(R (R Z7562 u18 18) u52 52),Z1956,Z1956⟩,(R u121 Z2955 121),(R Z5010 u14 14)⟩,⟨⟨(R Z1018 u92 92),(R Z5854 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7831,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3547,Z5155⟩⟩,⟨⟨⟨Z285,(R Z5438 u32 32),Z285,Z285⟩,⟨Z1358,Z6690,Z1358,Z1358⟩,Z2482,Z3885⟩,⟨⟨(R u76 Z522 76),(R Z5625 u32 32),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1791,(R Z7104 u10 10),Z1791,Z1791⟩,(R u126 Z2806 126),(R Z4906 u14 14)⟩,⟨⟨(R u65 Z849 65),(R Z5777 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z7615,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5030 u14 14) u114 114)⟩,⟨⟨Z1105,Z6006,Z1105,Z1105⟩,Z2202,Z3677,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5244 u22 22) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R Z6158 u10 10),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u76 Z2287 76),Z3762⟩,⟨⟨(R u71 Z324 71),(R (R Z5475 u107 107) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6801 u18 18),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z4318 u32 32)⟩,⟨⟨Z647,Z5710,Z647,Z647⟩,⟨Z1893,Z7262,Z1893,Z1893⟩,(R Z2875 u127 127),(R (R Z4933 u14 14) u22 22)⟩,⟨⟨Z945,(R (R Z5805 u107 107) u114 114),Z945,Z945⟩,⟨(R u36 Z2043 36),Z7772,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u63 Z3231 63),(R Z5062 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5279 u22 22) u107 107) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1209,Z6434,Z1209,Z1209⟩,(R u126 Z2380 126),Z3823⟩,⟨⟨(R u71 Z361 71),Z5499,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1666 1),Z6852,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2662,(R Z4450 u32 32)⟩,⟨⟨(R u71 Z742 71),(R Z5732 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1922,Z7379,Z1922,Z1922⟩,(R Z2926 u128 128),(R (R Z4983 u14 14) u32 32)⟩,⟨⟨(R u28 Z987 28),Z5833,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2082 u100 100),Z7812,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3424,(R (R Z5118 u32 32) u107 107)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5301 u22 22) u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1231,Z6626,Z1231,Z1231⟩,(R (R Z2448 u107 107) u127 127),Z3860⟩,⟨⟨(R u65 Z431 65),(R (R Z5611 u32 32) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,Z6878,Z1729,Z1729⟩,(R (R Z2740 u54 54) u61 61),(R Z4614 u107 107)⟩,⟨⟨(R u80 Z800 80),(R Z5758 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1963,Z7585,Z1963,Z1963⟩,(R u121 Z2962 121),(R (R Z5015 u14 14) u114 114)⟩,⟨⟨Z1023,(R Z5860 u114 114),Z1023,Z1023⟩,⟨Z2177,Z7843,Z2177,Z2177⟩,Z3613,(R Z5162 u107 107)⟩⟩,⟨⟨⟨Z289,Z5454,Z289,Z289⟩,⟨Z1384,(R Z6710 u52 52),Z1384,Z1384⟩,(R u80 Z2489 80),(R Z4079 u14 14)⟩,⟨⟨(R u76 Z574 76),(R Z5629 u32 32),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7149 u10 10),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u126 Z2818 126),(R (R Z4912 u14 14) u107 107)⟩,⟨⟨(R u65 Z856 65),Z5783,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R Z7625 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3046 121),(R Z5034 u14 14)⟩,⟨⟨Z1114,(R Z6022 u52 52),Z1114,Z1114⟩,Z2212,Z3712,(R (R Z5213 u22 22) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5218 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1126 u94 94),Z6074,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2245,Z3721⟩,⟨⟨Z294,Z5461,Z294,Z294⟩,⟨(R Z1391 u92 92),(R Z6741 u10 10),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2509 57),(R Z4116 u14 14)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5635 u32 32),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u36 Z1823 36),(R (R Z7168 u10 10) u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u63 Z2836 63),(R Z4918 u14 14)⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R Z5791 u107 107),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u71 Z2016 71),(R Z7632 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5040 u14 14)⟩⟩,⟨⟨⟨Z35,(R (R Z5262 u22 22) u114 114),Z35,Z35⟩,⟨(R u71 Z1167 71),(R Z6350 u18 18),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2319 u46 46) u61 61),Z3780⟩,⟨⟨(R u71 Z329 71),Z5481,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,Z6813,Z1553,Z1553⟩,(R Z2637 u52 52),Z4342⟩,⟨⟨(R u80 Z693 80),(R Z5717 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1900,Z7271,Z1900,Z1900⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4956 u14 14)⟩,⟨⟨Z958,(R Z5817 u114 114),Z958,Z958⟩,⟨Z2059,Z7791,Z2059,Z2059⟩,Z3335,(R Z5069 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5285 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1219,Z6506,Z1219,Z1219⟩,(R u126 Z2390 126),Z3829⟩,⟨⟨(R u71 Z366 71),(R Z5598 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1695 65),(R Z6861 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2699,Z4514⟩,⟨⟨(R u71 Z751 71),(R Z5741 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1931,(R Z7543 u18 18),Z1931,Z1931⟩,(R u57 Z2940 57),(R (R Z4988 u14 14) u32 32)⟩,⟨⟨Z1003,(R Z5841 u114 114),Z1003,Z1003⟩,⟨(R u121 Z2115 121),Z7824,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3501,(R Z5123 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5310 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z6650,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2453 u107 107) u127 127),Z3868⟩,⟨⟨(R u76 Z479 76),(R (R Z5617 u32 32) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7018,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2764,Z4656⟩,⟨⟨(R u80 Z808 80),Z5766,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1973,(R Z7603 u52 52),Z1973,Z1973⟩,Z3018,(R (R Z5022 u14 14) u107 107)⟩,⟨⟨Z1056,(R Z5958 u10 10),Z1056,Z1056⟩,⟨Z2187,(R Z7848 u52 52),Z2187,Z2187⟩,Z3663,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5237 u22 22) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R (R Z6114 u10 10) u18 18),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2253 36),Z3737⟩,⟨⟨Z298,(R Z5467 u114 114),Z298,Z298⟩,⟨(R u28 Z1403 28),Z6760,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u121 Z2547 121),Z4150⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5641 u32 32) u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u36 Z1831 36),Z7220,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2855,(R (R Z4926 u14 14) u22 22)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5796 u107 107) u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u71 Z2022 71),Z7707,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3120 u92 92) u128 128),(R (R Z5045 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5268 u22 22) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R Z6382 u18 18),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2339,Z3787⟩,⟨⟨(R u71 Z333 71),Z5489,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1584,Z6831,Z1584,Z1584⟩,Z2646,Z4362⟩,⟨⟨(R u7 Z722 7),(R Z5722 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1908,(R Z7276 u52 52),Z1908,Z1908⟩,Z2905,(R (R Z4960 u14 14) u114 114)⟩,⟨⟨Z967,Z5821,Z967,Z967⟩,⟨Z2072,Z7800,Z2072,Z2072⟩,Z3357,(R Z5093 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5290 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1223,(R Z6594 u52 52),Z1223,Z1223⟩,Z2396,Z3835⟩,⟨⟨(R u71 Z370 71),(R (R Z5602 u32 32) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2714 u114 114),(R Z4566 u114 114)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5748,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1952,(R Z7557 u18 18),Z1952,Z1952⟩,(R u121 Z2951 121),(R Z5007 u14 14)⟩,⟨⟨Z1012,Z5848,Z1012,Z1012⟩,⟨(R u121 Z2128 121),(R Z7828 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3521,Z5144⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5435 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1346 28),Z6678,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3882⟩,⟨⟨Z493,(R (R Z5621 u32 32) u107 107),Z493,Z493⟩,⟨Z1765,(R Z7036 u52 52),Z1765,Z1765⟩,(R Z2770 u125 125),(R Z4674 u114 114)⟩,⟨⟨(R u65 Z843 65),Z5771,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z7610 u52 52),Z1977,Z1977⟩,(R u57 Z3022 57),(R (R Z5026 u14 14) u107 107)⟩,⟨⟨(R u93 Z1067 93),Z5986,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2194,Z3672,(R Z5181 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5241 u22 22) u32 32) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1145 7),(R Z6142 u10 10),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2280,Z3758⟩,⟨⟨(R u71 Z320 71),Z5471,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1485 93),(R Z6793 u18 18),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4170⟩,⟨⟨(R u93 Z635 93),(R Z5648 u32 32),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u36 Z1844 36) u52 52),Z7226,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2864,(R (R Z4930 u14 14) u22 22)⟩,⟨⟨Z941,(R Z5800 u107 107),Z941,Z941⟩,⟨(R u36 Z2036 36),(R Z7728 u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u126 Z3205 126),(R Z5052 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5273 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6418,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,(R Z2346 u125 125),Z3805⟩,⟨⟨(R u7 Z340 7),(R Z5495 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1604 u127 127),Z6838,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2659,(R Z4438 u32 32)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5728,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1919,Z7287,Z1919,Z1919⟩,Z2916,(R (R Z4980 u14 14) u32 32)⟩,⟨⟨(R u28 Z975 28),(R Z5826 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2079 u100 100),Z7809,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3386,Z5098⟩⟩,⟨⟨⟨Z141,(R Z5296 u22 22),Z141,Z141⟩,⟨Z1227,Z6614,Z1227,Z1227⟩,(R u63 Z2407 63),Z3854⟩,⟨⟨(R u65 Z424 65),(R (R Z5608 u32 32) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u36 Z1723 36),Z6874,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2719,(R Z4590 u107 107)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5755 u107 107) u114 114),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1957,(R (R Z7564 u18 18) u52 52),Z1957,Z1957⟩,(R u121 Z2956 121),(R (R Z5012 u14 14) u107 107)⟩,⟨⟨(R Z1020 u92 92),(R Z5855 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7832 u52 52),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3581,(R Z5158 u107 107)⟩⟩,⟨⟨⟨Z286,(R Z5439 u32 32),Z286,Z286⟩,⟨Z1378,(R Z6694 u52 52),Z1378,Z1378⟩,(R u80 Z2484 80),(R Z4062 u14 14)⟩,⟨⟨(R u76 Z525 76),(R (R Z5626 u32 32) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7105 u10 10) u52 52),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 Z2807 126),(R (R Z4908 u14 14) u32 32)⟩,⟨⟨(R u65 Z851 65),Z5779,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z7616 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57),(R Z5031 u14 14)⟩,⟨⟨Z1106,Z6010,Z1106,Z1106⟩,Z2204,Z3707,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5245 u22 22) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),Z6202,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2289 u100 100) u107 107),Z3763⟩,⟨⟨(R u71 Z325 71),(R Z5476 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6802 u18 18),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2613,(R Z4320 u32 32)⟩,⟨⟨(R u80 Z679 80),Z5712,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1894,(R Z7263 u52 52),Z1894,Z1894⟩,(R Z2876 u127 127),(R (R Z4934 u14 14) u22 22)⟩,⟨⟨Z947,(R Z5807 u107 107),Z947,Z947⟩,⟨Z2044,Z7777,Z2044,Z2044⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5064 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5280 u22 22) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R Z6442 u52 52),Z1212,Z1212⟩,(R u126 Z2382 126),Z3824⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5500,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u1 Z1672 1),Z6856,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2663,(R Z4454 u32 32)⟩,⟨⟨(R u71 Z745 71),Z5736,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1923,Z7392,Z1923,Z1923⟩,(R Z2928 u128 128),(R (R Z4984 u14 14) u32 32)⟩,⟨⟨Z997,Z5835,Z997,Z997⟩,⟨Z2083,(R Z7813 u52 52),Z2083,Z2083⟩,Z3427,(R Z5119 u32 32)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5303 u22 22),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1232,Z6634,Z1232,Z1232⟩,(R Z2449 u107 107),Z3861⟩,⟨⟨Z436,(R Z5612 u32 32),Z436,Z436⟩,⟨Z1743,(R Z6879 u52 52),Z1743,Z1743⟩,(R (R Z2741 u54 54) u61 61),Z4634⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5759 u107 107),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1965,(R Z7586 u52 52),Z1965,Z1965⟩,(R u121 Z2963 121),(R Z5016 u14 14)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5864,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2180,(R Z7844 u52 52),Z2180,Z2180⟩,Z3644,(R Z5163 u107 107)⟩⟩,⟨⟨⟨Z290,Z5457,Z290,Z290⟩,⟨Z1386,Z6724,Z1386,Z1386⟩,(R u80 Z2493 80),(R (R Z4086 u14 14) u107 107)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5630 u32 32),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1817 u107 107),(R Z7154 u10 10),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2825,(R Z4913 u14 14)⟩,⟨⟨Z859,Z5784,Z859,Z859⟩,⟨(R u71 Z2007 71),Z7627,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3048 121),(R (R Z5036 u14 14) u114 114)⟩,⟨⟨Z1118,Z6026,Z1118,Z1118⟩,Z2214,Z3713,(R Z5214 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5219 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u94 94),Z6082,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u36 Z2247 36),Z3722⟩,⟨⟨Z295,(R Z5464 u107 107),Z295,Z295⟩,⟨(R Z1392 u92 92),Z6756,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u57 Z2512 57),Z4130⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5636 u32 32),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u36 Z1825 36),(R (R Z7170 u10 10) u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2848,(R Z4919 u14 14)⟩,⟨⟨(R Z913 u114 114),(R Z5792 u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2018 71),Z7669,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3105,(R (R Z5042 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5263 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1169 71),(R Z6358 u18 18),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2320 u46 46) u61 61),Z3782⟩,⟨⟨(R u71 Z330 71),(R Z5482 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1580 93),Z6814,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2638 u52 52),Z4350⟩,⟨⟨(R Z703 u94 94),(R Z5718 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1902,Z7273,Z1902,Z1902⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4957 u14 14) u107 107)⟩,⟨⟨Z961,Z5818,Z961,Z961⟩,⟨Z2064,Z7793,Z2064,Z2064⟩,Z3351,(R Z5071 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5286 u22 22) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1220,Z6514,Z1220,Z1220⟩,(R u126 Z2391 126),Z3830⟩,⟨⟨(R u71 Z367 71),(R (R Z5599 u32 32) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1698 65),Z6862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2701,(R Z4530 u114 114)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5743,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1937,(R Z7547 u18 18),Z1937,Z1937⟩,(R u57 Z2945 57),(R (R Z4989 u14 14) u32 32)⟩,⟨⟨Z1006,Z5843,Z1006,Z1006⟩,⟨(R u121 Z2117 121),(R Z7825 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,(R Z5124 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5432 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6654,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2454,Z3875⟩,⟨⟨(R u76 Z481 76),(R (R Z5618 u32 32) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7029 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2766 u125 125),Z4658⟩,⟨⟨Z811,(R Z5768 u114 114),Z811,Z811⟩,⟨Z1974,Z7605,Z1974,Z1974⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z5023 u14 14) u107 107) u114 114)⟩,⟨⟨(R u93 Z1058 93),Z5962,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2188,(R Z7849 u52 52),Z2188,Z2188⟩,Z3665,(R Z5178 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z6118 u10 10),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2254,Z3738⟩,⟨⟨(R u7 Z317 7),Z5468,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z6761,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,(R u121 Z2548 121),(R Z4154 u107 107)⟩,⟨⟨(R u93 Z628 93),(R Z5643 u32 32),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1833 36),Z7223,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2857,(R (R Z4927 u14 14) u22 22)⟩,⟨⟨Z917,(R Z5797 u107 107),Z917,Z917⟩,⟨(R u71 Z2023 71),Z7708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3121 u92 92),(R Z5047 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5270 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),(R Z6386 u18 18),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2342 u125 125),Z3789⟩,⟨⟨(R u7 Z335 7),Z5491,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1585,Z6832,Z1585,Z1585⟩,Z2649,(R Z4430 u32 32)⟩,⟨⟨(R u7 Z723 7),(R Z5723 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1909,Z7283,Z1909,Z1909⟩,Z2910,(R Z4962 u14 14)⟩,⟨⟨Z968,(R Z5823 u114 114),Z968,Z968⟩,⟨Z2076,(R Z7801 u52 52),Z2076,Z2076⟩,Z3372,Z5095⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5292 u22 22) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1224,Z6602,Z1224,Z1224⟩,Z2401,Z3837⟩,⟨⟨(R u1 Z398 1),(R Z5603 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R Z6867 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2715 u100 100) u114 114),Z4570⟩,⟨⟨(R u80 Z794 80),Z5750,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1954,(R (R Z7559 u18 18) u52 52),Z1954,Z1954⟩,(R u121 Z2952 121),(R Z5008 u14 14)⟩,⟨⟨Z1015,Z5850,Z1015,Z1015⟩,⟨(R Z2131 u107 107),Z7829,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3545,Z5150⟩⟩,⟨⟨⟨Z247,(R Z5436 u32 32),Z247,Z247⟩,⟨(R u28 Z1347 28),(R Z6682 u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2479 u16 16) u64 64),Z3883⟩,⟨⟨(R Z514 u12 12),(R (R Z5622 u32 32) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u36 Z1767 36),(R Z7046 u10 10),(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R Z2771 u125 125),Z4702⟩,⟨⟨(R u65 Z845 65),Z5772,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z7613,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5027 u14 14) u107 107)⟩,⟨⟨Z1072,Z5998,Z1072,Z1072⟩,Z2196,Z3674,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5242 u22 22) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R Z6150 u10 10),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u76 Z2281 76),Z3759⟩,⟨⟨(R u71 Z321 71),(R Z5473 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1487 93),(R Z6795 u18 18),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z4172⟩,⟨⟨(R u93 Z641 93),(R Z5650 u32 32),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1871,Z7258,Z1871,Z1871⟩,(R Z2872 u127 127),(R (R (R Z4931 u14 14) u22 22) u114 114)⟩,⟨⟨Z942,(R (R Z5802 u107 107) u114 114),Z942,Z942⟩,⟨(R u36 Z2041 36),(R Z7730 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3207 126),(R Z5054 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5275 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6422,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,(R Z2347 u125 125),Z3806⟩,⟨⟨(R u7 Z341 7),(R Z5496 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1640 80),Z6849,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2660,(R Z4442 u32 32)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5729,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1920,Z7289,Z1920,Z1920⟩,Z2923,(R (R Z4981 u14 14) u32 32)⟩,⟨⟨Z976,Z5828,Z976,Z976⟩,⟨Z2080,(R Z7810 u52 52),Z2080,Z2080⟩,Z3390,(R Z5116 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5298 u22 22) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1228,Z6618,Z1228,Z1228⟩,(R u63 Z2413 63),Z3858⟩,⟨⟨(R u65 Z428 65),(R Z5609 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u36 Z1724 36),Z6875,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2731,(R Z4594 u107 107)⟩,⟨⟨(R u80 Z798 80),(R Z5756 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1959,(R (R Z7566 u18 18) u52 52),Z1959,Z1959⟩,(R u121 Z2957 121),(R Z5013 u14 14)⟩,⟨⟨(R Z1021 u92 92),(R Z5857 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7834,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3582,(R (R Z5159 u107 107) u114 114)⟩⟩,⟨⟨⟨Z287,(R Z5440 u32 32),Z287,Z287⟩,⟨Z1379,Z6698,Z1379,Z1379⟩,Z2485,(R (R Z4070 u14 14) u32 32)⟩,⟨⟨(R Z545 u107 107),(R Z5627 u32 32),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1814 u100 100),(R Z7145 u10 10),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2812 126),(R Z4910 u14 14)⟩,⟨⟨(R u65 Z853 65),Z5780,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z7623,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3033 57),(R Z5032 u14 14)⟩,⟨⟨Z1108,Z6014,Z1108,Z1108⟩,Z2207,Z3708,(R (R Z5209 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5258 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z6206,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2295,Z3775⟩,⟨⟨(R u71 Z326 71),(R Z5477 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6803 u18 18),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2632,Z4330⟩,⟨⟨(R u80 Z680 80),Z5713,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1897,Z7264,Z1897,Z1897⟩,(R Z2877 u127 127),(R (R Z4935 u14 14) u22 22)⟩,⟨⟨Z948,(R Z5808 u107 107),Z948,Z948⟩,⟨(R u36 Z2047 36),Z7778,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5065 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5281 u22 22) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1213,Z6462,Z1213,Z1213⟩,(R u126 Z2384 126),Z3826⟩,⟨⟨(R u71 Z363 71),Z5503,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),Z6858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2664,(R Z4456 u32 32)⟩,⟨⟨(R u71 Z746 71),(R Z5738 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,(R Z7490 u18 18),Z1924,Z1924⟩,(R Z2929 u128 128),(R (R (R Z4985 u14 14) u32 32) u114 114)⟩,⟨⟨Z999,(R Z5838 u114 114),Z999,Z999⟩,⟨(R u57 Z2086 57),Z7814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428,(R Z5120 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5304 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1233,Z6638,Z1233,Z1233⟩,(R (R Z2450 u107 107) u127 127),Z3862⟩,⟨⟨(R u76 Z467 76),(R Z5613 u32 32),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1756,Z6880,Z1756,Z1756⟩,(R (R Z2743 u54 54) u61 61),Z4642⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5762 u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1968,Z7598,Z1968,Z1968⟩,(R (R u121 Z2964 121) u125 125),(R Z5017 u14 14)⟩,⟨⟨(R Z1049 u29 29),Z5866,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2183,Z7845,Z2183,Z2183⟩,Z3653,(R Z5172 u114 114)⟩⟩,⟨⟨⟨Z291,(R Z5458 u114 114),Z291,Z291⟩,⟨(R Z1388 u92 92),Z6726,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u80 Z2495 80),(R Z4096 u14 14)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5632 u32 32) u114 114),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u36 Z1819 36),(R Z7163 u10 10),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2826,(R Z4914 u14 14)⟩,⟨⟨Z891,Z5786,Z891,Z891⟩,⟨(R u71 Z2010 71),(R Z7628 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121),(R Z5037 u14 14)⟩,⟨⟨Z1121,(R Z6030 u10 10),Z1121,Z1121⟩,Z2242,Z3716,(R Z5215 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23661 ok23661)
