import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s29409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059450884107) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 900814488306401324) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465227) (lf 1103503963624030216) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7305793448880598712356) (lf 1859795) (lf 1859795))) (node (node (lf 5167751181) (lf 112159515033676) (lf 5167751181) (lf 5167751181)) (node (lf 483379) (lf 8043681236124437119030) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 134703463465030) (lf 121510330671253) (lf 121510330671253)) (lf 3293467)) (node (node (lf 696341) (lf 8412535036313332006936) (lf 696341) (lf 696341)) (node (lf 106115691421873) (lf 125351439925306) (lf 106115691421873) (lf 106115691421873)) (node (lf 1576312652513787934) (lf 909828288926007304) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3260743)) (node (node (lf 2885984291) (lf 100059450884136) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1117002666804592712) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 7010456383720266088468) (lf 1892581) (lf 1892581)) (lf 3506547))) (node (node (node (lf 1597603) (lf 1116992772475125814) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 8412616112101741101100) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1103473178103300116) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 999900283486847014) (lf 1007723) (lf 1007723))) (node (node (lf 647199) (lf 119853881704459) (lf 647199) (lf 647199)) (node (lf 1396180759832092722) (lf 9150539923744552026166) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 66526426865689) (lf 1103503967784779846) (lf 66526426865689) (lf 66526426865689)) (lf 3457321)) (node (node (lf 100066162573458) (lf 8412580072309605793816) (lf 100066162573458) (lf 100066162573458)) (node (lf 15235326147) (lf 918839884214009920) (lf 15235326147) (lf 15235326147)) (node (lf 6510288977) (lf 6272559594774731063308) (lf 6510288977) (lf 6510288977)) (lf 3293521)) (node (node (lf 6778331173) (lf 136347495383080) (lf 6778331173) (lf 6778331173)) (node (lf 114912455614601) (lf 9150611993433217990732) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288176133265261412394) (lf 792714904183635988) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 136347495383051) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 1103478676735262756) (lf 15101206733) (lf 15101206733)) (node (lf 1818814) (lf 7674755355251759988778) (lf 1818814) (lf 1818814))) (node (node (lf 3288473613) (lf 1117019159478976523) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297241) (lf 918839882200645690) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584816600607743361050) (lf 6493920521460625080328) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260721)) (node (node (lf 85232590957989897410068490) (lf 8043735262827291246616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 9150593972437638709312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 56628540203047) (lf 1117002666804314152) (lf 56628540203047) (lf 56628540203047)) (node (lf 927853687049044106) (lf 1035944469642133588) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 7453232287984164061210) (lf 1957999) (lf 1957999)) (lf 3892641803))) (node (node (node (lf 83572548509828) (lf 954873077803057159) (lf 83572548509828) (lf 83572548509828)) (node (lf 26941055115281) (lf 900819985864540214) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794259) (lf 134701315194918) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 111063023157322) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 774702702684110872) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244535) (lf 1026932871938015290) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749)) (lf 3473723)) (node (node (lf 6375596059) (lf 9150611964845915668504) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 954873079279550536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 1333088032240467976) (lf 1117012562409111592) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 1117015860944126048) (lf 114912724082829) (lf 114912724082829)) (node (lf 1712305) (lf 7453232293481722200100) (lf 1712305) (lf 1712305)) (lf 94567328596012)))) (node (node (node (node (lf 548875) (lf 900819990360948790) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 94565114003500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 1103472078054785036) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 891802892078989348) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 1008922874092453972) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 900819988146356278) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 134705074077790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 954846693886673028) (lf 918817891968040984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115624304824) (lf 7527172407557188288576) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 7305793433487435923464) (lf 1843423) (lf 1843423)) (lf 3162443)) (node (node (lf 12013838499) (lf 981884780365135912) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8486457149184428113996) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 693635712381304852) (lf 16711999689) (lf 16711999689)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 112155286781963) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 7822338316140471222316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1103489670777962516) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 882796792335859750) (lf 893021) (lf 893021))) (node (node (lf 1433745) (lf 1035951066443415563) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 9150566945342316298294) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 1103512764549021776) (lf 66526426767385) (lf 66526426767385)) (lf 3244331)) (node (node (lf 48929945329673) (lf 7822320290746845429784) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 8412670166292385923136) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095056) (lf 7231790286609372577804) (lf 123709958095056) (lf 123709958095056)) (lf 3391829)) (node (node (lf 125905692565637) (lf 981890277923356712) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 8265123246295321624660) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 855765298966937620) (lf 7315742821) (lf 7315742821)) (lf 83565568262155))) (node (node (node (lf 13221666949) (lf 954868683447631936) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 9150566939844758159404) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 1103490771363348516) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195139) (lf 7305793455477668479024) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 819738698689347608) (lf 5435957257) (lf 5435957257)) (node (lf 136351858475160) (lf 1026926274868150330) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066907) (lf 6125012661583527231496) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 981871590588432522) (lf 954846691000483864) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1116998268758081600) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 6125057699778824273932) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 112157300195368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8486511200076538052698) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 7305676349792728727578) (lf 1958119) (lf 1958119)) (lf 116553870016519))) (node (node (node (lf 109961364504713) (lf 1008916274136809483) (lf 109961364504713) (lf 109961364504713)) (node (lf 11215908654132681342992) (lf 1026920777309962294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1103496269324222506) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 891820484265033796) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 7822194189957278826520) (lf 14161191059) (lf 14161191059)) (node (lf 106115691372719) (lf 1035944469373550650) (lf 106115691372719) (lf 106115691372719)) (node (lf 761941) (lf 828755799051681800) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 14966579355) (lf 819749693805658152) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 8486484168583169130568) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 792710506137124876) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 90067113590792198824411146) (lf 1117015860944044072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 1103458883646619656) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 765702102512386084) (lf 974931) (lf 974931)) (lf 918828891312324652)))) (node (node (node (node (lf 1204357) (lf 981884780365135883) (lf 1204357) (lf 1204357)) (node (lf 103915728511147) (lf 7822284272944942678060) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 116555346771979) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 20669939732) (lf 8412634131997808754742) (lf 20669939732) (lf 20669939732)) (node (lf 1728711) (lf 1103490773510832196) (lf 1728711) (lf 1728711)) (lf 3195173)) (node (node (lf 116558434312324) (lf 1026904284635545624) (lf 116558434312324) (lf 116558434312324)) (node (lf 1597507) (lf 8412616123096857378880) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 7674737322161552801800) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 15235080355) (lf 100062672109608) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 8412697194487219961932) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 7305649324896429572116) (lf 2040009) (lf 2040009)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 119856096297018) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 8486421102795223040044) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1103496267847827476) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007229) (lf 828759099868315690) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 1117015860944044043) (lf 1695883) (lf 1695883)) (node (lf 12416639143) (lf 9150593966940080570422) (lf 12416639143) (lf 12416639143)) (node (lf 51133398278219) (lf 5682227753418909384712) (lf 51133398278219) (lf 51133398278219)) (lf 3375405)) (node (node (lf 12416393353) (lf 900803495471939608) (lf 12416393353) (lf 12416393353)) (node (lf 55530505150531) (lf 8265123235300205346880) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 666609716570521612) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 125355399856260) (lf 1116998268757737512) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 9150566961834990714964) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 7674755343157132083220) (lf 7315693613) (lf 7315693613)) (lf 954846689523597323))) (node (node (node (lf 581639) (lf 1008911878976176192) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103503965503078436) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 104465953390654) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 918817891967893528) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 954873077803057210) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 6493992579054663139336) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359031)) (node (node (lf 6241345549) (lf 981868288764755992) (lf 6241345549) (lf 6241345549)) (node (lf 117111478853765) (lf 8412634141893413404744) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134568224772871192612) (lf 7305649320498383061004) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375461)) (node (node (lf 126456052375714) (lf 1026937269984591912) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 7453277323980437848090) (lf 16040911055) (lf 16040911055)) (lf 125351036780555))) (node (node (node (lf 352267) (lf 981896878281670732) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 7527136373262611120182) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 1071964470836396100) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 8486276976612030644248) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 1026940568519524410) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 765686709349597192) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 532511) (lf 918828887084204072) (lf 532511) (lf 532511)) (node (lf 12027736546106405347334) (lf 8486511190180933402696) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007367) (lf 909828289194442764) (lf 15504007367) (lf 15504007367)) (lf 3244399)) (node (node (lf 95669055742090) (lf 7379517379178834346028) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 1103478674856214536) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007667) (lf 7453277329477995986980) (lf 1007667) (lf 1007667)) (lf 981879286095626284)))) (node (node (node (node (lf 1335435) (lf 1026920777309929483) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 134699570364428) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 891813892429758502) (lf 25233924214) (lf 25233924214))) (node (node (lf 253963) (lf 1008926169741606923) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 8265096208204882935862) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1103503967650562116) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 1499289) (lf 7379562404179991855128) (lf 1499289) (lf 1499289)) (node (lf 5033746499) (lf 7822338327135587500096) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1071931485487562760) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 1351717) (lf 119852807700520) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 8486511192379956658252) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930564976683) (lf 828753600833699860) (lf 59930564976683) (lf 59930564976683)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 126450682773515) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 1103475377529241626) (lf 14027448521) (lf 14027448521)) (node (lf 134156258083004) (lf 7305793452179133595690) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 927837191354318986) (lf 1117018059967332363) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819292327) (lf 1035927976967716918) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 828739306377019400) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 3959676955) (lf 8265060162915189489688) (lf 3959676955) (lf 3959676955)) (node (lf 55530236715013) (lf 9150566950839874437184) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504023779) (lf 6125012663782550487052) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 30239724216359) (lf 1008916274136809512) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455107) (lf 9150593983432754987092) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941677) (lf 828752501724708890) (lf 1941677) (lf 1941677)) (lf 1035911484024225803))) (node (node (node (lf 79791760533807327459983364) (lf 105562445267008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 1035922479409578028) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1103486373450989606) (lf 1745107) (lf 1745107)) (node (lf 3514795) (lf 107764488273988) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 1026904284635398168) (lf 14026940553) (lf 14026940553)) (node (lf 11585104749883086422042) (lf 1035937872303685690) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 7453223270889304653832) (lf 6510321755) (lf 6510321755)) (lf 3522871)) (node (node (lf 253979) (lf 1008889886529028120) (lf 253979) (lf 253979)) (node (lf 125908377182341) (lf 8043735289215570313288) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 8781388846397831544844) (lf 125909316706469) (lf 125909316706469)) (lf 3506533)) (node (node (lf 22542605918217) (lf 1008926169741606952) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 1026943867457142880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958065) (lf 936849887898239002) (lf 1958065) (lf 1958065)) (lf 9329000488))) (node (node (node (lf 1400971) (lf 1026932874555457612) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 864791191127326774) (lf 12953460881) (lf 12953460881)) (node (lf 12544182333624451366932) (lf 1103503966308384816) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293455)) (node (node (lf 204821) (lf 7527091320773662916632) (lf 204821) (lf 204821)) (node (lf 1581121) (lf 1026943867054456890) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329612) (lf 7453277314084833198088) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3342661)) (node (node (lf 794689) (lf 1026915279751708712) (lf 794689) (lf 794689)) (node (lf 15503794375) (lf 1026930673317609544) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 8781559983183671934988) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 1103490769484300296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651140118577370775602) (lf 909828290805055524) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 94565113888779))))) (node (node (node (node (node (lf 286725) (lf 100064886734902) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 918828887084318764) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1103512759717183496) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7674728330355460833316) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 1117004865827602443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 417811) (lf 8265042165009354391606) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 134703731900490) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375389)) (node (node (lf 117108257235091) (lf 8486322012608304431128) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691389105) (lf 1117018059967332410) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312102422429726) (lf 936849886690279432) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3293511)) (node (node (lf 2886000675) (lf 900819985864507432) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8043735291414593568844) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023753) (lf 7305604288900155785236) (lf 15504023753) (lf 15504023753)) (lf 3252619))) (node (node (node (lf 873787397950750852) (lf 105557411708939) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 6936768500368374268044) (lf 8486403088396713525292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 1071957877524906022) (lf 1007707) (lf 1007707))) (node (node (lf 81605370723245044590002182) (lf 119856096428122) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759362289702) (lf 8265123229802647207990) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769417) (lf 1103496271471706186) (lf 66526963769417) (lf 66526963769417)) (lf 3522857)) (node (node (lf 1253401) (lf 864774698452910104) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 9150503900445091135552) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 6493920523659648335884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342673)) (node (node (lf 6778363941) (lf 900825483422728232) (lf 6778363941) (lf 6778363941)) (node (lf 13490512009) (lf 1035940071595622476) (lf 13490512009) (lf 13490512009)) (node (lf 109412288167125515646877738) (lf 882806691967041556) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 136348770959418) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 134702523777060) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973728446) (lf 8191264189316566958122) (lf 15973728446) (lf 15973728446))) (node (node (lf 5435957261) (lf 1117019160754192486) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184537) (lf 954868679756480570) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350219) (lf 828743704423596040) (lf 122610379350219) (lf 122610379350219)) (lf 3309873)) (node (node (lf 86871821664394) (lf 8265096191712208519192) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853827) (lf 1026926275271098432) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 7453178237092054122508) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539291)) (node (node (lf 88858040197222780681601030) (lf 954875276826345512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300426) (lf 9150621005030519259220) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503516619794991923246) (lf 6494019610548032061466) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328607272))) (node (node (node (lf 900803498022609028) (lf 954873077803057163) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 91880723694654925561987088) (lf 918834384642457654) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 1103503965637296166) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 114361558040656) (lf 3227913) (lf 3227913))) (node (node (lf 1220755) (lf 7084324427007554584600) (lf 1220755) (lf 1220755)) (node (lf 34638576148527) (lf 1117004865827602490) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 7305658325498614562824) (lf 6510321741) (lf 6510321741)) (lf 3506491)) (node (node (lf 6375858207) (lf 1035911484293300248) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 9150539933640156676168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365607) (lf 765688908372852748) (lf 61029808365607) (lf 61029808365607)) (lf 3539303)) (node (node (lf 1333091880732491784) (lf 1026943867054456872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121509793849541) (lf 9150621013826612281444) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857723101360) (lf 747687704002871332) (lf 130857723101360) (lf 130857723101360)) (lf 864785690750451723)))) (node (node (node (node (lf 548899) (lf 918834388870463542) (lf 548899) (lf 548899)) (node (lf 11068532857727317475340) (lf 1116987273641410604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 1103473177566429196) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 7674755351953225105444) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 1026937272601968724) (lf 112711552835717) (lf 112711552835717)) (node (lf 100067571941522) (lf 9150485880549023481910) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098999269653250196) (lf 134706147819630) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522845)) (node (node (lf 116558434312338) (lf 954846689523875864) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115624304816) (lf 7822320312737077985344) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101321423) (lf 7674728314962298044424) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 15235063971) (lf 1008906378532012072) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 954875278302806092) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 6125057704176870785044) (lf 2040037) (lf 2040037)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 112159514787898) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 8043699245025388494892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 882786899080019988) (lf 53331750395977) (lf 53331750395977)) (node (lf 208915397443676) (lf 891803991590617126) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1695889) (lf 1035951068926492768) (lf 1695889) (lf 1695889)) (node (lf 12416639155) (lf 8412724203990356328502) (lf 12416639155) (lf 12416639155)) (node (lf 12691792317210304249880) (lf 134705073340504) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260715)) (node (node (lf 5972893705) (lf 8265042148516679974936) (lf 5972893705) (lf 5972893705)) (node (lf 15235375299) (lf 8486457142587358347328) (lf 15235375299) (lf 15235375299)) (node (lf 15101313232) (lf 7305577262904345001996) (lf 15101313232) (lf 15101313232)) (lf 3424597)) (node (node (lf 94569074278532) (lf 1008911876090232872) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399305) (lf 8412697198885266473044) (lf 14027399305) (lf 14027399305)) (node (lf 7315742797) (lf 7453367392674450538516) (lf 7315742797) (lf 7315742797)) (lf 83572212318232))) (node (node (node (lf 13221798021) (lf 981890277923356683) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 1103492970386636836) (lf 14027399313) (lf 14027399313)) (node (lf 3252619) (lf 882802289893998640) (lf 3252619) (lf 3252619))) (node (node (lf 401425) (lf 83566776352792) (lf 401425) (lf 401425)) (node (lf 1116998273120780440) (lf 1035933474257109050) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 6272586614173472079880) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 221205) (lf 9150539907251877609496) (lf 221205) (lf 221205)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603340847750594628) (lf 6272631652368769122316) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342687)) (node (node (lf 127005338427555) (lf 1117004865827602472) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921925) (lf 1008926170412744794) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7453250302382673575962) (lf 16040911023) (lf 16040911023)) (lf 116553870016523))) (node (node (node (lf 1138699) (lf 1008916277022687304) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681310224) (lf 100062672142390) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 134702523875376) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 8781541999571487998020) (lf 3178765) (lf 3178765))) (node (node (lf 1269907) (lf 8043555118842196099096) (lf 1269907) (lf 1269907)) (node (lf 106115691372703) (lf 116555346772026) (lf 106115691372703) (lf 106115691372703)) (node (lf 761933) (lf 7231889363602151653384) (lf 761933) (lf 761933)) (lf 3408193)) (node (node (lf 1564831) (lf 94561892663336) (lf 1564831) (lf 1564831)) (node (lf 12027628456416746422278) (lf 981894677043822664) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208400242012121219110) (lf 855785093665898508) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1103463281693196296) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 828759099465662500) (lf 974899) (lf 974899)) (lf 954857684640038923)))) (node (node (node (node (lf 1335429) (lf 981884783653765174) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1103490769752735756) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 792724799788285990) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828891648401546) (lf 116557561544788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 169328146415636) (lf 918834386655871030) (lf 169328146415636) (lf 169328146415636)) (node (lf 1827015) (lf 1103492972534120516) (lf 1827015) (lf 1827015)) (lf 3227941)) (node (node (lf 12282175635) (lf 1035911484024504344) (lf 12282175635) (lf 12282175635)) (node (lf 4765294659) (lf 8486403099391829803072) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 891787498916200456) (lf 14967070879) (lf 14967070879)) (lf 3391821)) (node (node (lf 12013887651) (lf 1116992771199516712) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 981896876067078220) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 738671708655091732) (lf 136354878750920) (lf 136354878750920)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 123154631229498) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 918828889097732140) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 134700107235348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941725) (lf 7453277332776530870314) (lf 1941725) (lf 1941725))) (node (node (lf 1433759) (lf 1117015862219309152) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398278171) (lf 6051162634893771505672) (lf 51133398278171) (lf 51133398278171)) (lf 3440941)) (node (node (lf 101715094446217) (lf 9150485864056349065240) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 8412697187890150195264) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 8191020978444014092300) (lf 7181475939) (lf 7181475939)) (lf 3178841)) (node (node (lf 1026915284114751620) (lf 918844280247222312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 6125057707475405668378) (lf 7315497005) (lf 7315497005)) (lf 981868287690473483))) (node (node (node (lf 1122313) (lf 1026926274868150283) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103478676869480486) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 891820490707484740) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 954846689523728408) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 981894675969933370) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 828752500516749320) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408183)) (node (node (lf 172045) (lf 9150566928849641881624) (lf 172045) (lf 172045)) (node (lf 125908377247941) (lf 8486421118188385828936) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603340847750348836) (lf 7453223273088327909388) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3391845)) (node (node (lf 126456052433063) (lf 1035944469373550632) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551710733) (lf 9150621008329054142554) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 855785094605422618) (lf 16040911023) (lf 16040911023)) (lf 125353654517800))) (node (node (node (lf 614411) (lf 1008918473160097803) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995510293) (lf 1103492971191943216) (lf 51132995510293) (lf 51132995510293)) (node (lf 3211535) (lf 936857580050448454) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 9150359763266782461976) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 1035947767908483130) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 828759097586614280) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 532505) (lf 954857684640038952) (lf 532505) (lf 532505)) (node (lf 12027736546106338197510) (lf 1008916274808094792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007335) (lf 936849886958714892) (lf 15504007335) (lf 15504007335)) (lf 3285391)) (node (node (lf 94569476931722) (lf 7527091331768779194412) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 134702523547656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 7674638258362913259556) (lf 811091) (lf 811091)) (lf 1008900880973791243)))) (node (node (node (node (lf 1597579) (lf 1026920779927552054) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 7822320301741961707564) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1103503963892465676) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 909828290939273254) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385035) (lf 1008926172627337306) (lf 385035) (lf 385035)) (node (lf 65425170161703) (lf 8412670160794827784246) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332377) (lf 1103512763743715396) (lf 53332287332377) (lf 53332287332377)) (lf 3309863)) (node (node (lf 12282224787) (lf 7527136356769936703512) (lf 12282224787) (lf 12282224787)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 5682263784414951669772) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)) (node (node (lf 6778298403) (lf 123151745237032) (lf 6778298403) (lf 6778298403)) (node (lf 13490512069) (lf 1008918473831350348) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 6494019607249497178132) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 126453166161978) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 8412670155297269645356) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 134702523695130) (lf 15101206735) (lf 15101206735)) (node (lf 16040845503) (lf 7453367404769078444074) (lf 16040845503) (lf 16040845503))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 1187857) (lf 1187857)) (node (lf 855785096552530086) (lf 9150620988537844842550) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357961290) (lf 5682263782215928414216) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178801)) (node (node (lf 3959644179) (lf 8412634115505134338072) (lf 3959644179) (lf 3959644179)) (node (lf 55531042086981) (lf 8412724209487914467392) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 56628003282983) (lf 1026930672914726952) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 8486529211176512684116) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 7453223280784909303834) (lf 15906676941) (lf 15906676941)) (lf 1116976279800709144))) (node (node (node (lf 79791760605864921497911300) (lf 1116998268757737483) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189365801) (lf 9150620983040286703660) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 1103489671985922086) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 1035911484024356888) (lf 14027202705) (lf 14027202705)) (node (lf 12953559213) (lf 109958276907066) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 7674584199774221926408) (lf 6241869909) (lf 6241869909)) (lf 3359035)) (node (node (lf 516127) (lf 9150593950447406153752) (lf 516127) (lf 516127)) (node (lf 8412670172896167502018) (lf 8265096218100487585864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 828753600296828940) (lf 15906676901) (lf 15906676901)) (lf 3539301)) (node (node (lf 26940786663433) (lf 1026940568519524392) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 9150612004428334268512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040730801) (lf 101165405241370) (lf 16040730801) (lf 16040730801)) (lf 136348770959400))) (node (node (node (lf 1663115) (lf 1035940071326973963) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 9150449851752004452406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544200348022960848916) (lf 1103512762401538096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326223)) (node (node (lf 5704458261) (lf 7822239225953552613400) (lf 5704458261) (lf 5704458261)) (node (lf 4362592305) (lf 1035951066443415610) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 792708307113869320) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 6510092313) (lf 1035922479140667432) (lf 6510092313) (lf 6510092313)) (node (lf 15503777987) (lf 9150611991234194735176) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 6051225691885624573972) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1103492968507588616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 936849888569327652) (lf 2007267) (lf 2007267)) (lf 94567328989228))))) (node (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 1008900880973905964) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 1103463281961631756) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 882795692824231972) (lf 1728691) (lf 1728691))) (node (node (lf 95117487743109) (lf 1117004867103031372) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959873587) (lf 8412616117599299239990) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364884) (lf 134704134553680) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3391773)) (node (node (lf 117108257235077) (lf 819738702179123224) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557171377) (lf 1117019159478976570) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321435) (lf 101164197281800) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 11208532131) (lf 918834384642424872) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8265096220299510841420) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 7453178241490100633620) (lf 2040039) (lf 2040039)) (lf 3375481))) (node (node (node (lf 1089541) (lf 105562444922938) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 900814490588217388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 134702523645972) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 7305793449980110340134) (lf 1007675) (lf 1007675))) (node (node (lf 1187979) (lf 1117012562409111563) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092710) (lf 8486484158687564480566) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 53332287234073) (lf 134704133767248) (lf 53332287234073) (lf 53332287234073)) (lf 3162411)) (node (node (lf 1677893641) (lf 9150449835259330035736) (lf 1677893641) (lf 1677893641)) (node (lf 14161600707) (lf 8043735284817523802176) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095056) (lf 828743704692031500) (lf 123709958095056) (lf 123709958095056)) (lf 3277139)) (node (node (lf 88255274378863047984037892) (lf 918839882200645672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 9150621000632472748108) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176132714901618730) (lf 936849887495585812) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 900825487919087680) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 1103486373316771876) (lf 14027432081) (lf 14027432081)) (node (lf 15973728446) (lf 909828291610361904) (lf 15973728446) (lf 15973728446))) (node (node (lf 139273) (lf 136348770959466) (lf 139273) (lf 139273)) (node (lf 105565532897432) (lf 981890277923356730) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610379350171) (lf 666607517547266056) (lf 122610379350171) (lf 122610379350171)) (lf 3375413)) (node (node (lf 981871590588432522) (lf 8412670144302153367576) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 9150611986836148224064) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (lf 3162463)) (node (node (lf 88859811084653856798556166) (lf 1008918473160097832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 1117009263874359380) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1648378493627121710) (lf 828755800259641370) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 105557411561483))) (node (node (node (lf 109960827576452) (lf 954873081494143048) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681343016) (lf 954863182198292534) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728659) (lf 134702523826218) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 130854232637528) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 7379472332187444281368) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 981901273039798330) (lf 34638576148511) (lf 34638576148511)) (node (lf 794717) (lf 7674593206973476683784) (lf 794717) (lf 794717)) (lf 3522875)) (node (node (lf 1302683) (lf 9150620972045170425880) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167501956) (lf 8265123239698251857992) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780391) (lf 828759097855049740) (lf 65428391780391) (lf 65428391780391)) (lf 3359083)) (node (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1117018059967381604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 828755800930730020) (lf 1007735) (lf 1007735)) (lf 864785695783780396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863182198259723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786243596) (lf 7379562415175108132908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 936838888352776228) (lf 2007253) (lf 2007253))) (node (node (lf 774698310208405636) (lf 1035944469373550603) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3422855189) (lf 7822338321638029361206) (lf 3422855189) (lf 3422855189)) (node (lf 14967005383) (lf 134702925807678) (lf 14967005383) (lf 14967005383)) (lf 3244321)) (node (node (lf 954846693886673028) (lf 981868287690752024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115624272048) (lf 8043681241621995257920) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321375) (lf 882780299661443080) (lf 15101321375) (lf 15101321375)) (lf 3244363)) (node (node (lf 11476983971) (lf 1026920777309929512) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 9150539935839179931724) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 6272631656766815633428) (lf 1876169) (lf 1876169)) (lf 3473785))) (node (node (node (lf 4630585349) (lf 116553870163979) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 8265060173910305767468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1103490770289606676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007277) (lf 7674755353052736733222) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 123152416636939) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 8486511180285328752694) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987383320) (lf 134706147213400) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3309867)) (node (node (lf 10268876937) (lf 8412616101106624823320) (lf 10268876937) (lf 10268876937)) (node (lf 8338874188302428700867) (lf 954868681233039424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101296848) (lf 7453151215494289850380) (lf 15101296848) (lf 15101296848)) (lf 3473749)) (node (node (lf 125355869642914) (lf 1026926274868150312) (lf 125355869642914) (lf 125355869642914)) (node (lf 936859236700815496) (lf 8486484175180238897236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742765) (lf 7674728321559367811092) (lf 7315742765) (lf 7315742765)) (lf 864774695634010123))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 1103496268921569316) (lf 15101206673) (lf 15101206673)) (node (lf 3260675) (lf 891809489148756016) (lf 3260675) (lf 3260675))) (node (node (lf 663569) (lf 864774695634141208) (lf 663569) (lf 663569)) (node (lf 136352328261784) (lf 1116998268757737530) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253867210) (lf 6493947543058389352456) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506485)) (node (node (lf 221197) (lf 8265123213309972791320) (lf 221197) (lf 221197)) (node (lf 125907840344261) (lf 8043699260418551283784) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603340847750594596) (lf 6493992581253686394892) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3490145)) (node (node (lf 100067236438178) (lf 981901273039798312) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958095) (lf 7674611231267590848538) (lf 1958095) (lf 1958095)) (lf 116557561364520))) (node (node (node (lf 106507) (lf 1026930675532202056) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 1116992771199549494) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995625029) (lf 1103486374122078256) (lf 51132995625029) (lf 51132995625029)) (node (lf 3195149) (lf 7674755369545411149892) (lf 3195149) (lf 3195149))) (node (node (lf 1466515) (lf 8264916047727113371672) (lf 1466515) (lf 1466515)) (node (lf 12953575607) (lf 1117009263874179130) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 7305676339897124077576) (lf 15101305051) (lf 15101305051)) (lf 3440961)) (node (node (lf 1826975) (lf 864785690750451752) (lf 1826975) (lf 1826975)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 882806691430170636) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506539)) (node (node (lf 90068884532267569981440010) (lf 1117019159478976552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1103472077786349576) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 7231916400593078714404) (lf 1007715) (lf 1007715)) (lf 954857688331354156)))) (node (node (node (node (lf 1597573) (lf 1008906378532012043) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 8412580083304722071596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1103492968776024076) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 855785095410728998) (lf 2039929) (lf 2039929))) (node (node (lf 918828891447050372) (lf 1117009263874179083) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 20669825044) (lf 9150503894947532996662) (lf 20669825044) (lf 20669825044)) (node (lf 14899888326) (lf 1103496271069052996) (lf 14899888326) (lf 14899888326)) (lf 3162407)) (node (node (lf 1253523) (lf 83569997725720) (lf 1253523) (lf 1253523)) (node (lf 5033730115) (lf 900825485704495168) (lf 5033730115) (lf 5033730115)) (node (lf 1827023) (lf 8781541966586139164680) (lf 1827023) (lf 1827023)) (lf 3457357)) (node (node (lf 15235113123) (lf 109955995090984) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 9150566957436944203852) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084363) (lf 8781388850795878055956) (lf 61030211084363) (lf 61030211084363)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 125351036928011) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1103503964429336596) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941693) (lf 792726998811541546) (lf 1941693) (lf 1941693))) (node (node (lf 1695903) (lf 1035953265466703883) (lf 1695903) (lf 1695903)) (node (lf 12819292339) (lf 1026920777712959542) (lf 12819292339) (lf 12819292339)) (node (lf 51133398212635) (lf 6124949611188743929864) (lf 51133398212635) (lf 51133398212635)) (lf 3457325)) (node (node (lf 101165338624136) (lf 7822338305145354944536) (lf 101165338624136) (lf 101165338624136)) (node (lf 55530505183301) (lf 8486484164185122619456) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (lf 3227993)) (node (node (lf 125355869642884) (lf 954873077803057192) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 8486511196778003169364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941733) (lf 6272631660065350516762) (lf 1941733) (lf 1941733)) (lf 1008889885857349643))) (node (node (node (lf 40134926082057) (lf 1035933474257109003) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 134702523793446) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 981868287690604568) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 1008916274136809530) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 7231862342004387381256) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424567)) (node (node (lf 1279072873453092876) (lf 8412724187497681911832) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747289221) (lf 918844282260521032) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 7674584201973245181964) (lf 15369789637) (lf 15369789637)) (lf 3424613)) (node (node (lf 1035927981531652258) (lf 116555346772008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 1117012562409242714) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 891813891624452122) (lf 1958125) (lf 1958125)) (lf 126450682626059))) (node (node (node (lf 1155211) (lf 1008918476045942860) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 8043645207327418089526) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429731908) (lf 1103496269726875696) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3244303) (lf 1071965570348023878) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 819738698957897752) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 119853881704506) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 7231916385199915925512) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 794649) (lf 981879282806915112) (lf 794649) (lf 794649)) (node (lf 13490512067) (lf 9150593976835685220424) (lf 13490512067) (lf 13490512067)) (node (lf 16040911047) (lf 101164465717260) (lf 16040911047) (lf 16040911047)) (lf 3309935)) (node (node (lf 95668988559498) (lf 7822239236948668891180) (lf 95668988559498) (lf 95668988559498)) (node (lf 8117504253868195217548) (lf 1103486371437723656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 792723700276658212) (lf 811059) (lf 811059)) (lf 1026915279751708683)))) (node (node (node (node (lf 1335443) (lf 1035927976698888203) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 8043681230626878980140) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1103512759985618956) (lf 13893198023) (lf 13893198023)) (node (lf 25233924184) (lf 936849888703545382) (lf 25233924184) (lf 25233924184))) (node (node (lf 647179) (lf 1035947767908483083) (lf 647179) (lf 647179)) (node (lf 1396149973036711974) (lf 8486457137089800208438) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 66526426865737) (lf 1103496271203270726) (lf 66526426865737) (lf 66526426865737)) (lf 3326247)) (node (node (lf 1499283) (lf 7822284261949826400280) (lf 1499283) (lf 1499283)) (node (lf 13624713411) (lf 8412634137495366893632) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 6051198665889813790732) (lf 6510338137) (lf 6510338137)) (lf 3244369)) (node (node (lf 3020234789) (lf 125351036928040) (lf 3020234789) (lf 3020234789)) (node (lf 110514274869385) (lf 9150593979034708475980) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609034) (lf 7305676346494193844244) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 7114014731) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8486457131592242069548) (lf 7449468971) (lf 7449468971)) (node (lf 14027432137) (lf 1103473179177041956) (lf 14027432137) (lf 14027432137)) (node (lf 1949918) (lf 882798991359115306) (lf 1949918) (lf 1949918))) (node (node (lf 1140957193) (lf 126450951569419) (lf 1140957193) (lf 1140957193)) (node (lf 106115288719513) (lf 1116992771199942710) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961242) (lf 6051198663690790535176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211569)) (node (node (lf 6107389979) (lf 918817893981454360) (lf 6107389979) (lf 6107389979)) (node (lf 55530505150469) (lf 8486511185782886891584) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 828747003226963980) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 56628540153895) (lf 1035937872303685672) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 1026937270387376212) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 6272640667264605274138) (lf 15906676909) (lf 15906676909)) (lf 94560953106443))) (node (node (node (lf 79791760605869320014209030) (lf 1116998270033264704) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416622121) (lf 1116987273641803820) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 1103492970520854566) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 108863999901766) (lf 3383707) (lf 3383707))) (node (node (lf 936845489248239752) (lf 83569997578264) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12886450348) (lf 1117002666804314170) (lf 12886450348) (lf 12886450348)) (node (lf 6241869901) (lf 738665111585325064) (lf 6241869901) (lf 6241869901)) (lf 3391803)) (node (node (lf 778271) (lf 8486529178191163850776) (lf 778271) (lf 778271)) (node (lf 7822338331541218279556) (lf 8412670170690432434248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 7453232280287582666764) (lf 15369543845) (lf 15369543845)) (lf 3408231)) (node (node (lf 26940786647049) (lf 1035947767908483112) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 1035951066711900256) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941713) (lf 7453376403172240179226) (lf 1941713) (lf 1941713)) (lf 819749699509993516))) (node (node (node (lf 1155085) (lf 1035940073810214988) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7527172402059630149686) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429617172) (lf 134702926594110) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3195163)) (node (node (lf 5704458261) (lf 8043600154838469885976) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 123152416636986) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 882806691161735176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 10625756967207314849808) (lf 94565113888808) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 15503843527) (lf 1035937872572366920) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 6125012668180596998164) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 24741897609229) (lf 819749697295401004) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1103496267042521096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 999900283352629284) (lf 2007251) (lf 2007251)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 286731) (lf 864791193341919286) (lf 286731) (lf 286731)) (node (lf 11068262641749675245580) (lf 1026915279751823404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 1103466580496564236) (lf 7449747535) (lf 7449747535)) (node (lf 134155586912434) (lf 7674737337554715590692) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 112709673787525) (lf 981901276328181844) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388643) (lf 8486403093894271664182) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 16443179096) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3440925)) (node (node (lf 83572884127876) (lf 864774695634288664) (lf 83572884127876) (lf 83572884127876)) (node (lf 869299194305118384) (lf 136347495776314) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321435) (lf 1071957875511640072) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 11476967587) (lf 954863182198259752) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8412670172889455689804) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892553) (lf 7674539170375017906196) (lf 1892553) (lf 1892553)) (lf 3408249))) (node (node (node (lf 872488965) (lf 109960491499578) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 9150485875051465343020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1103486372243030036) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 7674728331454972461094) (lf 1007725) (lf 1007725))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 981884781439172662) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769369) (lf 1103503968455868496) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 5972893717) (lf 7527172385566955733016) (lf 5972893717) (lf 5972893717)) (node (lf 15235342531) (lf 8265096213702441074752) (lf 15235342531) (lf 15235342531)) (node (lf 15101313244) (lf 7010429357724455305228) (lf 15101313244) (lf 15101313244)) (lf 3342675)) (node (node (lf 125905692565667) (lf 954868679756480552) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 1117004865827848268) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 101165002588180) (lf 1941613) (lf 1941613)) (lf 116557561364487))) (node (node (node (lf 11074183301) (lf 954868679756480523) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 981879283881033772) (lf 11879702695) (lf 11879702695)) (node (lf 15101206729) (lf 1103489671851704356) (lf 15101206729) (lf 15101206729)) (node (lf 3187075) (lf 1071957878195994672) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 774702701744554008) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1008911876090232890) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 6051225685288554807304) (lf 121510733373595) (lf 121510733373595)) (lf 3391797)) (node (node (lf 119857170497674) (lf 8486457120597125791768) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311491) (lf 9150620994035402981440) (lf 125907840311491) (lf 125907840311491)) (node (lf 55531981545509) (lf 693631314334793740) (lf 55531981545509) (lf 55531981545509)) (lf 3277151)) (node (node (lf 88859811120685952419553286) (lf 1026932871938015272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982089117834) (lf 8412724223781565628506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1648378493358686254) (lf 7231889373497756303386) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 105562444922920))) (node (node (node (lf 109961364447364) (lf 981894679258415176) (lf 109961364447364) (lf 109961364447364)) (node (lf 11215841098488869093392) (lf 1008906378532044854) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1103489672254357546) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 11732412989545260630046) (lf 1008922871206674490) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 747672310840082440) (lf 6241820749) (lf 6241820749)) (lf 3277119)) (node (node (lf 12819095707) (lf 1116976278525526040) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8412697192288196706376) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7453277316283856453644) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 58827831877675) (lf 123152416636968) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849485) (lf 1117019159479009382) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 7453250307880231714852) (lf 974947) (lf 974947)) (lf 918828887084204043)))) (node (node (node (node (lf 1138821) (lf 954863185889493046) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 134702523580428) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 828755801064947750) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 1035944471856726100) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 20669939748) (lf 8265060179407863906358) (lf 20669939748) (lf 20669939748)) (node (lf 1827027) (lf 1103503967247908926) (lf 1827027) (lf 1827027)) (lf 3277089)) (node (node (lf 116558232961156) (lf 1008889885857628184) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115490054320) (lf 8265042170506912530496) (lf 106115490054320) (lf 106115490054320)) (node (lf 1827035) (lf 8781532959386884407304) (lf 1827035) (lf 1827035)) (lf 3293515)) (node (node (lf 12013854883) (lf 1035927976698888232) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 8265123241897275113548) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711983305) (lf 6493992585651732906004) (lf 16711983305) (lf 16711983305)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 116557561364538) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 8412634126500250615852) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 1103492969312894996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 936839987864404006) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 123154631311456) (lf 1433739) (lf 1433739)) (node (lf 12819308727) (lf 1008906379203444790) (lf 12819308727) (lf 12819308727)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 12416393365) (lf 8486403077401597247512) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7674512144379207122956) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 1026915284114751620) (lf 105560230330408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 981901274113589332) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 882786896731209748) (lf 7315693645) (lf 7315693645)) (lf 900803497686532120))) (node (node (node (lf 319495) (lf 1008911876090232843) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 1008900881645305900) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 134701180977188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293443) (lf 7674755358550294872112) (lf 3293443) (lf 3293443))) (node (node (lf 5436219409) (lf 900803493189976088) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 918844280247222330) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 828747002958528520) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522869)) (node (node (lf 1812111373) (lf 8412697165899917639704) (lf 1812111373) (lf 1812111373)) (node (lf 125908377215173) (lf 8265060189303468556360) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 126455515504802) (lf 1008922871206674472) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928551710789) (lf 1026940568922259546) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958063) (lf 765696604954247194) (lf 1958063) (lf 1958063)) (lf 123151745089547))) (node (node (node (lf 221195) (lf 1117002668079775816) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 7379562420672666271798) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 1103489672657010736) (lf 51133264076821) (lf 51133264076821)) (node (lf 3244301) (lf 936856480538820676) (lf 3244301) (lf 3244301))) (node (node (lf 1728659) (lf 8412490000317058220056) (lf 1728659) (lf 1728659)) (node (lf 12953575599) (lf 1008926169741606970) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 7453250292487068925960) (lf 14832853205) (lf 14832853205)) (lf 3522881)) (node (node (lf 14966841503) (lf 900814488306286632) (lf 14966841503) (lf 14966841503)) (node (lf 12027736542807803314182) (lf 8412724213885960978504) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911075) (lf 891813890684928012) (lf 16040911075) (lf 16040911075)) (lf 3539307)) (node (node (lf 783720904639398026) (lf 136347495776296) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1103473177297993736) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007699) (lf 7305703376888051138596) (lf 1007699) (lf 1007699)) (lf 981879282806915083)))) (node (node (node (node (lf 1204363) (lf 1008906381418037302) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 864785693569187884) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 1103496267310956556) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 882806693175001126) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 139275) (lf 1117009265149542484) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 134703328460868) (lf 53332287332425) (lf 53332287332425)) (lf 3211559)) (node (node (lf 1302681) (lf 1116976278525132824) (lf 1302681) (lf 1302681)) (node (lf 5570601027) (lf 9150485886046581620800) (lf 5570601027) (lf 5570601027)) (node (lf 1826975) (lf 936823495189987336) (lf 1826975) (lf 1826975)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 116553870164008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 8412724216084984234060) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 59930565173323) (lf 6494001592850987663380) (lf 59930565173323) (lf 59930565173323)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 125353654517818) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 8043735273822407524396) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 1103472078994309146) (lf 14027448525) (lf 14027448525)) (node (lf 1810621) (lf 101166478983210) (lf 1810621) (lf 1810621))) (node (node (lf 1695919) (lf 125351439925259) (lf 1695919) (lf 1695919)) (node (lf 12282388647) (lf 9150611981338590085174) (lf 12282388647) (lf 12282388647)) (node (lf 52232909840411) (lf 6493884492663606050824) (lf 52232909840411) (lf 52232909840411)) (lf 3506477)) (node (node (lf 1269787) (lf 8043699234030272217112) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 981890278997311552) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 6051225687487578062860) (lf 7181459491) (lf 7181459491)) (lf 3277145)) (node (node (lf 1368103) (lf 981894675969933352) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1008922871877861460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 6493992588950267789338) (lf 1941709) (lf 1941709)) (lf 1008889888743620632))) (node (node (node (lf 79790579942186610048679940) (lf 1035933476740448320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 12470404363979179180050) (lf 101166210834470) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 1008889885857480728) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957843482) (lf 1026930672914726970) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 7305649318299359805448) (lf 1810525) (lf 1810525)) (lf 3473719)) (node (node (lf 1302559) (lf 8486511163792654336024) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 9150503904843137646664) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 738667310608580620) (lf 15369789605) (lf 15369789605)) (lf 3457381)) (node (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 8486529217773582450784) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958097) (lf 909828290133966874) (lf 1958097) (lf 1958097)) (lf 126453166161960))) (node (node (node (lf 1269899) (lf 1026932871938015243) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 8412580088802280210486) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731860) (lf 134701986283568) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3260687)) (node (node (lf 172051) (lf 7379517368183718068248) (lf 172051) (lf 172051)) (node (lf 864796144030826654) (lf 1117012562409111610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 7305703361494888349704) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 794641) (lf 1008900880973791272) (lf 794641) (lf 794641)) (node (lf 13893181639) (lf 8486529204579442917448) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 7453376395475658784780) (lf 16040911015) (lf 16040911015)) (lf 3342703)) (node (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1103489669972656136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 891813892295540772) (lf 679987) (lf 679987)) (lf 1035922479140667403)))) (node (node (node (node (lf 1597587) (lf 100064887128118) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 8265042159511796252716) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 16712106168) (lf 101166210547750) (lf 16712106168) (lf 16712106168))) (node (node (lf 385055) (lf 1035947770391609434) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 954863183674900534) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972287513) (lf 134703462678598) (lf 48933972287513) (lf 48933972287513)) (lf 3408169)) (node (node (lf 1499295) (lf 8265006119719660945432) (lf 1499295) (lf 1499295)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 6124985642184786214924) (lf 6510338129) (lf 6510338129)) (lf 3260753)) (node (node (lf 55528357437477) (lf 7114014760) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 1026932872340865100) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133265261609002) (lf 765693306419363860) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 9329000506) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 954857686116761644) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1103475378200330276) (lf 114912724066449) (lf 114912724066449)) (node (lf 1949886) (lf 891806190613872682) (lf 1949886) (lf 1949886))) (node (node (lf 139277) (lf 1117019159478976519) (lf 139277) (lf 139277)) (node (lf 136902151184567) (lf 900825483422728250) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 6124985639985762959368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244337)) (node (node (lf 50031738740763) (lf 9150503878454858579992) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 1008911876761583680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 7010456379322219577356) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 56628540137507) (lf 109958276907048) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 9150611997831264501844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 828753601236353050) (lf 15906480301) (lf 15906480301)) (lf 94567328481320))) (node (node (node (lf 110511187435657) (lf 918844284475113544) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 864791188308705334) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1103496269055787046) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 1116976278524985368) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1008918473160097850) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 828753600028393480) (lf 761947) (lf 761947)) (lf 3440955)) (node (node (lf 4228112411) (lf 1026904285038542872) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 8486457146985404858440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 828755799320117260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)) (node (node (lf 1333091880732508196) (lf 119853881704488) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082885) (lf 9150621011627589025888) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941681) (lf 828753601907441700) (lf 1941681) (lf 1941681)) (lf 94561892663307))) (node (node (node (lf 3020005381) (lf 112157300195339) (lf 3020005381) (lf 3020005381)) (node (lf 450611) (lf 7822320307239519846454) (lf 450611) (lf 450611)) (node (lf 117112149942421) (lf 134703329247300) (lf 117112149942421) (lf 117112149942421)) (lf 3277083)) (node (node (lf 172037) (lf 8264961083723387158552) (lf 172037) (lf 172037)) (node (lf 106115691421881) (lf 1117015860944044090) (lf 106115691421881) (lf 106115691421881)) (node (lf 1576312652513886238) (lf 891813890416492552) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3227975)) (node (node (lf 2617548835) (lf 1116987273641295912) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278210) (lf 9150620998433449492552) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1071983720075411622) (lf 828747003763834900) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627)) (node (node (lf 59926403964965) (lf 9150404810258172526636) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 134699301928968) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1071957877390688292) (lf 2007219) (lf 2007219)) (lf 1116987274916986924))))))
set_option maxRecDepth 524288 in
private def p29409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ca242c60d0909023e03a808e811b01d4046409380ea024a2afc60b0abd122e306848a890f183424344838c1a120a244c60d0911051603b8144828701dc0a1414780ee051a7bac12f1ee93a9601e8ea49d5303647544f4984ae3d227dfc20b1f7b1b2c35ac7790d693eee17d823504d53de60ed8f789f730b6c1124fb78b7e08927dac14d029634b27a1c23501960bec1314f3180723d0a353cf310d4d1c4637487108dff00ec37f4677830a095427ec577039d028e05186770ee61d1c27e4f459e8a07b2748c0791d2112e601e8064896b12e425a8e929f6710642f14fb180723ebe2c380649f5b19dc0514f4382623d0a7d5c3a300c93ea606d841701713e9e06d8fa5883202e234ac69501051bfe09680608ceb028c33a87830dfe3e2a7d1cf190cbd194602680730ca23e327d0c77d0eb93e7e18c83b6838f071c0514f0784723c1a385c7950e153e7603c824501710f0e03d83c28ce3013405186710f26197c02d80031e113e6e13b80b89f33028c33886750f261e0c32f86ff00b200141b543c780f60f1a37dc6fb0f261c642194f97848e02e27cac39108591a36346817c9f27009c0414679814619e47c8c7490eea171a7c6c401009a0c647c64f8f809a3e361c5836c9f133e240514f8b809a0e2c1b84f898cea198c02d467b8cf6028a1dbc59b076d3a8628f8ea09f0f198c38e464b809a192a7c2c67101453e0e2c081ac9f0307dc1334f099e1207123bec79b0efa17e27bfc04d03b200ac02b4f7d84ea0c2a7bdc6630d7d3de617d826a9e4f147c21941c79e4e071a373c7730dcd3c4e00680a31e261922356c7490d593c6e03c8f1a9ee3061c7b846f78f061bda7bbc18704513dd60718f468e0b1ba438246958d2a028a7b9c043042a061c0d546738ce6028a750c0a308663a843384f6580f23d927b8c079041e07ca7b7c27504513c8e0c28f229edb198c33741e9859e07a27b5c07103d11a86350878c9e571e6c79546a18ef21a840ef46dd8f361b72363c7870f361b1c7a74f698a4210ca7b3c0d3043209ea787c07501a608647874f65831a09340fa4f6381f204044a44f618c323d7e31587870f361e627aec6cb1eb71de43504f599e660a42797c0a71e5d3d5e09783089eab091c780473b8f361cea3c4c78b0f113d4e33c80a29ea3111c29647298f361ca27a7c28105213d3622085e29e970a04147465d850219727a4c41b0171195606886549e8f05ac15781209e7b0a0479e4f4581463c4c35346a58f261a927a1c0d100c13d0606c83ab00d13cfe0c1856703911a663c186988d1b1a34331c7830cc53cf61478ee705a91b6e3d286da9e770a3c799cef30c313cae363828e8cdb1e543364e938bf218ac749877a9e531e543534f279e561a6234dc04f1e651a5633887930cd5195603a8f268ca31c1405186550cf5191e34a869b0c8e194432f87031e513ce633a80a28c97028c33886750c8e192c32f86ff1e533ca402d4f378f061bfa79ac69b0e921c0a799c18303893aa601e8ea89e631e5435e4f2f80760182796c07b082a02e2795c7830ce91b0e32886c29e5300141b64f0380ea3c0a793c03901193c962cd84b713bd3c1602b80a31e0a197a791c253055a073233fc7730cfd3c861cc835e9e1b3c3434a4f1f8f261a5233ec7950cf93c7603c824f1e37061c0fa4f198f261bea78bc0a30cea192c37f836a9e2b028c33e8f138f2a19ca788c0a704f53c3e021808c9e1b1e4c32f41b580f206d2758c07b1d613c2e328869a8ecf1e6c3b34f098d36028c3288678836b093c0f841ad835a004c0da414980ee0522783c1830385052607581489e0b1e4c3384f0380820232780c18503993bfe00a802103550e9e01f83a68f2f1e5c3154efd80ee052277dc4db1dc13be62e4863e8db318341a584f70905196e32d86d88cbb0b5436d865d0f0a1862773cee70db5187e306861e9def063c0c886068cb311dc30dc72f0c3619643c74ef58c1e185a779c7871de31e6c36346578f12195c37682fc9ddf03d41484eed8c120afc30f4eeb9d66008a368c7a50da13ba630886189dcf1e943624eb585221b263158eb50d913b9607a8ee384fe0a42770c45308ed3b7e2db86389dbb09fc0de829e8eff1dfc2fc4edb888a178a395c78b0e553b6602381ae8e731e9439c4ed78cae1b541504ed5897a17e439e878b0efd3b4e76486069da31a1c767c78b0d913b361858ecb84f209c405c45d58baa18e2764c01d003e150a763c24d03dd3b1627b85bb06a60fca501c2db14053a7e1918e9e9d8701ec20e8323078d3b06083801d03613afe16d86389d7b0dfc2b886069d7702c40114eb98aa63ade31587551d6b1e2c3ce4eb38312062c3034eb1883e0f1a757c42701713ab627a83f88e8b1e4c3a24eab89ea0ff2754c3ab00c93a9e304861e9d4b035c0324ea387520192750c7930e313a7e03d841d077d3a6e03d831d1d353a7620b839906360dfa1d3c0d9074e019274dc3df082a0efa74cc62b05fa1e643cd86ea9d2f137431183b10b563a5625d862b0e723a4e3d287969d2309440f84e8f8c4616ac1d885a09d1b18642a68e8b8f0e1d4e3cd87529d1318ac35a87790f3d3a1e27a86389d0b188c26e83b109813a0e26c84bc828b03cc0a24e818946187273fc6110c3539f622e845f004539ee2f5828e9cf3189414282e105a539de0c6824d03a9) (ReplayFast.packedGroup 6 0x3b3c7a748c18bee0a4245ec72b08ed22a63c38616913b1e2423b85e90c2d21ee29e853b004520e622d84cc8d071184267465d917a1974454887b113a141c34187430dca01bc03888392062190a43dc65d1152142443d48b584de3e6a43dc6830e7e1d9432e88a9116a13d443d863d00e2170474788bc916b197429388a890731a0c39f87650e861b94037807300e217042d285f505b220e2341c06f00e61a0c22888b5113a137c26048b588c21a0a446c4db20491dbe2e780b88d07197445485090d06149432e88a90a1218f42e685cf0c821a0c035844d088202e443d816709d6133c3b7889c90ab1ad4370481d820205523fbc6b904151ee63b2877a8edf1974454868300de01cc81284bf0982223427d8451092a149474e84828d0701bc03984d709da13cc817465da0721dbc34186e30e8201bc0ba87b902f2215431b8627116a0b7c1768839103a40f43fb8275061e0b0c32e88c0a05f2274812888c8d071a0c82048b58ede40e4314806f00e6190427d84bf117a22742d5902e8d071dbc31b90390c5201bc03990330c8213ec45a86830e7212fc44e84f110f616cc7be87f6916b18dc314806f00da05541858101111a13dc43d85b304ea1fda3b7d0390ede22d42d488bc8edf1dbc305903d0fee3afc820c17910a940fe36d8682a07b40e42d688bca073139481c503b8c56179430b503980de01c441c90378c4a1e5c14086db05b140d62878640a06701bc038903185be0b5c41c502f89e221ea814c28105b11dbe2d3876f20521ba445e86210f2d1f560398071204d1dbe2d3807300da01c4271887b0b7e16ec3fb88bd116a14cc2d1876f0d72082c0cf87d4a05b3d7c30b502b8832113405c502980e601c42da88b5117a409e29985a2a04b114c2605023809e1c0c79b8f0b1e72001c0e25021802206aa80fc6350c6e0fca80ec4f109a53e867d0856aa037011404742e7859e0b9a80cc3c3078e0c747555017808e06c280ac36d1f46016a809c60b0361393606083d10062020a725c02d070e0db4724cfa300b135e66bc8e4d072639226bcc387071a392a6bbcd790ace35da808c039011d403e0b280eb028513262df83fa828b13240a24ea381ae00fc751500d825e0482805c46109da14142665009826a0482803c0c300620f5404140f38286052407984cca00b00ac02d457b8af6181a801c5430c0d40061558325864e0c943034f4580e208ec1678f449fff105c1bf4ffd88b2120a7fdc76b0e7a12ea7fcc5cd0c793fde0bf8f7f1e1a070a7fac39b06fd3fce20287089b0b36146a14ff1860a18e27f7c5090c813fb61ca80591fd719a439184329fd305b40904fe782623d1c00880609fcb05ac1248303055e0bda6c2c1531b093f8e26c87269fc302dc2274fdf82de0bda7eec24902de3e9a757c16f1d5d1a4e0c081eb0d2606927edc4590db13f66290842c9faf0c4c1b54f4982d63d227eac2b50c0d3abe12b8eae9fa7155c3034fd185020b4a7e7c4f709093f3675981b08bbb105c22742218bba18e210fc221043e18e27e5c0d507de023a7e4c02106bd3f1e384867b0cbe1c1402d800506d50b461688e929f8b13dc31c4f9f9d6606ca7cac66300b53e4e17b82570c793e3e189836c844f038c0904223844e18d41114f8586360e6c1b04f3f8e3210b279eceb70aa13cd639c84ba9e4f03a43034f0985f20bda760c31b06c10c7e190831f0c0d3a0e284863c8f4b0a7c354c6d10d891a4e34986a88f471e643a685228f4304bc083479f9e6a0db234ac06d0d291e760278f08838f013c0e3465d8c221972328c4090ca1191e028864683d301c40f4479b81923e523cac4051e4d0ede03983b68f2701cc7cf478b8826140a3c1c0511e7d1e060238ec08eff100c7c7477980da3e4a3bbc6251e79016e026805a80af013402b4059809a016202ec04d00b9169631085a48b4318842d045a38c42168a2cfc6210b3d1676310859c897f188c25f44bb8c4612ea0e1c04f0385020e036808283d701c40f5414180de05021b7c05106dd0db6028836c876b01cc1da436b80a20daa1b9c05106e50dc602883708393013c0e441c5809e07121d9c073076507b603881ec85a7189416944c18c46130225ec62309791dd63118e8285b3189416c42d78c4a0b5a16ac62505a91dae3c5877e8ebf1e2c3af46d58f161b523aac78b0ea91d3e3cd87808e271e6c38946858f361a1239ac7830e691a4e3c186928e131e4c7c246f18f261c22377c6f10ddd1b9637886e48d9f1bc436746b98de21ae2351c6f10d451a2e378868a8e9b1d3c3a647418e9e1d02397c74f0e5d1c5e3a787168d131d3c34447658ef21daa3b0c7790ec11c563bc87148e0f1de438347578ef21d5a392c7a50e491ba63d2876488af1ba422b47738dd21dda3a5c6e90e951c8e37487228df31ba437c47498e921dd2329c7730ca51d1e3b987468e6f1dcc39b468f8ee61a3a324c7950c911bd63ca86f48d231e54348462b8f4618aa3ccc7a10c551e063cc862a8ef71e7c31547278f3a18aa2fcc7810bf11c963bd85f888af1c9c22b46538e4a115a006c6530019193e327800c8c9b193400646498c9200327e1c24f03e93c1e0278f069f83034401c80609d8f01e476343bf80f60efa04ac0750129024603a8090878301ec1e043c580f60f120fac07903e907be03c81ee83e301e40f841f380f2)) (q (ReplayFast.packedGroup 6 0x48407f88090fba04f416f87e503aa18fa409d013045507562e08821050a02bc03a807900323be40ea88c3118a14d4409881f0ffe0b6c417c5b90451207e2d681e705b2167c40dc7650dc1204e03c807704ea1f6c40981bd1b79204e3ff81e711891f961618ea68fbb229c40982e11d4e0b0c42641778ef61d5c2a540ff81fe05dc16f87dd103618dc18547dd903e1b6407f817705be135c3128fef0c7e3be442885c1100e0b8442c88570fba1f92415c7650b3d201e0bc8806903f01d407f86330c6e01e4114817710370b7c2ec863e901f14e4303480b84561fc6007801903611f7629a85ad03ce1ee63dc859e8f4f20ac30c417785ca03fc26b86370db2189400b80ad024220240bb812f061e09d43d3813d1036207c3ee8ccf10151e9e312881311461fc4142908a82ef1b6407f81770502202426b86250e9e18ac36986e505aa04f43d388129017079c82d480980f601dc230850f09a907fe312874e82ef1b6407f82e50c6e18cc03a807910120a1430881770452360415081010da63bc436e828f05aa0b4c09e81ff0fe213bc3f6417781fe1b64172817710123f94142807b00ea1e9c728861b0da604f47da86dd105e0b4c2cc88af09de228a404c6370c6601d403c8ccf1ede1f720bbc017015a04840bb86371ead1e9e30882a08c9318948454201802e02b410042f79de23d2a172c0ad015e0bdc00b8201824201d40bb812f1ad601dc6e940ff9c6e1b64100903101fe204c14282e505be1f84443861b8c223752172ce37206205dc7f78887101201d403c82cf1ac6053c6cf417780ea426c17240ff815a080481886d9015e03fc17b81770c363fbc6a2461b827a0b9603a80771a7d03fe3f0820120621b6407f880f02ef04f440440ff85f202b400b90310242048c0578075003201dc76b8131039a04f440480ff111212740808d1b1976360401380bd00b20b9434640ff827a202430882852062206c16f861b0f4e190424984a31eb201ec03a806b00f201dc07f80f702a6350c69c8cb11a7635040bb805903060c64324480980ea01dc4048d888c37126430d880a9daf04f4728c07500ee34f40a98d7e9bab0a84433c6171057196c3c8481b8c220a1440bc13d05aa3b5c36f480b89b201d403b8453093211dc404c1531a8d080605680171c6e1b6409080f5025e080416f87e110ce375422c8483105618946c0881709be04f4251828105aa2024372834b069e18ac40585af1035375600b800f021d219e07a8d8110251f8628485268403005c0568121025e03d471b86d90c4a003c84e82011026394414282db0fe2043c22c84830fc20a443678fef11361394251862b10ce16cc2d8834b069e2e42100c6d9027a080407a90968403424c00b80ad024204b409786d90246003c00c828b021e11641004ccf8b5a207a100c0b1003601dc3f08201199e0e041c68ebd1ba942768498017015a048409780f51c6e1b6431c83090b4e394484bc62509be42561408eb49ca3005c0568121025e39444095093802e003c306810e9ca3424c4264e3780f601dc6ebc46109a5080603d807500f201dc6eb8d3d1b8a333c1e980bf0402376e01380591eda1de26c0c611050a0a4435482a0910f221c24c889a915f224c24c88ae901f203c24c88169a8b214424c884905c2203a428c85105c2205a3f0c07900ee376c71b82cf1ca11f0e0a9814b1a891b663e190950db21f846bac2db04ea0c3a45ec8bd0e4d20de82684748db320bc36c8832905f3a0c284852b0a4e176c413c637061d1b6675388431056128c36c858d104d20ae03a80771bb605346ba46d9906e07dc03a800f0032128c24c8827105e116436c882b010206cc0d18d4e90071d4c3a785ed0a991f0e00b80ad024202bc3e1884305860bdc84b88248f87200c308827f002e02b4090812f026202bc00c81cd0f86052c7ac47c38f8601d4007801900ee3d640808153105e34e4658903d03b241a469b4d3f9b02054c69f509b8296053469350998b5e3d8284ac825100602b405782f7212701d484a90931ad705346b550979fde05e4419509580ee374c849c17905c23fbc4195091849a06340e7508f848e421a846c9d113860cd44da508b8b5a079c3cb86db05a542260c981950c0d421e0c281ce9feb0c6c7fa5085881a0c642b38372a107159c1b8508187820f1c83fc4f10d0541f6039840b0e1141ee28d85009b4b059c0a14da39b4a0e446d14e8b9d16186283cc3cd079634a2736c335076239b283bcf5f1cfd41d6298853515693926724836a858b0b1475342a5884a18f214ec29d0bd60a92839c047021917162cd85c4a0e301e412780b8a0df03c4836c50f1df919263248660a0d7012c834c55d0361419e0258022a0cb09cc16d85bf011208a2353c23104c61a9c7b55063846206040fc81eaa0c302dc05581cf0026019282bc41d20ad087610e80d30121417e298854ca0bb13cc31c411189e6120a085c1110022042a82dc62b0dca0b5a82cc45b0905415e191837ea0ab1d543b45053852617d42a843658b6a18e21adc35b002a0d92828c0d50121413e13f86cf051d41363978798a09713bc22d8484a09316a43ea50478e521d4c2a585f308e9411622d8488a0870d4c2445041869e40f622c8486a0730d3c24550338ef61d942d1503188b21212817c6e90d6140961a9855e9f3703940a14e8f8dbe) (ReplayFast.packedGroup 6 0x1cc6b08091007233e667781dd0f79332e10e85b91d8e332c05481ef0026061c2ef85b500e601b46b38d5d19f2354a6b3c7e707920252665c5b91d8e08742da8ccb0bbe06b403680731aa635742da8cf99ace075c3de4cd984a202e2665c7e70792024a3dec7d103461ef23f7c7ef19b2076c6f847ef83ae076467c421d8b6a1f9c2dc86210792169c04b800900020274037807300da01c420f83c10786008400a831d0646132c0d981f31a7636d46e38dc90122414410e80d11b9a370c665838303ba016c32f8f1906da1fae29a90328fab3b44148476d8fce18cc2d3806f00e601b42dc85b50fea1f543b687170e820f6c25f832f06761fbc82c87eaa2ef16e43fc51758c4a1dea817c1a3041521de24480f505291f9e2da87e70b6e21da3f3c5b70b72169c03680710fce068c43f820b205e1f528b9c2ed0c7d45c60cf85b120bd45be12381d29f33007400881b09c933e6400080091c9145b61b090ff06bd45ae15481d0a2d318cc2db903106b5459e0c281d0a2cb031c32350f781aa024a7a1c1f91e85191e87b8646a2c711842878494a2c3143c341515f808e043a8aec4f30909250626f8940a2b7036c295515982022d728abc33b066e26ca7b4c3951ed145560bf823f038540460689010821300ec071812d0211454e107855d030e06ba8a8c45b099d453e0b48f9aa29b150401143b3862a0f2c1d9514b8aea4342763c18d1d8d41b60b380eb1dfa11848368494a29303ac7a35147802a041a806c0e3055640328a2c5fb0c023bdc12381cea287011404640c3871e0f5401880c308060c4c86b86fd1e6e1bd438e833f093610b28a0c03f0752018a89fc5af0a9542be3078531215e186289ec5310c321e1c3a9877d0c4e152a869c56721a544ee26d845308e9436e0bf90daa27303d469f51378cae187289ac1ab0abd357603680731ab9351e0a9814b1a8d44ce1f78220a263402c77e512f8c021222896c4f7091544ae0368233018219ea894c2030105449e0bf81c2a24b079c73c4e53a24a33fc1c98e52a24b0e341c28cfca2473bcc1484e638716398a890c3951cb5447e0c1879ca23b16c40d18295223735ac2a9469b84721a6a7fbc1d91fed33de1c28cf6a1b7075c86d411188b2044288ccf331dc5445e76b8f4ea22b07646fd511389ee3ff2888c5eb0521443e3c38ef11dc5360e6c1814d1a554436698814d1b11442e30b87250f09442629985a90a99441e77c8592a20b132c77e5103a20607640ee8e2f0bc2384a881cde31c1a076c2f08df4a2033bc414a50ff89ee40c287ec3871cad35060a9814b1a810d963058364a087116427b90429ebf18742d68f5ea1f70c641d94f2b9e561e1a65dc1a11e951b1e363861c996332c4657814d197532c60a9814b196143e68798cfea1ef002c0019014a1eb0f241b150f387160e4472950f18cbe3c641b550ef8b7a18e2725c3131c9543b60eb81d919f543ae6b5828ea1d33dec13350e7841e09ea872c2e51e9d438e0ed81d91bd543863ce90df80160dca409c63110254376332870107160dac0028058a1b708cc3ce46478c8e071286cc6010c0a065a86bc313070a0daa86ac17f21a709040e24f959f2a1c7275dcebb06fd4346212837ea19f15e484350cd863a0efa3a4c23701823ce2074c0e908b6043a387cef70399170e1da85c30e921c3a865c4b702814326231832b0c0d431e0098106a18b132c74f50c381a2019285fd0bf0d3943060f586af217f1dcc2e14ccf999e170a85ed0bb0c0d110e2218528a177108419583c0a17304dc1d784d0a16f1dec3b2859c8e7f1d9439f50b58dd21b12859c0f902022512858c1cf003202e2857c7870ea6152a76ac4df0c460a1409e8ed4a15b116430350a78b5e429a829c03b00cd11e619b905308f217cc2fb85511ad60a42829c72d0e621d5c3679052a15714cc2a547c78bd217ac3e350a985da1902853c3350a9542960228094a147383c70d859b1c454286272902ca13f0b7c77c509d85be18fa6afc2031abd3c4e18c8f12910f13d444350978c561b3c84b45f98bf2426e3978474a12f068c7a548518b662142849c2df1c6d422e3a787870c3935fe6bf814d1a49416e16f8fee910f16dc4434f6f8c223d827abc7870c313b861488ed78d9e1e4430b47fb8b561fea728cecf052138de2e0863e9bab01d40078079003206c41154dd380ea01e411482230b7a1fc26c0c54d1ad71d5c365482f85b601d403c8275105d351613f80f9052134fe2799030999f1d247a948af9d9e3d2a451c14d1a3922763648f4a85ef185c17b87868fa706740d187d2910f01ec03a844107f121663cc87270e5e2272428c5ad1101205e24d8ee0840301ec03b84ef0401201e1d885a28f8f11dc36cc29105cb1b3c398420188b6134a0eac00f003206aa07fc0ad00ea005c03c81210db203fc0ea82e5040220243e38fe505861f6c453813d0eee06640ce82230ffd1f1e36c80ff03aa20247538821114e0a1426f813d05aa1b8c3a087c70bd2184c25e88c309f61f762e4863c8f8f1b640ea80ff1d4e20841428809102e229a2b7c02700ad0b9617281d581fe1b6400b80ad024202bc00c82df10121f7409e81d51fde214442c86090c7e1904753848f025e073414586070ade221c40382e10f8e06f442b488780ea01dc6be81531a71216641082e110b9075636c80ad002e))) (q (q (ReplayFast.packedGroup 6 0x48f42d585ad146948f652e85b3174d3bbe22885f71ddd48ee0ce828ea47314f429c8eba9ddf3bbc24452379d6606aa91ac1a112f948ce0ce91d6906f188c41b5231863a0f12728ce510bca17c477050eb8bd643aa894d1290c3948be07a904a94ab16c452a522d834606844bb522ba456137426c8b9ca4572f342718b9494ab068c52a52298a82181a913cbd109b22f6a912c1a3034225fa911c4e509be2f32291c42b0a4548860d18974a4273b3c3aa8293242615423eac27f01f21f540aa521f89de116c241904b063a4876024835ea43713945a04e51a05a1c9c2f58e50a433184488c5217833a278a90ace8d0bd645da909c32f01ea1222908c4eb09ca2e72906c4e52419483e27284eb163548362758b96a41713bc22d804b008e122289ac5b5226948265d98a3922e2273a903c5ab0b522e1a8fbc1a323ed40ce2dc9032a40b137c2728ba88caf195c30c52038c1e3d82900c2590bc53a2e2d48e8b2155426e84d875892db068c0d0896ca3ff3adc8554e7b8d9e39ea376c7550dd947f60258360906f114c41b510b84fe442a8fdc0fd08ed36560a783da9b23362c6ca85671b2147e624c8aaaa3cf13d48f351f7833a27428fac4470a5547ce36c847ca3e31b2c3ab905ea3df09fc3098724a3db1e1c778828f0bea3a328f5c46109293cae7958e7ea3d3067414a51e7888214928f2c27f23c7478c365828ea3c714cc3ab854ca16f170485b51e18c263d828efc63d0b8216728eec6211ec1476e0d191a4a3b3068c8ebc27f051d28be2d48a2ea26b008400a9134a3ab02041ed504f81b609ea52ad04f0c5528ce52a85b10b5e28ca52aca550b662e7a517c5ad0b5628ba744ce89041544d6195831d2269474e2af858d06b9474624c91aea39f13a427284eb17094736021808ea39713ac5c551c9834226c28dfc7590eb61b3c39791bf0525471e12c8224a38b126423b51c38b522c728e0c5eb0c3146fe2fb847aa37b16ac2d48b96a37716ac2d48ba0a32b183c30c47c782021f1c8ca51b983320a3a8dbc1a120bd46d60809118a3671b34367872f0c5617bc23d51b18b5e42ba8d7c10108ed45162d5914488ef1f1c23b51ad88560f628d5c323083a0f028d4c4531ead469e0d091a58c42468e29985a923433adc2a64f2b84fe3caa8cfc6210a6616a485b519d9e9e0a4413f8a68a33705e40b98954a3333f6c2c9519784fe29aa8cad1290c2d464e8c88b6f095225528c8c4a3094e24b28c7c2db215946363b487552155462e07a8f4ea313118c01150278b52409a8c3c2cd1885461619583c69eaf188429a860f0efa3d5a8c1c625212946063978758a2ff108412881f500420f1a8bec499093a2dca8bdc115004545e60b2814888ef185c3c38ef10e5211da8bbcf2b0c3945ae3c4861ca2d31d3c39387871d9e44468888618a09b43241e34da3a09a11ea661cda31985454e362828ea28b14d47f3512b834244a68808786a2471194303510f82f22eda86ec5a91675432e00a81b0a1870de48b150ad8c1218e2841d0291dce3d2a83dc6cf052141be8878e7ea0a309fc08091231cfd40ce13a85e2a0131c9c7678ee29fcf18848194fcb892e12645bd4fbb892e12645c04fb182020a527d7c17512413da60808f4588fa0b9414a4ed18152029c0fa801d0285390e2908e42918318842d48ed088ef230423b4ed18a6640ca763cca51c87147c6554e41858e321a2e1c40d0b8538ee0b690089c67057c7a24dc38b6a45a26dac0c91ed1204e31688129acf032486e474980da1d226aec40520f535560b7906e85cf08ec173465181921942017c02f22513536027912a902f136c40b4cf982c2432a677c60d2159332e208908283d308ec0f44795819a1e5245bc0cb1f750ede20683b68f2710243c9478b82c61e2a3c1c23d0f05063e0c7916a9143012c8a943b388020eca43bc16922091fee06a808e8fef035c7f347eb81a23ec23f3c0d71f551de605e87788f7b15cc8a2476d8b661fea01cc039218505160b48144843b01047e540918122087403680730b7216d43b681ad1aa51db62da85b90f79191e1e183c108b60c74244421d8b7202443f383c900da01c42da8647015608741e08021002a1faa323c647012201b403885b90b6a06b43b647eb83661db63de8d4a8c8f16e43f383c90c6a18cc316876d0442191a3b6c013002a07bc05b83c08c8f1db432385a70c4201cc0388faf0fd61972323c5b90fce0f243238021078202dc0f846478b723b1c2da80910fce0f2404b809d013601b40f781b3016e094412283c106461ef46aa8d511ab232cc6a48d4d0716159c0ed86468feb159c3234091812221dc3fb80d501a202a42dc87e7079216d404b800100e601c485280950026010c0f78e431bce38ec6778e410fea0e447ca879490ef1f9c1e487f701560f0400a85b901291fde3f383c90b72024a3dec7bd0feb06840ce87f48edb1f9c31985a700e601b403891770b6a22dc0d1820b0d6e1c5c1ed832f06763ff444846b180de01c4814421d815202ac0f78021078102463f386330b4e01bc039806d00e213ec04891770b6a22dc0d1820b0d661ac435b8ecf0e721c5c25f83db11420cbc19d889108b621da048c4fb0b4e01b40388621043a332c04881990c561fdc3b640918bbe01c40398de700da35842da87e70b720f24719809101a233e2048c06d00e2) (ReplayFast.packedGroup 6 0x2eec24c8be280130024005879c9fb30e247ec5347809e0a8a7dcc5b91f714d162768507099d4d0e12a81d2a3db13bc8b050eba3da179c87551eda3da18629a0c10109d211da874c0c721d2016a99fc401085d06ce02581b2a677107c1df48eda67623b424c88e8a67b2904528849b11e54cee25384a114714a4629987570eca4a442a64f7d85b63df28b2c23322c946ee8dd8be50b5e2e9a7c4c04d1f114ce677b81d0a66f15e47fa5335881e435a7d2c0d902de3e92999c079049a02e2998c40906320daa997c0eb10ed4cb6189838508e20cfa995c0d5082a0f840478015077d45462779150a6530bb416453278b723afa992c0c700b54c8e170931ca64310440bf879ea63f0404771531d85020b5298dc285053d4c6627b8482a62f13a423e53158c4a0a0439253139de2189414087250e9e135c7775311850a0b8414f5291a40a06640f282249acf100c6b342e782be0b9a2cec5a90b3948162d49290a16b13a490250ab8b5242aa812c5bb204900be060802ea0b313b485a44b589de41621fbc62309690fd61fb863307e91e7e2b3879f21a54c2e1c8802d00b109b6139826d0171498e26e8726a0eb00ec0314aa78ba618fa535ca6b157a4c2c223844115122a4c988861d0f0e1ca43f084ed09e62a9c9318a9e94d74c2c4c884410b0a162c5498ab9156a41d42d781a124fe0a045355311893a2a7c987c4f30fc14c360808f4ea6173a0c7f7863b0a553b8607c8ee08edf17343b743bb87761332984c50b1ff14c1e17882ef017149568be8b6109462eda925c03f00cd448e03a807b07f520de96691228f6f136c41b47af8f6e128c25387ae8f6f1edc254886aa3a7492c92a45cb8b9607d26b1c53d1ac544e6115822d04de07d281bc1e7206d08260f38208a16b14143414e3583ce4b4c6f4d0b50b3d379689c8f4e9ad316cc2d68b209ac716d48e94d5f9c62357c6f24d579aae38d46b481fd1be9355e6ab81f90406358a6abcd5703f637a2057c0a5015e09ea15dc2bb260b04641665303848a07c2980c4610c0d4bfe89a83c0a5f302dc97c52fd83ce0b4a93bc0a724ed4bee12f81e29e2302cc78852f9815609ea97bd135078d4bd60c381f2a5e705940758120a5e302a405b844f0bc54bbe0f39082a043007481052d5a5aa2b5424e8ae6a5ab126496a52ed878a14ec18e855ea3a7004c01091d2a5d7273c0de8bb4a5d309d411652e78932242a972c275044a3f0c18552e38b3607aa96dc329077d46260779188a497492c25192daa5c316cc4e252df84a6073a96ec42306fd4b6e53f8a8309322a2a1eec42b07b94b664e089e90856272a96bd2cd0c0d438e01480588b87166c2e14cf386363aea669ccf319a6438c6ef41df833a077a96ac4a315a14b4e0ce8f4aa5a3287c24c8a1aa59b0a1c96652cf944e294424b8a40a59302d41bf4cf3a59233ca966c28900454b2e20c844ea4f309540e75257a4ae24a42538b5aa4af128424c892aa493495c9249279177111d62d58474a59307740eb8cdea58f11941448606a58b181415d5255a4aa2a82926d24d162e2cbc24b8b40a49b493424e8499161d33ce70890e319e54b0e145831e9c93014472452c180920432793c0e71e4d4afe231832ca57b03b4303501993d206f45ef4ead88ce0f021dccead20320ee475852bba576127425088e4a577286c25488e8a5734ae424e84a112614ae65b084a912914ade22984db24d94ad688d828ea5673fa424a52b18a66429a957c1a314b51676299859ca15f0cbc85752ad86764ab2946c5090fb949b69368796841b4a3410652ad866e2d5a955c33b2555190e2858642a5570cdc5a652a98a6a167a953c27f254e121239fc59d0e7e12fa742c62109ba3a12953c0f51d6943ae875854ca29b181c29fc53f22994a961a28488a54703d495152958b62068c39387551d9e0a5414780f50bea4a5424452a3865e122a950c04b1f3d4a7e2db83fc94bb16c42d48a5ca53b1ce43ba518da31a4a42885c61122154a6e2d885a9147d4a66172847aa52f49b43624f359e6a1d42910c1a124414a561978550a52716dc85652918a66167a8f2c1a123c94a3e1608ea6a3ff18848ff528d8d721d6a945c497066e44ea944c6230c42291a943c1a323c54a163118621179d20ae3bd853310554a0e0de856aa5031cfc2ce527f9b020a3a1ecc3b107b128ce28d83d8945f28bc519527d8082043293dc27f0db149e62528b62a4ef02d422752758b8213ec31e5273883e0f0a938c4630c0d49be20a83c2a4db1ce425e526b8c4618845c9481789f6491236cc0fd0db2205a934c41f0781477e27d91dea4cf03f440b51fb894247ea932c4bd0e5b13ec320447588a60ec424b8333085611d41ec87150e59498e199913aa4c349842d985ab147d49865c585ad14511dd6229877486bb004c010835c901f182c407503ba0761b3c14785f10bd640b292fd25f0b5616b4516525f973616cc5275257a4ae492292ec499093a1284495525b8c4618845d752598c22183c54e52578936127c5ba52559562125c545525384fe184414f524da49a2c9a928c25f05f9493e5e68453177149362518b0aa4972a6424e8a82a493256c49984971295491e20f84210c79065e29e8196a48b0b7c32052438c4618845ea52418c46188459b503b8f2240ea742c7970e723a1291fc31d078113062f484c0a47b)) (q (ReplayFast.packedGroup 6 0x4fbe5ff826d17d54fb630482c717e54fae30482cd17e5204e010801510254e7e022939ea7d318bc305860d06b6012c1fc831d06c14f9e21483fd182232448d58779079a324a9f2c60d0246042c16681251849171611e85c4898b05a42628148a7c74f8c0ba817313554f8e46b8179119903c60788142a0eb036483a49ad92da26b29f0c5af14314f7e06b9387807e01929b3c0d700d1130e1f184c326cd3a162d58e84a2230404888510d82024e1a43ac5bb10e935860f3807b00ea01e403b80811ac234ec1d8813d107d351e6a3910ca7bb03e4728487589ee0d4c89148318c4618944184871a7ba21d426c8870a7bb1374271889a8db30a0436c53db869e3ff2940c3b10b564a0425d53d983fa07ec6c74d7b85da3fba451c8a31af53c4e2048f129b073cdc9984d419a82360a9ebc14f05254f562b08372a6fb1c149be53d388c213529e8c021003e0a2a9e7c5b9215944be27b8353225e40929e6c6210b5613ac3a753cb8b52479283dd0ab1d161d6c2f5907aa6ab13942748ae688cf007c233901d26aa13329e4c4e5164d4f1e26f84e515dd4f0e27284df16614e3e115937581a6023a975c53d034e4092141c50f0c7903de14180f7052148b6272874ea42f18bc29651f78a2a44f607f93069edb3db43bc513187163122823c10111f540ae2d790ea98eb03240638c749ea331342f08c409d9b124c1d647638c223ccc8eb465ba45a485c525426d820209b2146c5f5051d09b614680f5208e04d430586090c1a17f47a8865b0ec63b3408c82c701fe261c54d8117092a068413682df22c62a5c9c78a6484db18344c3860b153606841364ecd851a03d482381351ea2196c3b18ecd0c1218344eb860b177e068408b829701fe0b1c81582df22c62ec49c78aeca05717f424a826d8c620c2c31f860b084e092c1368fa7035a4f0a766c27f051a03d482382970c1204d416386110c321e1c3c28ef10da20a8416f91d71efa3b34305860d227a25ca766c60b0c1a47da3b1c60b0bf618c4304860d0bfa22245dc8bb3022e046424a82c7153209fc30887a705460a840db92eb05be15fc185842704da4e1451c465b9ea20a3407a9047026a182c31886090c1a0d9c249811702320b1c07f902b17722ecc54c861104fe196c1be87a705420b7c766465b976a4bac298856d0546196c3b1502b994e182c304839f0fba164a7a8c28d01ea411c317852702da14b409a860b0bf618c4304811909260b1c07f8f510b2617842eb830b0afe094c8155047820244c49ba9047051a14840988c8507560a3401c813102a6303a9bac28d26ea04c462153c38a4231329bad3c50c1600f40d88187035a3aa49ba93c2a78b182c01e81b1030e06b4318862d00723a9411453c3851a048c1c083a9026231fc6428c810a42100c25590d727833c6439953758c6218b41d187e7007208a2898c62f0a5a036429383ab00720194008913126e944f60d08a3aa08f182c3068bb30342273a146c0f9051a182430689358202252a146d3c10202183446981a10c5e18b4146832f227a251c2c3892909460cd41c9838f208e24d422083fd0fd62ff289ec60d0c1e3cec140890a851b183446981a1227a251c307828d0bee3cea89ec60d0b0e24a4251913d12853d463178f50a783182c30690b2a77f4e2c4ab4fa39f464cc29c2c5b1270944f631787e088af0c5c22b800c851b14c43078619227a1e1c14687530a9d4ef6044822ca7773c643794ca78a3a148465353b987ca0d8a9dbc3ed20354ed62988176a7670e6c63f53b181924c2a9cac01b27294ebe0808b62a3ff16a48ff53ad8ede3a0a9d5c5151ff14ea6304860d0c164b3c0d18fcb977e3f2c5ed53a3893a4e8a9d3cb6f1f962d729d2d29114354e8e2518bb2a74300fc760539f8c161834760539d976a129c4a3539b834625829ccc4990942255a9cbc10117854e56317860b0c1a18b4007807b07f20d8a996c35b17ed00d601a932c8e7f16ac1d884dd0e7d4e4e140928383ce0b627aec6132505077e7ae81dea38f0b8473c82fd03ca471a9c3c4e91d69453e8a784cca70b068c8755047a70a12749c348a9a08e22a2159c6070afe3bdc159539199b60e347034fc980263f22159c253056607329c7c13d0eed4dfe9bf9030a71716044aa88d70b0a256c9c5938d834243aa9c5c58112aa16a44ac538989ee0d4c24153878906250a41bc83700454e1624e845912854e0e28b8640a63706f498d5363a6be07749b1430d85da0c329c0c60d09de18e27eec63d1fba18fa3d0c45920621e842414f3589b6114c299833b227e0ec479a537f8092120a69ec1531a7934e60a9814b1a711fd620887f4a6fb056c066867aa6f709440fa53118c2606f49885379a60e19029bbc4e90e9d4dd60a58153180d35f668f814d1af934f60a58d3ca6e706840ce89faa6e322ec0d187fea6bf00ac9af536f805601629b6c38d1bdd4dae00e8106a6d3006c1af47a181c601243d050cd883e132c8665367883e43329b2c18d09f94d8e7bd8262a6c315cc303535f83ba015a898c87702d244c29aec02700b14d6e20a923ea6b313cc296534f80224d3a9abc28505a94d560b481428367012c011834903654d4e15c82b106194d46038806f1a751a9e0c081f90d4d4d3e00f835ea587008400f92c2a69b063412681cc9e5f038c7978120a69700ec086534997ae) (ReplayFast.packedGroup 6 0x4e7c69553e981ae02e29f3c15b046a1c229f2c1431a3508ee038823b1e714ee60ec8d250562347a833c31f20cd4e7e89880cd1b064df638e880b1a614d962ec8d34a6b708bc1188233046e348468f93651a694cfe21384211a6634b4039815d267b3ce479b913126614c1669181dd019e08dc848826703f23482971c3031a4949762038d34a4af3e5c7ce8d1f0fee3482924c0c900b5461e0678432a2630e2469847719c96347c0c287711e6e43d42b081d1223f0ac469250f5871610441b846af8b36418c35787730b8943567808d1ca18308f48604329a48e0ca423083c6a0db0c6418a8d2b1a520e749c3500780e2447a7d9c1d703b634746578ea99c963aa46974e4b8ace10440678d3110160e24725871c9f2b033c12081db1eff0e2c3fa43df87be4d6a7b3c4931a653c368a48d249cdf05649978d1a9c973cdc1b84ddb826236c66578d55871a34c23cfc15902ba056c68d8d331a4e124c83647838822159c0c180710482013c602879f06da07643818f370e0a347478586690f060a5c0628f391b62048c72580591a5200940ac815d02b6346c6998d2700ee03ac2478eb31aaa0c7c0114db1a5e636b60ac8d1a8fef35fc1d187f71a5535fe06b8d3d9a2e01a23fbcea31a52035c0388241009e159c20883131a4a1fdc0988d2700d20e041d5836d26fa34ba68bc1311a493436747931c99530e6c8a54ca381721dbc7d98ff89937326c686838b1cdd326e1c183871a2d2bd63108af4992b4924649d25724ba12a4251894298cb12842538bb298bf34f46bf4c37891a3bda2bec57d268530be2028fec983b04045974c1191da4cf2607c0f9020223a257ac6230c4a2bd2605d0791b5930266048db107a234ba604c3d5079634b2603c0c91f2a4cfa449c10111251de637f8219a7ea321a089c21904ea044c9f5811927d9086613b82750dfe1de40988c2504ea09dc37f8779026208623bcc609059a1de2405c4030a420e2421943639832054c61941eb989e09b460f411384ea18240899305058d044e1b181130c1a09d40f5927d0ef34fe410cc26d190d07ae062821906c6084c6328181009a048c2f085d9190a322c20381eb0cbe4dbc985838107161de463f41eb847a01c40fb86a50e1207ac0ab815d0b36202c644841f19051de69cf8c8086c709d41b18c0f0ef230141368c188ef304bc6044363981603243bc82190056307402c86610cda014c13a81f71bb6401c1e483cd18220d8c13a8c1102a604bc60e877903ee302c0648ddb079a0f2410c802b00b219843369007022618bc2fe8c29185e0c7460343638c16183463f8c83063a0d8c0248134982318346084c1d84ea18249f24c118216054c9fc4c0b8c1209d46058123059a4fea605c779022618340fb8c0b021e00540248c11017a376c1e4862f0bfa17846038c36982f104c3844c0b981617846184c0b8bc2054c60b47798432182c30481f7070217842ec85930ac2302c60b8ca90ef2317c2bc8c9d071a32923bcc0bd070200ac305860d03b205fc86a86971e3e19b4348865f0ef206947bf83c901f20cd4091835b021630a2605c6090c160e042c985d9043209d406483950716302c60e8c9302460b346434c938c12182c2c98f7f18c215e464f4c1d872a0e441c0860b0c1a07dc330866d0ef20f241ad8c96981715846048c1d1826048c2bc8c0b03b23dfc78690d498cf012c1b14c5b817a376a61bcc9507a2328a608c5e1182d302630482cd181d301e1e09269078a02d40a184ce902718248c343bf862a0f2c99f859b04df1c6c38583b48433031430586090b7217841df826f070217642c988130432311c626939f2261204e4098c4d072a313a409c3810c5e07dc10793e9192a0ff46338c9b071608f464893e70af246ac3358c5b19261a940c192e284df0efc2f081130c161834137827503ee301c6268c951ece083c02593fd182e204c87a8dda980f0efc089860d186e30246038c1102a6457c6144c078c16012c306820f10260d8c1e4811304ea07dc9fe915f1bb6301401480590cd21c8c9dc814b180d4ee63ca842f18360ffc0b4880a981318346238c0902a6307c634c049021d30de1df860b0c1a08646238045186e0c749dc4c37877e0864623804504ea4ffc089860d189630dc02c8029021e307a61bc4010cd21c8c6da8c4e877f178413a802d077e0864626839127fe016433186690e3a30dc99f8c4a986f086462681130c1a1c8c3ca8c51083e31a41e1808b021e21dc60f814b186d31a62658c69186d4ffe304940098d318340a58c1f0b87010408743bf84ea1784016832f022618bc30685b907fa170c60b8c090722083c9fe881300b219a43918795183631a4213933f182a0efc2658c070296457c602533f87964cfa634cc1d080e49a421783cb1829170e089860b0c1209d40fb93ff07020e441c385930bb231346548c9d0ac2083c634823d2356170c65153ff805a18249ff8c4d200e19bc33180592803048c8c353ff805a18349fe80590cc2054c336915f200e30c29fec60d0246049483993f88b870c541e885c29017182c31882770b7222d47ce80751015044e0718112a7f71784642411384ea182408982cd27f6321a089d3fb04ea044c720c6091c814fee13a826d022a4fe630482cd18494fde08088d29fdb03247f653f584da30929f9cc6104da30829f8c26d1859)))) (q (q (q (ReplayFast.packedGroup 6 0x34bc60b8cae86db0b9c69a8299002e02b414d80b90176073468f80eb1a3601bc27e85670822056481190e08533005c056829b017202ec14c8d27039a347c02780eb1a3601bc07780ed09fa007c602836d1a563af41c0839b073e0e8c6948d2f195e34c401681590572305c32f8d330e1218ec92e436d8532349c0e68d1f05ce0db469a42e7803e03ac07680ef0536005c05680b9039a347c36080bb0532349c0278d1b00de13f431d8d3302c23eb43a382e70e0234b2173c161096e140a14dc2991a4e073468f804f01d6346c03784fd002e02ac1ff82e7053615ec695836d1a6a3d242138421083634ba1b6cfb306d915ee14d81cd1a3e0b9c7868d2107fe02ac14c8d27009e03ac68d806f09fa108c20e84251a6634b469a8161096e19ec38883b720da32bc0ed836d9a4a3f94691429b9e1a34840758d1b01de0a6c6958423083a109469984d51a5a3c9469a429b86da34bc0e68d1f05ce3c3469083ff009e03ac68d806f09fa0a6c69a84270842106e6998d2d02c24cf214dc18307fe03ac68d84fd21a6159c34e90070e0a058414d8d3306320fde20f8d2c86db0b9c7868d2107fe02ac14c8d27039a347c0758d1b09fa005c20b8f49083234ac69a8d330ace058480342e7819a505c697429b87fe44c41b6429981d6346c06f801d0d5615ec33f8299084e10847bc8d32853315ec33f80eb1a36057c06f801f003a3e9c14c8d2d03ea3ac469084af28150a6600f86ab083603ac68d806f09fa057c0e68d1f009e03b40778017015a02e43608f530d5a15ec373867f01be007460281f51a42060c16782e703d2181c719814105360a6429785ad07ed3e9e0758d1b003e03bc2bd867f01be007469987011ef334b467c82cf0f151c061e383c109e2133a360c6c11a66102c77b8d2c8d8330142498d2b080634bc36084091a591b0622290bc8af71aac20d80eb1a36057c0e68d1f009e01bc07780ed09fa007c7d6857b1a661b0420194288d83007c07680ef0d5603ac68d815f00de13f40e68d1f009e106c7d68017015a0ffc05c857b1a661b046978fa701b2348c7bc8cae8af73014202840f1a5615ec9ff90d08837005c05680bb019a02e420d8d2e8d5703ac68d81cd1a3e005c0568d350d5602ec06680b91a5e105c20c84151a5634cc69684b70e011e2e0fa8d208e034214380878a8d5734d40758d1b02be0b7c0e68d1f009e01bc27e80df003e00740fa8d2103060b3c35581ed0b3634b4a048fad0cfe05042578eb10c8950a62498d2a8d5701bc27e80df0d563ca433f86730282104420684af1a563b0c69641cda23e07329b0cc0526c1073600e81cc89fb50a4117801d039a50a427e8d350486500a27ed429045e007427e54299a3e08e4690822f1e1b00740fa4ef788424202617c41d284630bc6574c3782c2058c68d8d27185e048c7864c2f805a146c6174c17809a146c20280cd0e121c643cd8c1707923a7c25780a286ef301461b8d331a62146c69a818d1a420084009837706fe4cdc1c08d2904de3b0c2308ef684df101c2148d2d1812305c2cd831504dd0dde69a8d21015610741bb8d2d0b36509c0328caea84f146c1ca8e8316e550960ae8ea0a83f101c208840d1a5e34ac696807b1f51504e20382431e7150460ad8d26a70f076c9924f238e3a1e5260bc0cd085234b46048401085919d633a8d1f0bc23ecc6914675862610441c2856106da3cdc02885e11a46031c0ee8d1d1e460ac4693934d0f3e08ec69042b9818a04ac02c4157871610440ab81631a4e0ae42b0867485730e2c20882b90ceb0334698851b283d0ae62b38d1f02cb0ae48b74157871603342088051047a01c4384865f02ae05942b38d1f211e3474015941100b50596038823d08220144066867482af0144066867b0e0a504a056c157195e02b41c081651a5e029c6989387071e34a20abc0ad02ca34bc1ca8d30815b02b460b411b8e461e52056c1651a5e033408d80ad1a3e013c0ab823f02da3a8469954239fea34a2a10c02d1a513f5e1c18fd6a83f1bec1b8416582ca32bc1d580a71a795076098806882cb059460bc16b1a4d05969fe80c502ca346c037816d1a6602b468f81db015a347c11f804f02ae175c45b8d35182e1aea9dcc5d71a69046e03781651a35045e84481f4815b02b4657911f022d02b6a0a80ad018a01340b68d3302d6349c9dc81570166015c33386630d86447c0e6934d030a348468e8f430476348c20984051a6a176c69740ad816602b4602802b005a34746948185039a0adc08d9066a83715e40e754199a423474691822303f225aa08bc0a701660734009811700c14ee605380b32772447c0e680131a2f345c030541781964ff29dcc0b3195e505c84393b8a82f32bc02681570ac215dc2bc8d351a5610440b581651a4e346c121806f018a19e2380c7470e0150560958d30a82715847c55411848e423c9dcc1d327723472a07c4030e3a3cdc86b540d864a0dfaa05c2cf028150262088413081a34ac6998d2d0a1e3b0aa03cb8117c2125c5e25405844607e40ee896ea8070ae46934267846207e4133540181b634bc20184051ece34aa9b1c12302413c2611881f91e124d8a750c4051d414ffe1cf8d2ea7fb17846914d7f807a34740eb8d7f1a454fee2f08d2ea7f30e8c69e5061874615e4830837ea7eb003c03d80a51a5a01941d58d2f0746) (ReplayFast.packedGroup 6 0x3e5c69a8077047a166c3c98d1b0ca204fc41f415781de02b403d8f971a3e34ac7658373195e176469a8d2f0482140c0ec8d1d0bbe30141078d2102ae34cc1088639042e06b477f855d07fa49a2108c373195e090428181d91a3a083c69081571a660e2c2618d2906261e0a107c24521cd03be695826f180a08443198637047617642f08d351a5e083c68f87bd08360fdc696832901de181a1fbc373195e03347c68f3726f9083e0fb83ff06e632bc120850303b234741078d2102ae060c1fb450386e632bc0668f7e88374d347aa822a847709bc2ec8d3506e632bc2f08d2f0716033497c83ff009a013c05685031a3e106c68e8d250606349c158815b269a4d8c690936f0cc608ea281c373195e0e2c1ff82411a4a0c0c693815b0ca234b420f8d330f2a3e44390441b9f06423a108cd2b180a084497c85df083508462ef81f704de0ffc1b98caf180a17642f08d351a5e18e410882171a4234740c0815707ef4304699859b07ed106e7f88d2486ef0e2c924426fa7f609bc2ec8d3506ee347c2b38d2b0ac2106c82b8d2d081a0dcc65780ad019a140c1228f9d04f6108c1078d331a3a07640158d31072a146c7f592488a0703342ec8d3506ee347c2b38d2b0ac2106c82b8d2d06e632bc690859b077e34a418d92dd1a66509c69843bf881a0e441df441b86ee347c2ec8d35048202b41cf8d2f0a063e742498d211a6601c427e426f86ee347c2b080ad0bb2178413882751a6a34bc12085671a56106c1c0839b1a6234a42818f9d0172348403d852104dd140e211841d1a6634b403984fc88370334056941f06e632bc026841b20ae108c6968d3300e64b8c69381630cf61dcc2e293031a4113f61cd8d291a620e041b98caf186e305a25bcfa300b5106e05c801b06fd0dde2b0829886e70dcc69783ab01b234f21b9c37302ba34cc2498d2b273e39bc6964373815a0dcc69180d727ea106c25b83771a6a34cc20f9256883734b49cf841b1a550dde27d83731a463a8c6948377085213f41d187e7064634c42959061071e26e46bf8d1e89fb10141b98d231d4634a41bb80cd1a560e0c18986fb06d512de210824b27d1106e1b98d2301ae4fe21b9c04f015a30141b98d2b1a4a0e8c098941d0242019c05584910556005475e437386e634a401f83a91a4a04c403343778a4234c21b9c3130706100c9ad80cd00a2013c056836b1e6e3ce403793e486d3100c1c18f8e868334ac68f823300a203341ff8e4b267e34d20c6cd35084234b42138d3322620c640398051019a0ffc0c68d210462057478b42e782c6500a154c37728350a6e1c98d308533447c8b742578152421c68e86670d86095c69382b11cee3d0c69042578152421c68e80bb015a0ab473b8f091a4107b601582b880c3076c11980cb009e02b4331869900ba01840918297024107a6698823701960e340f48d1f1f661fd20f4c2b122cd07361c683931a563a7469441c384aa15dc8584165863632a206fc6a50b8202b412980df1a42166c0b28d2b0af2433c68e90631a46073c00c83771f5234ba06fc40d21223c642b0857901be34aa0b2c25306323c64352840d0b3605948318d1d27aa421a0b2c40d06323c6469193d502c905060ae907c81df0aa46924009a04600241b940df86320dca030c1db270e000c0e1404f89fa037c00f80eb1a3601bc0e68299053634d4125825704a209546918d271a42347c06582cf009e018469584931a663bdc6968cf908163c52030c1cd053634d412a8d1f04a234840c180110152092c691841b01d6346c12b8d27059e03b414c80ef01be0074602941900c2050434086ad03d207dc7e981ae80c300440e680a9053634d412a8d1f0496348c20d82511a420b9c692818309fa07140308caf009e032c14c80eb1a3601bc25781ed0cc219cc204840306d234b469793871d3650820f6c4af039a0a6c69a824b04ae03ac1288d1b1a4e348416780110152348c12a8d1f08365064692818309fa018465780b7003e007479486f503d207b40fb81af078e15142ae8d2d1a520c641d88387005a0d02030c13100c1106e0ed8d17195d0b9e0e6829b1a6a095468f804f01d6346c12b8d2704a23484167824b1a46032c14c80b700de13f406f801f0d2e1a6433e8f3902821024173429b8836073414d8d23048e347c02780eb1a360914690829900de13f4a0486730fee0314657441b81d6346c0e6829b1a46092469382451a420b3c1238d1f03060a6405b84fd01be007c794867d03da05042cd82e7895e0f1c696429b8536347c69280ed01de0074158936103a10a6e0e680a900220a6c0ed8fb3195e3eac695429b81960a640e680b701d6346c03784fd003e0a6c6998413083632bc25b8d2b05ce15841d1837e85cf013c0658f530d86401c690824f05cd12de065856721b63aa468e441b8532013c0758d1b00de13f479c8f371ea63c2c20d8d2b0ace437c869441b853203ac68d806f09fa073405b80ef01da007c602836d07023af21b6c6711f12158401694228537502402780cb053207340758d1b00de13f47a986c31e160a6c173c8b71a4d0a6e1278d210306434ca14429981d636b20e6c2e71a6a50240758d1b02b20db414c8017015a0a6c05c80bb039a347c27e801d200e1e2a1b6c36d1a560a6c0758d1b00de13f400f856106fe124c1c08ff5073e0e8c6988d331a52)) (q (ReplayFast.packedGroup 6 0x197c78c8f1f01be03bc0c181c500160dba077c37301ba000a06fc3731b61016e1b98caf1a46018468f81db000602ec052804f180a037c699848f1a620e340f6805b00ba347401681cb1d66419c69440df84660dcc65781db081e057400180bb06e632bc0268009030634bc1c580de80c3013c0568061223e048206fcfc700020dda030c0030152301408c80611a56124438740618232048c6918003017602a41b98caf00c2197c9af90d480c304640918d23000602ec0548373195e3c646928ddb1e0234740ee935f04ae15841b884110aee34d2001c0031a5e06bc09f8d2b01be347c0778373195e124c6988d33072a146c030871d230d000e2eb813f1a56105c1b98caf01de037c68f81db019602b400181e920e234840e385611d3a34a401681610e1a198c34c8057031a3c1a0b0c18f027e34ac20b81c70ac20dfc18881c31a5a34d4056800303d241c4690804f076e12bc2498d3302c23bf468d41c7838634b469a813f1a56105c056800303d241c4690859b01be347c0d780ef04660dcc65781db217e1a6a001c1c31a5a01cc00180ef01be347c11980cb038634b40398373195e06bc09f8d2b082e076c1b68561039a34c2001c1af01de037c68f823306e632bc0ed80cb009a013c056879d038e000c14b93631e0907a669381631ecd063e09f818e838704fc69581c3092619120e5c04f015a048c09082ab1a49070e09f8d2b082e0dcc65780ef01be347c0ed80ad20e234841cf90570ac20f7c34d8d291e3e00b432f829b270d06be09f8d2b092634cc2028413277234ba0c6c297009e02b49b141838ace4ee209fc373195e355409f8d2f01de037c68f823306e632bc0ed80cb0fea4ee209fc36701de037c68f8373195e02b47ca83411a6a04fc690807919b1055e0268fc6827f037c68f807108060dcc657838b01de08cc0ed80cb009a1e7c7e340df81de032c1b98caf01be08bc12a824d1a6a348409f8d2f080e060c695838b02ae34743b8818d0ac2171a0c6c373195e03bc06580df049a348409f8d2f030634ac1c58157035e34720c1c183027e34bc06f824d1a42095469a80b701de032c1b98caf266e15e46949057077e34b20c1c0df04aa34d4077813f1a5e09346908071045e032c1b98caf0702055c68e8183031a072c695418d831a15840d7d11f22cd06360c681ae830703bc06f822f049a348409f8d2f00e2072c69581830385072e27e8f6683870dcc09f8367075904fe06f824d1a42095469a80ef01960dcc657813f0702055c68e81c31a4a0e7c1d28d2b1a6234a433a81e88387093469082531a4e070c0e586bb116d072e03880cb06e632bc02693e68387095469a8411031f0e7c69541578056077402d86670d86099a09fcc05027e34ac2bc8fff064e49c40c78d24827f04fc0ab83df1a59055e06f824d1a42095469a813f082203bc0ab86af1a39060e1b98caf03ba34740abc18520d504fe1b98caf1a520e1c09f80df049a34840778259223e459ca028d1c827f037c12a8d350822093407780cb06e632bc2b081cb02ae34b41ef8d29005a0c4c1c3813f2029055e69a8d2104b20dcc657859b027e26fc1c38d2920d6347411181f912f904fe1b98caf03ba3474692906b1a5219d469840df81de0dcc65780ad027e34bc7968d2d02ae34ac06f81dd1a3a34941588f0082af04fc69780ad082e02e400d8579073e3ffa06fc13f1a5e02b406f8d3308324ccc05c8d210bae055a06fc373195e35542048073027e34bc07780cb06e632bc2eb8d35046e037c3258f890ac200ac8438d1c81bf0dcc657804f015a0b9c0b18d2701be048432f812300b904fe0778373195e04fc6958403030615842bb8d35046e06340d781dd1a3a1dc42e341af81960dcc6578377004a0014016802b0efe34a468e87030aba06143618f81035d06361b98caf0cbe3c6487a4183827e34ac077825906e632bc05690871a3a00ac0ee83770cce1b0c98281cf031a42c209fc579055215e40568425216103be69180ef027e347c2bc8298827f4ff46978d23015a070c09f8407080234d4696824b00f602e209fcd23027e348411c93fd1a5e03341b98caf009a060c038867b0e9603bc2498d311aba34ca0c1c1c3027e34840c18d251a4609bc05680a12822092418180b90bb209ec03d8d3503ee34b42cd90c0838704fc690823906e632bc9fe8d2f019a348c077826f009a0ffc20e84251a5a34d43cf859b00e2333a09fc373195e04fc69281d91a3a4ff469780cd1a4603bc02680ad1f3a083c4508423083a10941818d291a6634b469a8d27072201cc120815b1d4104fe9fe8d2f019a348c077826f015a070c7ce813f07fe10742128d1d1a5a34d40bf807304821e7c3ce41c3a7fa34bc0668d2301de09bc1b98caf009a02b4690807104721a6c34c8f0b0422070c05c83ff0f3e3d4a0e1cd2100f61f5c0e18d2c8423348403880cd06e632bc026824b049234d469394112825070e2ba81579a6a166c3ec413fa7fa34bc69180ef06e632bc0568f9d114210746948d2d005a0e4460340ef8bc203bc695826f06e632bc0568d2f019a0e2c20181571a5a3e3479b871d027e348403c8f971a3e17642178d3520f2090428188a103b2347209fcd2b04de0dcc6578d2f02ae34b409f8d1f04721e7c328413f9a5609bc1b98caf1a5e055c6968f8d0dfa1c2c07780ad0386) (ReplayFast.packedGroup 6 0x2f840bc8b489a173f2c2d494069a132ecc2d48bb699f325142d4894899b30cdc0c64ccf8c2a164a58cd3411631332e86e8b3e995f040407c890a995305e45734c9b8b1a474a61bc50523cd30be0808aea8d07143c34147a18f42187a60bcb2302f22e72602cc0504ad301e40590308e031c0459f817312b130169348682972b143c31b8683a01e1a0a349c2310d252e4e5bd874b16dd2a961d585e2916f1d2c5de48a98bfe181408b42a58a2a0a921b7c36f09a5202e081810500450b3e07182ce86570cac77b4467819a202a1dec3bd08cd08262d68208903b13a440e48a1881243ea224c4490a5521a62018fd6907313dc952482b817a4d7240dc2751f711fde0968f2e8f1716e43c5444389ea110a3fac06d26a11f6603a93948faf03549db47c78b724b923dec5b922711e8e2d491e28f3f13a43e3479d8b5a4a1a3c9c5b1205d1e2e16d92e88f0716a48c6477f8a7648e223ac4db08e91dc614392288e9713a48e8439987321772399c0471dd51c8609990748e23011418e83e506bd19e60b18678837706ec64d838d07120e1468541bb83761c441c9838f1a211c4673383951a1106ee0dd8e688e1b43e472d470386363c82380c17502f2248a37dc4e306761264454429b8932114c3cc87b70e820a6c25d46e78bee0b52360c50f09de458c8d5883886430c8430f46bb8a1e45848a486408d5f184c98d46ab8b9245ca353c5111ff11a962dc8275083a4ba234dc4e50e4d1a6609b84d286d31c141b44681820a0d44243467f89be04f4936467d8a72409233dc60b21dd19d6170867382964d5a338c49f1b5d194629885af1d6e429a325c60d20b90ee604483b8837706ec73941c385b6070a0c5c18b0aae405a2f6c101262d17460d1905e8b8b15346b584fe81e703cc26845418a8207d22cfc0ed051515ee2d9922c8aef403c82c454ba042457a192d3d10649148e07192b28a07458c1418165096913fe140829286431164818848300920d7c190831b092a05b48068cee89fb14c487f84f701ea3ff4197820e899b1a7c0f044c383420a363bd862b0eae1b3c146447d8b62068c3a98ef1051b0a342a64425965e4a3c48e4423a71a265220ec1ad036216e47bb43ff9c9e382c0eb8e2c87ef138c29143df838e150c76490c6879f0a0495a43bfa60e4e0c3b743b78aee4d0a1bbc5d10c790dce3078f3a86df050c0a3816909990db61b6836f138d0dc603e81fb1abd0dbe846836d066626ea1b6d15721190d0608080f9128d0ca62748f6886070ff427883c707e90b9e207851d06d64f0425542d39f261902167c12f1eea4e0c09042a981960bec16786a685370f2c1e787a2853301cc789427b8e4e17b42a5426f8b3e206c169426785b616e49c04257a29e375a12ac0410ff50936020808e84972e542d98a48841f06841078294848300f4033420d841a153211fc625205905be0b78ef8847716dc74342398b5e16a45c942178b5220aa108c5ed1d190736108860f17923be410889d90422183c5e48239042e169c308821115460bd4179889b039a16c42d78a43171e4eac45a8edb194508e6108860f17924e3410bc581178d08460e68e82841f35ac2a741cd8b9207320f6c5bf044608b431b917f07f107a61fe83f9063a0f1a0e6c60f1792183c3088aa50a123fbc17a889f275a072e226852a838f007c8a341c5a7324e720e1c275060d06ee64d83911a2506e614085a903464e4c0f393d7205d06be13f8ee0831f11649c4418d89d20404872847c830716cc04084eb1d1105861038fbd051d05061a5912c827f16f42af40ef8d9248ca056c623256d027e1f2923080c3039477e405b819a3fca027cc951b4d002e1f0809280070dcc657941500c2347c02d800b009e000c05d8373195e013469282af1a4e056c11f870900e2027c690400b80065004005409f80c2347c1b98caf013e076468e80030016036c69780bb015202b44508d29261617643348d350e46507c6da8d30813f018468f804f1e3e016c14b8f071a421d14001800b01b634bc05d8373195e3dc468e8ff722aa500404f82411a4e34d431d8d3301bf147c2804061a23e016e030805b1a3d0186001800b00c234ac2498d3302ba036c69784051a6214841b98caf072a456c02780bb009a037c09f837913722a0c43480ee827f2794556865d01df06e438440df8006002c06d8d2f00c234ac69885210926456c699804f01760dcc657804d0ac230bc6968141037607044c54061809e3c64001800b01b634bc1b98caf0716332c9b2405b809e3c64001800b01b634bc0548373195e301414c85610e1e124469594011f15013e698800306e632bc005805b1a3e197c06d8d2f017602940278c05072a04ac0f6930b1a3a34a47aa8185056e419a02dc7330cbe000c00580db1a5e02ec1b98caf00b6076468e8d31072a04ac29082b9261612ac0128d2908d622842ae8d211f0a08e469584030f3e392202dc0030016036c69780bb06e632bc698839502560172005c373195e348c0308d1f03b6002c6958491092634c4699805b0cbe1c6406f8d2f080a0e5428d918681bf000c05d80a506e632bc0278c05025601749af8057039a3474012837b1dd5016e3a2800b1a56124c6998d311a46018468f823306e632bc00180bb009a057428e81411a5a13fc2578ec28017348c0308d1f04660dcc65781db00b6))) (q (q (ReplayFast.packedGroup 6 0x51e1e982d91a5e2e5416d86370c6a4f0c0a38ac716622d0459e813d0f422c9c08084ff1676163c986810108a61b1436687390d121cbc446881d08f60ebc03e832f07f6348a27fc5311356068427f86cb0eae16442a78337161d051e5ca82db07a60b6431b814716722cd456287a1164a04043968b33135214c40d084ff0d961d5c2c8854f066e2c32396c147172a0b6c16c858b1671051e16c877505b61cb45978637120e4f6c58b8a7706a62c8c215834906b20f4c566813d168e21745ca89b102ea249408c903114f60b1c4058103037a069c0a38dbf1bb239dc8b787fb044529de16c877505b61cb459786371ff9241e16c877505b62d141e9872d165e241c2d791991645241e16d82d90eea1cb4597862307a60b6c16c8b470a62116456682811a5e2e549e186370e4e472490947758c6e0b6c39687a10c4634bc5ca93c3134e162c5948ca909851cc60d0927e8e5b0b6c39884970e5a349439ec13d261a147494e86c48e5b0b6c16c8acd027a11ac60e84c1263a0b7c39687751a4e1cf2398c2db172a0b64235863714ee1cc4091928f1a6a2b32398cac10e621b3c0808f4f120d2b060808efa94ef34b47198d3d05cb0b9477d48bd8b1642ca0f4c6370c6a07a22ccc1690291130636f86e30e561d0477d851d0ee902b6229813d0c4a02b428e88bc87a70b6c16c858507a62b345ca8b39027a0a043128d2f244613043cb86db159113065a485a90b022d121e9cd2f05b216142cc84c11a5e0b645ca858502f22f3409e8673156204641e946739dc63b9c991459982f22bfa264d31d02f20b7c5e6924f24c9130669782d90b0a18dc07a810102f211de8188bb887a705cc9c5434d86360a941bf42d985b211dc1408673172a3d3c36287390db60d347ac85e9039a137c09e8e5b05a90d367a786cf0f223a0216cc2d902f20d3216cc34d08ee0a0431286731a5e2e5416d93c305b23ad48e28d7f07a632a459443d38ce611dc6978b9505b64f0c14086251d6a3f6c71683d3098205d408c8920898316bc2d48b2087a729dc2d78a7085b334bc5ca82db27860d3423b82810c4a19cc31b8eb505b211649ed9389161216ac58a42d9a38a3d3c36286db0e720a043128eb5164a04f416c434d958234bc23b8673172a3d3c3678791069a04f45b28583232a2f221a6c34d0ce611dc1408b951ad50d3633984771e9e1b1436d828105aa0b7c81486cd0d121ce456086251a5e137c75a815500fa13041a683d31c91130632084fb097e16645b9434d8ce611dc7a786c50db60a0416a82df0e7234bc31b93db069a2e142299264869b18dc1a684c9075e13047ac4ac188ee0a0431286731a5e2e545608b6f178e137c09e8f4f1d6a1b1436687390db61a2416a815505be190427d84bd097e114c1e98bb31fb62e5a560cd2f05b62b046658ac10b5e18a423b82810ce634bc5ca81f71e9e1b2c36286cd0d9e3d6c36d86890f2246545658bc9027a27940b982d502aa068417d8c5b03c52b2e33984771e9e1b1436d8d2f172a2b2c09e858716c92b2e1408ac9a13e0b52560c477050219cc5ca91831eb2137c0e644778ce634bc5ca93c715822bbc3119169158234bc23b8af90b522bf223bc47708b234bc560938915be16ac57e44779a5e19cc5608b95278e2b9c23b92d50b0e163457d8af9133644ac8ca4ac182f22b045ca8d2f278e19cc16d91c515852b065ca8d2f278e19cc16d86370c6205e4562862315822b248378a5e95930b6c0bc8119120f05d44834ac1904a116425384a32062120c4838abf065e3f6c9ed834315822b2440585af23624a9c565877114bd35760f685e28e77003c9b4467381ea18dc818867285b34c7416c82df1aba3922339c2db0e7603e4080891d0ce604645394e5b902e12f2727c0f9123132a62d48b2c8e772e5469780f5195218dc81890b502021cec0bc86251766273c68484c28e7716340bc863701ea40c46548d2f172a1cec080813d17511cee0808ca9172a34bc31b80f5206242d47278e6905be0a043128ba90c8213ec30e908b0f0e1b7439d8e5b05b139a698e916b0dbd393e31b80f51c9e40c469786730c2a399e08c91d29cb712fc2cc8bb69c9f05e407a8d2f0c6e040407c9031128532a631b80f5206204046544673820218dc07a90310ce632a669782db0c6e32a47194e4b8a6a3d72719c0f5020240c456146739a5e2e5416d86732786189430880f50c2a18dc7199031249a040430c8787165a1d3c2d4858d165138ce0808d2f172a0b6c339863701ea38cc8188b2c9c6703d49e186250c2240b430b87870e761b741428e3302960b7c9e182d90b3240c45928e498c8213ec25f4e338c22392430b467385c219cc7194e498ce61e1a719c7871dd119ce36e86729c5b0a141488e0b8d9e1e4477447038b021c0a1ebc3d718b5376e03a82229baf16bc2614db1803e00540874dad84fa33ba6bfcb110b522c526b5c1cd1eb1355609e8d549abb16645964d55a52e3d3a69ed31f14bd34d62128b39183a1a52532c10114c934ce025855d1f0934c62848f928adf02f42b74d2f8c6e1f82696c1010d2b439477d40bf817e1a5249ac0f9126934ae13f90311a5303d47ac4d279d9e30747a74083817e020a692c591157d348e58d8333161d34860b989429a3f03c476981429a3b0a0468dc1a10f45345e27481012129344e27493c89a23) (ReplayFast.packedGroup 6 0x139c19d86fb0bce17a484d913e801b02b41dc8eed001a2d744da8a7f27962d82006c4c1001a02b41dc8eed0ad21cfa260c4c115a115a62c28569150226dc9e58b6a8ad30b4436c874108a637f42b48b7102021cf434a4741937249ec3f288ce8e7f2d9c8ac82d10d2a1cf45b746d995061b643f288f68cff06643c544c1815a0ee46fe8ad715a626542c2845315b213047768a6089830684298827f23de454a1dcc3b915a22d7414089b503421e8c5b043b9815a37f41dc90b50cfe130439f8b67136e068444e85a916d51cfe39f8b0f0db24a3c48c473f82f205cc947892a898302b41dc90b50cfe161426086d5961a05e45b244c188a61b545888b1314de2c3c08082810a62184c09e84c105aa205c76a46d5827a1b5499186df0dcf3b3c98f46d582f22a0a33fcad7132a06848d28ada8ad314c41428613037a3b5493a8fa0897705e45b843b9815a182400685b709ea18e498482dd23ce0cc644384410b6e143445a85e307721dba056c331015a2d645688b5d16c6286c09e81a305020dcc3bb909f16bd0cc60068331105e4eac1df844520660f4e2e48592867b137c3cb86db027a1f7477c84fb05be1b9c6ec4331801a02b458582d102ff05e45ad40ad87a60cc45c980ad16da1d2c5b240ad867a02b42d484ba815b136c0bf8b75275e02b219ec4db0ad216a419e456b83ea4dec127863e8ad337f468b44bba2fa342a0bfcc9508a637f48be85330e4e05fc733440f8b6216a451243d385a2003219ed1af17010cc656e800d1bee0b4627a87e0853713ec33f400d8536103c0068b55169a2b3c5a58b510a6616a41688a7d057e0bb40e18e4914310b4626d845305a216145a942d1850216a42998dfd07a6184c19885c10c7e0b7c19e400d8536103c1688b5915a22d745b084dd0a6612ec85491730b0a13ec2e08b5f250217a400644bb936a4f2c53f43d38a6a0f4a207c40f169a2b3c5a58b5116aa26cc2d484db1bfa1c9c7678cba881f0a6c1688b5916ba2d8425d8b0b076216bc26e8569251e24a4207850902f62d6a2b4cad1161637f453f87270daa4c444da44bb8b0a2d7a207ce950c790f4e14286130ed63fec3b491de85a30a6c16883d31ce62daa1e9c33b0b5e139c7448e5b0b0a2df2168cb6708a60b443ee84fb1d2e2de2168cb6708a6139c5bb8b790a6a0b441e9863c85a30ec42d58dfd216d0a6e14d82d116950cf62998dfd0ed61b7c198859b1fa10cc66fe876b0e4a1da43a89205221207940f3819910362862168cb4d08a62d445678dfd0b261f7427d8b550b5219fa0bfc2850c221daa006cb610a660ec443088630b5e1704734859d06620cf43b487550ebe417c2b4856b02fe0b4422a800d0e0a0dac207813d0e7d0b4626e8dfd1d1a4a0214dc29b16ce2d6495584e723fe2daa14dcdfd09ba0b442d7829b16c22d8c1d887990e821edc5af87dd09f612ec2f48f6085373a043ee84fb0b5e3cd43ee84fb09ba37f45c0829b251a2dca74ac5c1233d3a0619d85af09ba3a046fe93b516f939a61d88c5a8f6f37f490142d189ba1edc6fe8b5d16f6114c5bc85ab07623a1474b84fb0fba2ddc307853505a245123dbcad715ba2b4c568833b09ce16bc56d83b10f6e39a48cf4e8d8ed613ec14290a914fd3a2619d8e8187623cd493a8c5a9ce70cec27391fe9cd317047344e6f85be0b52734ce8325a9396e6fe93b49c93068c08085c49c8b0b6c1874e3396c64ab45bd4e2d8a0e18f26fec6250c422b6a6fbc74b15a9376626f926c9b4716dc7554d978c463a526c7c313067d196618993208bdf17942f786589aff06647954d438b6e25320d7c611035d147e6fe851f1bf534f60eb8bee9a6f03e47ac4cc19b2e33040ec8d8e9a6b13bc8224d2f9e3e197c9c34d2d8b563d82693c62324c5349619784b499f716fc11646fb8b5e1bea67bcd251bed33d667a8cf719f534962b38dfe8d73077467341b98ea21d6c36d86b90d9e06e2691c60f0c22263a2e5c5cb0b250a468d982910be217dc6d14d218c523d12665c7611eb91aa635482a299530bd49c143bf877e4c1c31f4c5ba156307682a859c964b00ec03248a3964a228a5cac14d0296000a59ec59b1c892c960a9814b1a6d2c5e318830e959b07e46a74acb80da01cc6a145c7880e08dc2e34ac989e6122a41bd271106d2b06405848694ef101c2194a5d807a06c2519c3f1203526ae02181b0932711342f1494d8c1a3f12483c49d0932287a3bac5e30c7a03641d592ca8e5b4f6400146739316264c24c89868cd7068c1b9420d8b62097c0cf820c8c8f191c5d085b314ad191e2d885af1469163e52e8a570b5a2f92280c1a123e232ea27fc1c70c8d13260cc8f4a88ef14c485343d389f63a5a16cc2f3154d051e74b83b11465020e69782d9172a020c0a383d315fe488c31b84c909fe03d423b44ff979a04f43398ab102e604644ad44c9979a04f4235930d0d8a1ce436d84c88107020c1e9c179028d020e5ca8d2f0c6e0f4c3d090b5028e07dc0418bc915de27645d4930d0d8a1b449888aa3251e05cc4a640838c6e1e840418ae715f604044cd84ff0b162be227fc531041e0cdc2c88ad4810704f40418bb509fe03e44a1928f15324c8c36f89cf0daa4c4227fc67315324a3c6904083827a114c080930d02e21b1436687390d121cbc44684bd103a11ec20583d10062020c28087450cd5)) (q (ReplayFast.packedGroup 6 0x2d9e0f39393217216824dbd00b235626da21ac4350a512d8e27589c285ff0bfc31c4abf8a720d6455f4a2396fa16b45114b5da4be1264930495782e605e44ab4b59a39a08a25abd2cd19dd2d4e22284370171143617a850d0c812d462d785a917452c4e4aa849912892c462768638961b13ac5c3496f8c4a25ba585d151083e095e22d84ef04ad2b6e80793d28d4b0b6c3524ad78c1a181a567c13d1d09122601d8488957f183473e92d6887310e422580b8950b0bcc05c4a61810608aa510c4f70916121424183451015122e27b845d1cfa202c1aa848a8f4728843d18b78935708944d5822894ab044c7884a218f4616ac5a84a0d823a041a0bfc49d02fd26ee854842722e526de28291ea9347137c6aa498389c613845c3496f8c422c02398cef10cd73b9469f46438da2494a26dc4db08a64a647a7452d85b6350a27fcef1261912ee2d492908847079440d42d582023d620b3c4e909be2d62006c2d508463bb4006411789fe49a2006c2d50846059c08b82d5084600343f287a109ae13dc25d8b0b145e2c3429689830cd6190c4b7873093072b5c5108b6712df020409e87d48a5b003416a85850f4213dc2968a84822f108c07f800d0c1a16e416d827508b20efc05481171036218e1148eb313551dde84481f28e63347451244bb937625ba211c00d05aa12ec211466b94c22b6c9e5899489774c3c25d928f0a1616145ad866b0e6205e414088628e632c4c4d18b091c9e14c40d085af0b8919ae6fe8acf1bae265225dc4bb0a1713dc3d044bb8b0a4c3c3d1850b097614c429682850e6219aa285c50b157d19ae4d18179137112ee25d8b128c8726dc68e8b6a8a5b298453e8a87130616bc28044239a2e2c4216ac2d50a59103e13c8eda85ab0b54211840f05360b54211800d05b6350c3d1442385361ddc211864305aa0a6c0068dfd16a62d5c33584e516ba29545064699875e1a62506ca1d09de28325aecdfd150227c422d84ef252919ae5b2866b15052d5e6fe8ad314c22d7422d84ef254d2d4e006860d1bfa099c9938a8115b3135c7b74a0d9bfa287422d92a68cd72d8c33544238536108c3bbc2ed220d108e21182d51bfa283409e84df15b21e5c36d935705be3be48f08dfd14aa288a335c285143e068c335909f0eed2b666fe909713e119ae50f866b16e1283614d8423001a183499384d7027a37f43cb86db10db4c74430c2df1ef9108e21182d48e7f09fc1b942d585aa1cfc51085ad16f11cfe006829b05aa169c16d894d1ae10b5656b886d053600346fe864316de0b5451084e50f2e1b6c39f886116ce116c49684ef254e2a12496d0a9057a1a9c2898ecb0619218609e939316f11cfe5b784e5125a2ddc9ee42d5850200343068dfd04ce0b6c13a932716ce135c09e87970db60b5416f830a85370a6c296cb7b001a190c29685a70b6216bc5138ad916ad14b656e8dfd16ea139431586cf1976270219ec4e51ec10a6e006829b162228349c689a28537003468b829b0b4e0cf46b98860867b169c56c87a28537345c006829b067a183416e8d1b1bfa142c44e81a302f2287a19ec29b1a2e00343068dfd05ba15dc11d8b730e9e1e1c8ca8423113a068c50e833d14450a6e68b800d053614b239dc32f01ea40f2296c73f0b7214b404193808a5b37f43a78787232a142c9c689bd1bfa0cf44db450b82f22b5214dcd170aee0a6c5b991e70663142c198429b9bfa1d3c3c3862b0d9e4654211918b001a15dc279860d1bfa457424584510c0a117c984829b05be3a6412c85270a5a0cc4286844d0fae3f2439d907116a535ce16e894c9ae32d442d58b789a2f190c0bc8b6e95b3020c4a6429b9bfa3be43208ad905362da2506c5b11a2e020c5064d1b89ae3b7c5ad4d178b4e16bc4a68b089a170b7c81a4c378ea21ba49024b9388b245325bbcb7b23222dba5b9c4df09d62d3239fc4e50e7d2d8e09b91ec96bf13945414b5d89ca2b525adc4eb09ca2d3a5a9d06704452d2e28a80b8937726ec4ca89bf161f0a043ce4b0d96a229f48f28b54961724b447b93cb12612b465688b0b079a0f2c6b64b0b9caa0f546b84ad19ae6397c1e88e5694ff0bb489e49198a2a0dda467ceef2215218e5b98d1b13711ede961835e8c874c3c00644d58a1a0c2c13c84d4877f4eac1df44d59d961dbc321409381a6024a234c74f0e4e1e1c767911082ff136c2738b4c82cf1a9c30484610a1e20243f283bf0c821f7485480a702ce1a0c26a84f10782007c090400d801a05fc304846909e2118428786410fba059c26a91ab22c511a6341800c82cf059c0a184691a3d1cf628393451d5a13420bfc00d02fe0ee6278868282ff0ee40068dfd0e7a21945ae8b4b0b5e05fc275877b16c2143c9d5828326f2170413c8683042e18cc31b81e7274905fe585857702fd1cf600684e90f6e2e4c28787dd1bfa1e8c39387890e7a38cc8ff8b808e7b37f44318f6f0e79218e77a8b53015a2dc2430c5b127c11ede2bb800c8f4716bc2d48b548e8316fc75f473fa71a26e239ece6719291bee28790a887732b5c1dc800d0df62b3c2c28ad90a6213c49498ad1186e2b54270873d0b62020c500473d9bfa1dec3ab854d0342265237dcad109ce16bc6fe84c313291b662df918e8ad31e1c260cef1263d0ee60068ad715ba2b446fb8add077230dc56743b995a215dc56a92d5015b) (ReplayFast.packedGroup 6 0x23ec24e858d11ed23e622b819b01c2238c47d8e731caa47fc19d82d111f1238e0cd84570c420384471818f11f216ac2758f610c1e240c9878ee111ee0d3c76a48e38336115c070890111c6183c481930f1dc223fc47b84e51daa239e19791fe91c716a43108e8b1ec20cbc26f88fc88af066c07084a108ae05cc539445781c2129c254819b08ae4c3c0c786211506395c547834f0b563b547b0860f1559115e07084a70952066c987862115562a0c22b85a909ae47fc7b0832f0c1e3b5455648c9a09612d407a832f20f5115e5558a830b52397c7fe90af1559066e31086110336115c43388c90c321e1c47185ad1ec213a436e91251215238e30886190f0e3bc498f88e89193219c22b891d09d2066c47185ad0efb18448ee4457833618443108457119218643c3818f11ce3dbc360877c91cf16b42d588e69193115c0cd86110c321e1c77888c91dca43fa464c6110c4228bc7b786190f0e3a84745832f096a1df69e684df126d115e0cd86110c42038425484a708ae1df4279818f27b628642bb8b731ec11df630886190f0e18840c7925f0efa4f345a7477d95b24f6a22bc6110c321e1c778866b119203820cdc867123e1cc449186110c321e4437787870dba3bc43b18ee3033203dc85985bd263e020c8e3890a81ef184430c87871de23b8c3b180330f0a1b4413f93470ece18842d4853320923a2c0cd93771ede1df407b84df08ad248e30891b51239247e433861101c218643c38ef1123e324c98f8621128613947b7858d19f1247e30886190f0e188448f81af09ae13dc7b785ab02f224e248fcef1123e3b8c9e684a301ea393c0a0891a8e63184430c87310f0d219e30888669193129c31081af09ae13dc8de8f6e90cf09fc69b41af8c2234aa070c0e1035e24140b98a78835f03840d7892311ba184430b87850da21e1c778891505c208f2325cbbd05962752258cef1059706848eb40e181c212c430e87871de24f3447c82cb12024d0447d84f706a6160477789031eae0a0447a42cb85962322258c17309611676310908b1d560b2c236898a8963038407c86c714bd0b2e29985a90342485211ec61123ae195c0eb9252827f4f344d240e181c204fc30886170f1a1d843c38ef11dc6160411e8731068214d47ae85c11d0508f677887311a8a4c7c46941918106192a09fc13f03224f8c2c088668323184430b87871de21674919823c827f35fc2da86110c2e1e343b0861505961604258810b1b4e0d049f18535037a3d7470f85c103a239dc8b78191044604fc3eb85e28963160425893e310cf184430b878d0ec2255c29a81bd1eba424c43344b18c22185c3c38ef10c423b8c07a912f1a8a12c42d5891a9d2b16ac4b84b4ba2de4d0c2f14a0f84b2176484e82fc919b074c9a182530c7d1ab60ed8e948d230dec2c946538b7202a413b88a90449193645a822481c3184430b87871de2038432690b31dc5193630886170f0e3bc477180f51a7e3c02070c0e10c99151e30886170f0e1d4c85585a91de218842a3446d89ca422a070c6110c2e1e1c3a9910921561d9c2d487850da21b747788621205a476423680e08c9b184430b87871de21d4c329864d2211194e6a289208c9b06842cecee301f22332259c5ad0b56283a236c5a91cfe1e14310861104fe11b481644b1a142247a11ecee301f2238a070c037209214cc310861104fe3b8c0cd910b268e0c5c070864f0c9a1ab432984b1096616748139323047a3daa28bc5171695069634881a491fb12d447e48cf8b5a48b22a3cf6f09ae3cac1978547119d3c068cd8faf1675368e15e830c881f16dc20740ad893202b2198c507066129de0678a768423179410840df880a037a565c0cd1e0120e62208da2877b13c41de47b980de2b2a22ec45d10710a6631087b880a3014414c47c785b61f1a10bc621042d0846313821086e309641b840cb81964f9a02dc15d00b5037e0ae80de9e0f0bb48fb4f0589ba4a02780c4031fb13bde0ed9164913b189444e4907a59e4b4448384a314713bd62dc864a9a633fbc0b58d309617422c2f7925a8e4b13ac49e425784ae0f0405a8f9b161511b62998e8b08da1c92775c4e5176d2a5e27484df152d138654d84e115553ba67b78aaa9dcf13944fc4ee1894612a49c54edb89ca13ac5cd4ed586f21164291903c8a2b18fc28a93069d6f13cc72f4ba389d62e8a739ce730932129c47d4b8389be2e0a756c4e923953aae2728aaa9d532aac8e88a9a9d4313ac49d4e95846643a2746c5170c793a26308860f15653a068de8bd89afb112c13c805f01b934e669c8d7c9cfb4e0c3b7863e933f1894310899e961b13a458644d58c761352739c8ff09422a62632caad09322a72589cc651625397e1bc84590a4640c272dc01f08c64aca72bc4e509d62a3a72ac4e911f5392627484e5153137de27584e5138919e620986789bb337644fd85a913f937662d685b11569375e94d8a3b0b5a2ef26b9c4e909d62a325b1c4e916c535c62d689c89aab13ac58e4d1b89ca13a45d94b5589d204048f94a2584ae412a50ccb55143216ac5124b558b5a16cc5aa4d178b7e2532433c86724a532ee06a8228972718345c94ba389be2e42221cfef0a12110c9834b7d8b5a40da5accb5904492826312862114112dee069824c96f3008c5bbc87b24e12dc61798b6f8b9e18fa55fc349157d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e07b86210c3a1e1c778908b0b5243fc07a919c81ef00cc72b80f70c4200cc0a3827b047a16ac0198f610c1e1604632429b850246a20a3c03301ee09ec14d8147151e128c8208a7c828f412c31085ab0f323d848b487170bd2410481e832f028e2a8c1d88d951d09051e31085ab0f321c5c251814715010a6e31080f522d216ac54784a30b1a29f213dc0330c42422c2d58a7102f22a3a07bc0331cae03da11eca8d09322a3a11dd1f9153503de019862101c2422c11d86210e4e1e2430c860f0c2a03dc14d423b8c4203843bd875709463ba49588a8e81ef18842c38ab30986263a070c5a90b562a42019c0f70ec600cc0ce861104fe3d6407081af82022752070c27f0c223d6407a8d3f01c100ce07b827f0c2200cc7ac80f501c204040d740e181ee184430c87871de2475c0cc827f1eb203d4070823b1db644bc98f8eea847703dc01980e10c2218643c4827f1eb203d43c387131de2475c0cc823b047a12148978396847b03dc01986110c3209fc7ac80f50f0e3bc47b7823d246609ec16ad31f13a909ee30880f70c321e1c778803304fe3d6407a8f6f047a48cc31189df04fe18449178f58847b293c944874b209628fa11dca17167e1d2c2728b2d225e2c846b48d2701022cdc2778d3520720cbc1ee8b1481c3184430c87871de200cc07b827f1eb203d4070823b263e34fc5de423b84fe18447ac80f50c321e1c7789385263e06be69f8a3e81c303dc019827f0c223d6407a86190f0e3bc407081af263e43fc5de41afa70a293c3a590ff147d038607b803301c228bc11d40e181ee03845a1413f8c321e1c3c4875304f5038607b8033270a285a019c13f03ee03dc30880e104fe06bc2a2848b05aa3d6461786110c321e4437787850da21e1c36e8ef10ec609fc7ac803305c239e417e823d0d250b5607080f7027e06bc245827f0c220b520d7c0f704fe04fc30886191eb21e1c77881af0202192a16ac2d51659115e3128f6e827f184409f86190f0a1b443c38ef101ee115c237931f13aa416c11e446f8e62115e22b80f70c22186413f87850da213042c089e708de2f72260c179027d115e07b813f0476115c07b86110c321e1c7788b9f0596272222bc6110c321e1c36e80830ec606643c886ef0b4e471c2d78b008477184430c87871de23b8c07a823b072f4c7c887423b8c2218643c38ef10ea61e2422c904b207a115c1978f6f04f64a1209fc13f01ee184413f8f5901ea040469f8b2c827f03dc59f8615027e2c8430880e10c3209fc3a58f590f1a2cb407a8707208240f458a832f094610ac1cb82c700a604d20cdc5f308f504fe07b8b21168603dc2d784eb0c2209fc7ac8f6101ea0404920904b165903de0cd813f01ee063c11d82d10982184430c87850da216040bc8a05149a4c444bb44c18c2218643c386dd0c4216b489293551edd08ee09f819b0c2218643c380f70982063c04185b702f20b4430886190f221bbc3c386dd04762b9a115c07900ea08aa07bc13f05a203da11dc4b3238d03de09f819b0c2218643c38ef1035e03dc98f823a896706643b1423b8c423dbc0bc8d0881ef03dc68d419b827e066c259818f0b1a0b4430a924d1a26188430886170f0e3bc47af88ce833704fc04184b30c1608ec259813f031e185430885810a8e066c2b486170b1a49320cdc6111656269c30c85350335151e2e0863f05be151c2cac6112369151e3088b2b134e18640de86430f0912ce09f82d10966344c31086110c323d843c385a91de2219a259c13f035f13dc0d7413f9a6204fa12bc5b91ba9066e665878c827f04fc31086110c321e1c3c28ef10336473c12b8f6f0b56160498f84b28337184430c87850da21e1c778862108b2115c7b785a90b56066c5cb827f138a16045cc846f837a0a8a0cdc179241e04fc3108611033611bc6968b1a88df18842518f610b562c742c68b088337483c31086110335095e30886190f0e3bc43108257237a3dbc07b8ee308de2eca12bc6210932481c7b780f7130504fe09f82570c4218442a391cf268223fa2a3ce7f0f0e3bc4310861108b2115c816848582f2497a22bc4d71dca121212bc61108ae188412b91cf205a16ac73f87850c2216049a084b384fe1b4447b82a284af185422b82c701c21844041862104ae12cc81685bd010639fc3c38ef10ec63b8c0cc80f525da39842ca8e650bb208b480881348967135c1b24457827e184422b8621239e238c81644579cfe1e1c36e8ef10c42151c9068ee320ee19d447e413fa41e04fc259862120ed04fe90784570b7a188430886150c2e1e1c3c68761205a16ac79582c7027e2c640cc825725da16047308b1f0b2a165c7ae4257a09612d41a4825688af184422b48ffa4c23d8247ec5a90b562b82438c20110e123ee30c88f9a79a1e1a2cdcd011a0e166c67448f7971206f44e148e3a682481a245c87525d6122c9c448cfa63e2842433d31f16511c9631088ce88af185c3c3920f0c421d3c9e691c2833716a47b040e181c2066c22b8905095212842538a89153e2abc7ed84f302223adc54993db065e2ae48d88ab488af066c070886708ae252495c849912b219ae28491f488af18440cd88670c321e1c77880e10cd6184430c87870ea61e244ac84a312623f6c22b858d12bd115e49e85af127a1c94693827b1a4a25420cdc0e10336115c47188f91202) (ReplayFast.packedGroup 6 0x2a7c3108d2c828700cc0a1823f0efb358c3e3457b90c2494a0a1c581047e165492c857b16c627c40a1457b8b2a08fc930857b0efa27522bdc58d047e16042ca857b24c2496430a878f0c4e241a3c7c1cb006515ee019857b103607943c5901105b6160411f859524b2185c3c387671ac607442da860b0f1e261431085ab08da26444e989cf0a6a2c442d183b11399264613a81d10c95261613a864b13851e3e13a864b13a915ee2c0823f0b2a49642bd84eb0c2e1e1c93087890f1d15ee4e1857b1451165611f85951ae6261424e858d1bfa11a453e85ab1511261611f85951ae646ba0e5c5091fde4eac0e58a7e91f704043a591690c422aba3c7c72703fe186e3108aea87ef040494c931e847f163411f42a181ae08b211fc23f00660b6c987858104ea0fdc18582df0542186c2518a7d150e2a2447c91948c372a3c3c788fb155d0a86308827f0c321e1436882a087ef0fdc019823f0f16206c13a8039269a192a1fbc9850b02348c30c87871322128c30d83f6932326cc9e689be8c3700cc11f827f1efa0b7c30d4985a61e262c4e286110c321e1c9e689e68af7184476b923287ef26149e68990847f4c3c2bd858107ee08fc4ef86270bca183c3088e571791189e30c87871de248cc91d8e570be23d8211fc0330b6a0fdc313861d0f0e08fc4f984e503fe11b45018623270228aa4f9c3f70c4e08fc27183f70c4e2824845423f8b024c3c516878f09d608fa313c3f70af64c3c313478f8c1e184455646278c3a3bcc31343f787ee286498784a324bd1d362518a1887ef15ec50c861d0f0e3bc460e87850da21604987925f07ee28c44f9860f037a09fc15143f78c3a1e3c3a685810b560fdc27d8a5913fa18743c286d1037a49149294c1d8b6648cc9698a6293e33ccc91949df93be128c6fe8b5b1ede27c24efc9f9145a13ac30891191ede03d4311904b1485189e0ce92331cae40ea2bdd30f0b02348c6fb857b1ec2188c2f886211eb203d482589de8af7160469186190f0e4c3c60e857b1d2a25f22bdc6270af635c260ed2e112ed302e16d867a981316f41164bc99ede2ab42518a86974349ac47e874e8adf3db42b74b9f88ca4af25cec16901712e3e0ce8762971b4c7c4f84b8989ae1f825c1c4eb23a92dce481824d015207d25abca19093a49825a7c5af0b6227ca4b8c5af0b6225c24e3c9790b66271a5a2c5d703752cfe7e08f4107e92cf62788ede963b176458e4a8585ea2a12596c9cb010225fa58fc8d902ea278a58ec5d701ba1dba58ccba117a20ec45f24b15986e4422584ceb320052c0614292828533079c324909305312bbe25392e695b32b648454ae1a11215aa553c2ef154d2b6649c8f60957312844874ab3833e4682551cbdb02f22d1253cc4df09d22732538c09321ee178a11fc23f1409297e5dc833b1739293e2728a50944b114c6cb4a17814a018a508c4eb174921464288e32934b094c73e491f923e2f924c7c8c510861ffc4428d61114d260e3128621160d255e7f4895692b73f2418f854292b33a440da863e92af3d1c32049519d5a13a411e878692871cb46c6416782fe059a4a0c5e7234124f627484df146d24e6307861118c924de3128623121a05d45774923a43e289248fcb0303ce295a245cbc509162bb2196c605065924769d393a31f952416208836a92074e3c1124851920624145df47e9827a2ec23b6c8510eda1fa2482c333066e2e82481c335066e2e32480c7ff03ce210a42cc17502e62d020e2c1c512c917be2f7885891ff256c0bc892491fb137c2728b8e91ef16d42af485f80f601d4568885e8a8f151c85148e38aba164a349c3871c0d14fe29f857e8b2f1a4c2cb46738ce632c2260c4c113dd233e6048c0b1b55228e65e81d7197d219e95d8a41093e23ca3ccc0b5044d1d4e00f83608e7b11b44f147318e62237c25188d68e6312a425289e88e270f0c9398ff88e1b16d429e855e8ce7228c0ec8d3889c313843394707837600321eece5307b91ae6671838519c11a4e3498ce50726389a349c395071e3382339ce5d1cc63412325c64b21da33740ed8df48c97384c35c8de28c873374706838b1c1117ce88181d9072238122cec04906c1166e2ae81ba80af08cc02b459799ce38a41c88e2e8ad30bbc65145478a8e076c2cd45479c622cf472345298a52339a02bc0c703b609ac7bd80568a5338a41c38e2a8a0f335c66d838319a913b660e910882fb03140be446f8e1a11bc87e8d0289c31384681838919fd13861c69120865b180c19644c193960ec44f043dd87ba3962245c1e7148111be879838319f90f7668283871cb9078e34f81e282ff26dc0bf4167928212a40b3439790f62d5a198c441066214a211ed3cd1705050e2758a2881e7143427685071c5a03cc21083c10e7a007c0a140f789be2f22019c03301ee29ac07b803314f205e45574147893a4d0207bcd31047a051c07b80331c920d4c27284b509be2a8a13dc875225e4094081810510f508f60a386290066185411e827b09c20bf69c6867284f7139475584df11922a8a11ec6290b39051e11e8147006609ec54c861519364d02170c74b13e909ee019814702f21d2c539423d828e00cc3108615047a08ec2d484c30ce508f60a380330c4218743c3874f0b523aa20a3c0f7031e03dc0198147047a2aac8ff832f222508f62518fdb0019)) (q (ReplayFast.packedGroup 6 0x2b9a170c1ad03290b562d88ab2835f06bc01942118106345a0d7c21105aa183427b874105c2084416a84f7035e16a49c282fd0c223b9c3be42fd835e0b849c282d50b52188417e833d140911a634c902685fb14cc2d487c70c310b8698782d5835e16a431082d505fa184419e93cb05c2273a17ec2d5035e16a431086151c9211a454c82fd08d911a62d488fa88930b6c2df8275087a1e3a16ac21106620b52170c6110b5218847b7911908e63a2a16ac1af0b52188416a938505c2184413f833d221a28e2170c2e113f10b561688210835f084423485bf035e13dc3068ebe835f06bc22482d50f0d112630e861924aa161c49c42d588d206bc1088ef108920b2c16a41af94d618443b19119034206ba234d38513fa48d43b1444985b62abc3a58d17153d0c363788f3e8613137c2728a42842305fc079819921d616a43b18a92839716bc0798199042105fe0798199205503ce079814302fe1cfc0e58b970e962e1c9068879061a116430685a7145e020c184430d8cf203e408c893a839705fc0a181cb0aee2e8a0e5c73f01e6050c0bf850d10f22dc498480b9261e2e1c0e58449001903ce31480f3061a11a40a1817f241a0654019867901f205e408c895488d305fc0a18d3f0aee03d435e430d8c5203cc0bf81430b564c3c0bc8bd886134eac654830c81e703cc0ca803302fe050c58683090cf20464859430982fe050c3d740f3832a00cc0bf8143161a1c044db928506121e5c2f386e908d203cc5de470182fe050c58685ab177a072c33587a28c5306540a1817f1aaa00cc5a185ab02321c04490462781060b72242c485227111ee19d847a82ff2204313817f271a37dc39d417f8b5222040bf81950c51220698786268efb04fc95186788c4f05fc31391cf0efa18842d491ff21164e3433c847113851df65c5874b1735189e5c4873f02fe050c313938d0cf204044e146278b522e2c4408b710a1a072c984800d01721126284844882ff13ac3be84eb0b5e4e3409f833b0c4e05fc4cb8f61240617a44ea89d321862b3c4e640f38bd2146407981cd0762477c74b477d8b5e1cee09f873b0cf11cfe0ca8032827f04fc2f385e502ed0f3e19a83ce8e0303e433c45ef820217ba360d01120360eb235ecba30cf345a42f285f11eb1189e2a28700866313d419844d58b5a2d9a08bc41f022d090e121867888af0334a12443b870e325a0e5c49d235d06560e58195042f0bb47be41958396206c3c58615028610ec26a8df7032a079422b85c10b92085c4cf8d232132272226ac1cb103607940ca81a109aa17042e48b15271a16bc5a8873f1525065630a81cb1036050c21d84d50b9e17249bd88a91d1206540a1896f241a3d8467787ae89ab1e2c22bc82f206603541df443b905e0b6c21d85c909aa47d42c9443b905e09d42dc9033132610ec2239307220d072e0a1862708ae072c3558a2f0efa37dc4cf9385240625ea22bc1cb0c4e050c36086bd1bee115a360c6c12719115e9c2896b08ae25a242fc27f05022602360c6c11c162d3a313c1430396189c355885f02322c7a42fd20d145e25bc7b0862b0bd6183c367923b14a5189e0a181cb241a189c35e899d08ae2632313c143241a189c3088a9113f64dcc53485b31139189e0a18a2f241a3d843138625140d1f1e74587870f0a0cbc98947af9d0222dc3a592068f1f40cc2e084ba842308444a08f608efb28bc9c64701866a0032360c2cb169d1af64b889c68c9b4f4486444d180ee01ec268464988de217a30dc60b0402116c25a8771157d059e15a930082871604060c61b0182050c0b38503261e163408c87af03e6165426b903d01ea24dc8b4461b8182169c0a18167261e163465493ab02320c3c3d780830c3622d4386903d045a12160208b72818312140a18167261e030408c85030c9218745d087868c93187447c8700890b050c0b38119261e0304324864d02ce4c3c30e87910dde169c22c860b090a020c5078ae10449193658d8175123519262d587008c532c840bc8b9a8c37020c2da8359120601e42ca439788b22b020bfc6250c35059e0b38083028616f4305817f19524eac1b284f908c22024186cae10c9905fe0b380831ac616f40a18b7119523a0c0fa87bd120601d4042876e82cf059c186861502fe163464a417fa39e1af436041678b6a182c0608629061a16341cb8b5725764ae40b3862102fe3fbc2f5860f05be192448991fb15d10e5e11e861d12a20e5a314c2dd162108f6314823c8e9b13e416e83648d83422c3128621185e394235ed1cf16ba08f21cbcb0b2116040492d43098c3225447b0423da35e49820bfc6191ec21e1c756817f047903062c6814322e60bb47be85d90612050c0608615061e1af418687af0d8207cc2ca8af509ae0e5a35ecda31929165608e835c872f40f407a916886bb0d641a48396861f1d3492f4167936e059a060c0c1028617648b9426986ba1c32060c58102860304134830d061e18dc0f9430d8232050a134c143057a030413482ed061509a631b814303e711648188181a6fe2832060c77d02860c341848143057a0be46b181f301822dc48b98655214a43dc04a81cf002a192c8a581bb136a1d2c4dc40c18216355c60780031b26367c6d081810462030413486bd1e521b1c7b543099af6050a11fc2ed0611050e11f85810b2a49640a18d73151a) (ReplayFast.packedGroup 6 0x3154208840d1c32386c19190c5087e054c82b8d99091a15c47938732805f199c36186610cda198c708823719be01346698ddf02a600bc1018d9907a205341318e1b1b7e05c4072874910ee104c71040a381b6384411b80d919be013406a8d5b004e01b405d8c55014638642088e1f071a0ae432f86671e32032c38486c31c2a05740ac8e211b7e0aa46ef820302e2334c13142a981d6036405282a91c760ad45019066855303ac052848f06d60c44399428582a63662051c49301b2337c70f80db1c2208dc02680d51ab601b405d8e210a3a104c0ae80a3029a12bc8bc8dbe84e318f47ef863e84c31c646da425b8dda45c2104c209115e1aca128c119218632520e1d38d133506465b880b88277135c34190b481d3040407c8928817f03e4469407f9b5236246c98da10552367a028c07f17be01440bc8b4680ff416c03f40818b72064203fc07f17862c1404086c51bc9020636d931d026e04f45e9845b268901fe582930d0d8a1b6c98e8137027a41645e94051960a020407485bd0c160b6c0288abb118601fc5e1938117a604f443686df1d9e35147718f4b12ca03d40cc903d103611641ac8349211245ea03fc0511576020407485bd0c163afc16d81c3050a040498f86cb0d8a1b3438a86db0d1202fc5e98b1109e22f7c5d2807f026e143c5f3858d27a616ac5bf83af066646b205fc05115760204074931f0d9a1a2436286db0e7204042de860b05b6070c14281f7117e04f422984db00fe223425e931d02aa057420582e3017d03a65f18be701d224e42d48533272e1712074cbe30102099c5e9813d10da014455d86df1d9e0b2c4f6408194b62c140408be3161e2f9a040c081174a03a403e85b704a213dc1a983fd088a230c1df40e984a202045d280e9031e2f8a074c25101022e945828a5b00a22aec0748bd3027a2f9c0f38b0110aa1e4a074ca5b0b6213dc0748be6810302043128b048103296c2d9808117be13943648a5b00a204ec55d425194b62f9c2d6862101022f7c028939715761394804419b852646fc366855102a31cbc0cd40818aee2f4c1688ba5160a296c0408051157604f43f084f3178620740a88686841716cc39341519d9e04ee91989ec81d3296c0f3827f08b614cc95792130dbe1da42348b0080a32c140288ba501d2296c2d98a110c4a1b240748a5b160a0a0458d40e981d204e615e8d7481d32c14140805114222e944b280f91e9e1b1436686db0d1201fc09b813d17a641640ba8bde80ff39bc58f405184e227b431b8635160a2f9c10b8a5b03ce16b4176815104a22a440ce92d3155e096c13090830d961b142998537026e04f409c813b0d6a1d9436d8be317a6082c2d0858d077a135403e807f029e0ebc96e83fb00a240741ab80e91b3909c65828be7042e296c176815113da09c4557853313922f8a138c21714b60bb45f38bdf16862c1418389ed04b22a420e1c4e509be2f7c5888bd282a32f9c2e0815114b6070c819844116862f7a0a8cb050b5a079c0a8819d13d9054644e90831e9605447df425197ce2c1446181e504a20b7c17582e9036a3f445a986df0dc240cc76787650b823d3c90280f5272e410c5f142518b6e3d94590827104a2178c2208bdf16860c1c96281c30c621dda5a1c2bd02ea2592590cf7d03e12c7e0aa80811efa296a58dd23b13d902fe01880be88f303f46908478962b42cc0d78934961b162c0064b0b82022a82577c4db1341250e4e5819d1469132e265933a8d7713c435d40038006250a575c01326d52ba68f488de959f48944f5819d14ad13060ca84c0957f40fc40e4ab98c162de2559c62b1cf63d82354c27f037a1aa491941df837a48cc12f81de955f16b471a4aad8b5a079c6f48f4e9527097c548c19d04123ef496946438c862a369c883950712335a544ccd114ff37bc1c68df4942f003c50b4a7d996632dc0eb8cb494d706a40d3802294b3237c17b88ca8b3f06242cf40c5818a0172529c6410a1e49ca518c23303ae449a50ac6070aae3e624d6c0e3063e1cca4b6c96d135a067450a4a2d8752492a515c04b008a44e2514c5671ded28262468ebc9393182c4e44a0791e6079c48b4a03891e3aca3cdc40107961e6a4fed0ff203527e601680c500b127ce6788e3f070e38f2150c5b905411d4e008875293e313a446942a19f820a8403449df81523f824e4c5bb1d0d271e6b78cb9070e35b22edc5db1fb926de0718106933f0a2476940c1a25e0302244d39b11e5018e03191410911240648088c48f872e543e18d86933b4b7c93c863e932f14ec4c9c11d004526462de853d034e157a4c2ceb30f5d25f627886d892e33b2c6d1496996a60fe213dc27b0285254622d860d241648da4a0c34706ae4b3249dc44103d124e60d089ec926f1b6c2e0909d1fa124860808bc4923713944f448fd8202275a47dc101148123e604480dc847f0b6c11f472d8342068c4be400380061cb41018d9a916f068c0d088c688bb071c22e43c5a1920f12440c6250c42245243ccfcf06be121a3e3ce011c060e2c28347afa112240a3d1c3351cd11e3e27588fc8efb137c46a473fa776363a39dc07900ea08a2380c2f516a51bc61d7832f18b51af6007801b06c2448a34cc0791bb514460f28782877714441dd4629859211ba1bbc51106ed11ce2368732887710ec64f446d8042432a17ecaef1572))) (q (q (ReplayFast.packedGroup 6 0x387c050802f1e0609343eb83e50792387470d840100c2337c064839500b61c7438d86630e164dbc02c805d1bbe00147878215076a05942a34061809200bc1ce806480b71f5c70e802f049a387c018851901920e541e483e5055210b2018c06100b600bc01883e1049900c60658cdf00b60eac01840cb9ab6039470b803100b60e7c70c831307020284415865f1e32175c4828e228147038c2e140619c36039470b805b00620e041cf83ab1c3e386466f802d26621c1433482b880b7387470f8521005e1bfc70e80cd00b6388406f8e171c3e00c41c080a119be032c6ad882b0cd205b439180a31c36100403040cb819a028401780751e0609341e483e51c3601cc200842d0e3a1c6c331870b05724dbc0028ddf076a3c3c10a90a31c223abc0658e1480b7387470f851b00620e0401786ff19be1e540ae80cd01421c7438f805b0cc61a3c415805d26de05f46ad825d1bbe3c3c70840df9c3e3874018838103263884202851b01be03343a3871f02b610b20c9c32f006200bc37f8ecc82b700bc1e483d5049a356a031c86510de1264435403181ea00c47538e1f18ae056c0318907005e152c7818ddf040a356a031c0e51c2e387c0318cdf072600c47538c95014207dc08a85c307ae356a0adcc9502764024733414d8b26178418841259056170c6ad40f18aaa3c9a072c03101c631a2031c02f164900c60188e1f01ca387401780f1071e0e5470b8cdf08fe1204096806281e3387c0728e1d01e2386423580a10926388428d84ab0e6a3c8a078ce1f01ca38742908e1f01ca38741c4803108d6028449584ab025a1cdc6b38cde806303940788e191fb60e0470f8e1d08d60284017824d1ab600c470b83a919be359c39b8521095500c6434803107aa1cfa078cfdb0702387423580a1005e0e8c1cd8cdf1c2e12d401693b11d3e09343308e1b15a21bd407840e5805e04940728e17029a386c18a815b0bba4b2c7108e1908d6028470f838505cd056e072814d1c360e0470b831508d602847fe821d1ab600c41e8833f0de61be478c8669266220ac70c83a119bd053670f8125005e105422780e5096a4b6c74f8483043a356c70c83811c2e02841d585d719be388c41584110cbe3c6486b40e5874a049401783991c32387c02480a124ee277c7968e1b0ff6356c072806519bd04960178c550792444c1f6834b009211fc1f583531ab625340418f9f00ca377c0508cdf0bc23844669811b840615ba078c315067d039e66f80e5871a0c6420490f1105503163f8847281430bac66f802f1c3e049c37f8d9880c30f34216402f81ca356c0688cdf005e048c0928d99008226da017c0e51ab6034466f80d31c220284710802f1c3a08dc0738e0f00c2085466980c5023619a2073c04d00e208c422b406180c202a40c981ee81cb054c6cc80e5014e05341fd40e581ca36fc073814d1ab5039e050806101ca45446df814b1b32039c2e140e580c2029c07840c382a60c32050c02f1c3a039470b80a10186337c9d8865f1e3221a417140c385c6039470b80d11ab600bc70e83d510d20c8c37e40a18246039470b8061005e38742498e19080603b47f48e1f056a030c70a80a11ab503960178e1d02b6101c20180e51c45056e70f815b04c6337c095826084c703446ad80610c0a0ad40768493256604b4142426182b6018411b802f1c3a337c29082b501da124c71d8e190092359c39b84ab08d6043a0adce150142356c0a6900f1b7d028611b802f1c3a02ec06880d319be384417d815b1c3e028400080ca81431484095868d057101860178e1d060e098c6ad80a11c2e018462a8407080610047118e191c3612341f290bc80c3387c0308cdf025600bc70e85211fda028470b806119be0c1c0528c55005200ac6cc8ddf091e26b2065c04d01960982050ce1f00c2337c1318d5b025600bc70e852101a63844183823713f21994334868f0e4629dc71182e9014205f417d863b1c290aa62008e1a84c7018466f80271c3e0c1c11b802f1c3a148415c86690e4605346df82a91c2e098c1e483cd06d5098e11b802f1c3a02ec0538153085a366420082628553018466f8e1f004e08dc15c86690e4600bc70e8521060e029c3cd815305510c360518d9880c3387c1838237005e387405d80a701a2356c29083bd1c2e0f540a9814d1b3236fc05180611c3612bc200830d07650ef61de8e19060e02ac62a831b073a28221dec0d11ab6387c183802f1c3a0ef470b840b07920f3470d831d099605c2205c02f1c3a387c1838acb0e360c8e38580d11ab6054c6cc80a70646053425783fb80c236fa1dec0d11ab600bc70e83d5281e2b2a1b5d0cd1c350c8e053815311420aa2188c55d19a50c1e7108237005e38743ca87190e8a037a175c12b1c3d016e026871d0e32198c02d800100b10ba611b802f1c3a02ec2194237846e00bc70e8e1f07120b8e2498e1885533664131c0a31c3508de0178e1d1c3e0e3c70b83891c32059431e40e582ca3862051c14d1b7e0394882402f805e175c711402f9c3e028c70b80db1c2208dc06c8cdf009a03546ad802700da02ec1c982b90cbe00bc710841302ba1c22017c0d901aa356c0518e1719be009c1c982b9005e05c60a68dbe805f197c06d8e1101b2337c02680d51ab601b401780cb1c2a03ac6d2402f8176036c06c80d51ab6028c70b802f014a) (ReplayFast.packedGroup 6 0x2fe07d80be81e301240e3810701e2487209fc3bd027e135c3d081ca877b0ef446c88df11ba072c464877d027d072e4f8813f87aa237c1de88d9027e072c468413f91960f5446f83bd11b2189414083d7027e3ad419780f5225a4fda1ebc3bd07d623621eac59107aa0c641eb88d287cb0f9446f83fb118e0b6c4be8d1711aa234c19188ca8813164418c43fb91960ef446c83f7834616c444e43eb8b5223721f2c3bd11b223742d491db0cf2231c29693f687af0ef446c833723fe23721dec2a90b16235c1eb83bd0e62063c18c88d12082138c07a88df11ba16ac33c43bd91be0f5c30e87871de20ef446f88cb14b2445c1ecc19901ea44bc0a143bd8c1e236c29c83bd05cd0f5e46f88d30e96235a1eac3d50a1623421eac58b11b2161446d859106320f242d7847706421d542778d2711a90ef626488ca87770b9477143b589ce11ea1d9ca2d167d0cfe26e833e874316cc5c1400b81aa002a1cec4f107750e66438813a86d706dc2f9434b89d20fda19fc5ab07b10c9e1c0886686470404229813d1346205c6864319961a0c4218ac58b03590c466fe89c1062226cc4df85ab01e613ac0cc8ab2862327040068581055226f44dc860f0e9618644da87870f0a13dc1a98ef1132a3bbc1884313805634bc51843119e964c540cc852f05cd0bd680c8ab085d70bdc0a042bf84820a8211fc2bf047d079e2d5880683130bd445a417f83ce04049868aad126e1b120a0c1890282164457f41418282161c0c4414195f6183c0c481410b1a0bac57c41418c321e1c77881411f62028a0a0c1890b222bfc0a0817f15f20c4c0c491950b0e2bea0bfc58d031105060c481410b1a2be20a0c1890b222bfc07a8189028205fc56f430782da43aa0e1c0450f79062618881890276028c96a91ae8313070c1838aff133606240cc819d028608445024189860e2bfc0c4831515f6183c30b87871de20a5407a81c3060e2bfc0c4831515f6183c30b878715fa410c9e68ade862b16040e1418983120c4657f83078b16070a0c4cad50952243c08c81c3031e050c22c8833060e203c0c4828b003e15741cb43078232185457d83071335070e57c81c315fe06bc1888119121d0c4e3c382eb22010c461888173158d0c460e18aff15aa12a457c81af0622085c502431188fa1e1c35586170c1e2bea0e1c58515aa2be40e1899b15f613f418841e38342097c23e81e2862314c405183370202083a0e1cad515f22b7c0e18a6713360c3619a85af0342446c16541c383862bfc56a8af915be0cd42d7899b0342154c3ad86cf052a03e4947890e83872b7c57c85af03850c1e183803315fd0c1e57f8a67060e2e3c502430795fe299c0de86110f4e15ea175c1a113350ba60d088de85cf40940a142e38ce6231a15cc4f306410ad62c086771ac649e2154c5090a56175c7414285a2f2317a131cea50b35064e0c98eff1ffd098689a8eb084bb2a744e99233147908de49e8a79171e2a5a118cadd1702289c4e082058a6a2aba0f7c89f10fa20ec26e889c83273ffc74e83270abd05c629d855e82db0664079415b959e310a03ec8b700f9049632d817912d904265b88ca916a5039e5b885b70bc61c0431f40e58b6e037e2f1863f081e10dc98340cb837a0012064d2f91e223e72061c4f52159028e06180a31765030e4e781a1027646945db40a38b162ee40618a990c22028c51c80c90b4e032c5d9860b15ce037c3b191190c3206643c386dd0cea2c9c75f84f1175204f4211902881bf032c5d980c315322ee4066c4b30285032e5dc81af01872b9c0658bb701862c9c5dc88890192169c68485ab170a2dc42c0863f176a0b7c17a860f0cae2d4c90040c9976e18845dc813b1ec2183c5da85810191032e0618b27176e18845dc813b01963d8430785c91769032e1408bb7014628e468485ab0c162e142c08bb50c1e3d5c30c84510f0e1e445708ef10dde020c5078f4b03323eda064cbb3271a273a061c0a3042e28e2051cae703ee028c4e7828124761b2c3ab85850b1648245da40a397724e145d98581176a183c30c87871de24b4c4e740a187260e546f68e9d1be501f6477819d11b1018627a80f280b727a45a08be114a22a4c57f4059998e36cc0ed8db6806325fc4f789a1159e4bba001c935119e000c51a402f81063022013c5150c7900168078dbf000a052c6cc4005800a00c4013811101c6001470b8e1f0212337c1c9802e804f001470b8e1f0062146405086650e6e04440848cdf072612b40028031004e3864088849301c6457c8f380f2805f028409240278062009c0028110804f009c0518d5a804f009c018800500fa20e2013ce1f014200bc1268d5b004e386c08480e6804f00bc1268d5b1c3e001470b83850142042466f882b0cbe3c6499a8e2102da030a002c0271c3a001470c8e1f074e337c1c680271c3a0e9c66f87d71ab60124050882b0cca1cdc02c846b01c6043a02cce1f0062146405084aa804f001470c8e1f014200bc1c480590e3a198c0138e1b00b6356c41586ff19bd016e1f2824c80b3001470c84671c3d009e70f83891b050016002806119bd001601880051c3a110474e80490e0500160028d5b004e038c70f80310a32028402c83c9079a386c74f8fed080a141471040598142387c1ca882b0cd21c8c05e80310a3210b420284011c42386c43b8170800b)) (q (ReplayFast.packedGroup 6 0x274c29887cb0f920b0c09f82f903ee020c4be85bf139a188c8f782a3062e11540df81c10b220c6419c82750c9e030c36180fb04ca3682076c0e91d4e0b0c09f80b51dda02cc87f80bf0b223a9c161813f1dda0c6424f8337131a0eec35d89da81d33bb475382c3016a02cc09f90ff017e03a46d780ed093e1022076d0ff13a244744b980830b7e030c07d840881d33a9c161813f016a3bb405990ff017e1824197858501fa03a44e9898713a23b8c298911d0d9625cc3ab86d90a9e0fc433f40e9858604fc07480ec81fb4bcc83f8fe91d922e7a076c9db1312447413f897516aa020c2df849b01862762074c45309b60d2c4c040b38c12042c20a84591fb64c641aa80e90ae202ca05acea7058604fc05a80ed094a1022076c5850b163a9c1618eed01da164407440ed8b2204fc07680bf06b60db46d740ed81d240f400f934f1f9204a2074c1c7082902d62c580e91dda03b420589c51d4e0b0c09f80f91dc61b2c3ab80b481db164475382c3027e3bb415c810b017e2d8c4c389c313a20d6c1b685af18564022074cea7058604fc23580fd0216162c2c8831906b60db433840b58b0a162c2c889e513c611dc18c401f88b2007c95940598b0a0162059cf27020d024e1ad8361008a33ea046c337041d01662c88ea705863bb405980f5016a0164120808d012640f41a080e9029606f42cb84ab08f5024e2ae804b0d4a06b2046c05901ea010c046855d08da45b2046cea700b2130c1618241016a03d4776903d068203a40a581bd0b2e035402191cd011a0fbc8c7405980b209d409380f51d4e0b0c7768093206240f451980a70242007e076801e812702d475382c3024e0164776834101d2024c0a5c0f9208d024e75382c31f82020c30481bd0c260c2c16f8f47053a119407686d30dae181c25887610a5e42cc2b6855506ce11ea02ccea70586049c7e080b501ea3bb40498059207a43fc8524059981e4bcc0ce814b00b1024e75382c31f8203d47768609060a034c049808d228643fc07484b3226606ea093cea7024e03d41619367016a3bb49798672825312cc67941278f1602d407a8ea705863bb497984910252053c0908f47024e029c18580690c6e0b8c3d08314829f03d400f8315181d007e232801f0022123481e4129a5e603d402781270022019c325812908ce053c53e41278242029c03481268923181407693d1095a4aca18ad2d30d961d5c1a09171117902d677688cc81673a9c1618eed016a07440e9801d0166048205acea705863bb430480b5062a124426592b301da12f2265c0431e1e3bb475382c308ca132c16d808d014e0482265cea705863d1c1854491862a3bb475382c3082a124423484cb1d4e0b0c77689568997034c008827501190c567768ea7058610542488e5b0c120c54265858b09aa00742a18b9e89ab4acc23091790ce5132e2c584c984ea06b218aceed1d4e0b0c20a849108d2132424a8605062913267538eed0586132426590211fd1132e2ab8ea705863bb472d86090106374c5cf8a6a89933a9c1618eed1f323fa2261c55b0b7206b218ac6091dda3a9c16184bd08ca3d1c18582db062912f650a92b2892301a403380a7002204820e3c1c70f320dfa05ac4911dda3a9c1618609097a048405a832506fd12f6304801d003e03b4303858b0a8512ce0088015095b4b2409044ab9ffe162c2364415882a042a246cad70aaa21e20cdc4e7034216bc19d819a824f192c0938468854709fc30986d1054511f67cc907285fb0bf49a7447b8a521ae41c9838d1c4911e623c8e751ce20e1c68c447988f239ac1c68d0e88f30e141c98d1488e71dbc05c863f0492178a234ccc1114607740ed8d8a88cf016466681d71991115e88a8d02887f334c2378318882b116429142a5854a5032206c3f11dbd09c62ec863f049209c2205ca8f0b162aac2058a83081a1052216ca2d20a640f220ac3350829108e19b8478882b16bc1e48e570aa61d6c367828f0bea17c479e44139e960502206c1a11315102e0d7859115610fee4fd81af13fd0fae6bc8cf487ab04642cf91890c0d0bf600e801714421d4a15fc07514424042105c27f0f4a3b8a027c04f05520502027c04f122a139409f91a70b162442066d2470781013e48b804f12220f540664191a75632a40c840cda1d616a448a404f922e013c066814303321e2476791c1051d03363c486190c3a183c489818f0b06242c24e833c809f245c02780cd0552050447a827f0c22082c3a5890a841734a482140cd809e23d40668916809f245c105890d0aee050415f89090286138c0cc804f11c216cc33c903b01ea412c17e404f88c2182c75986fb0aee1eac2de808303520b344c993810b1a36c4657804e857f1eac1f582bf11c10fae105890d122a22042bb81410b5a1a6a105c7ab0c460aa40a084d904160afc47087270b5a245215fcca927562dc405c8083116a02242c680e7057e2c72105c9170f561604489860f0c321e1c77882a90282136431184af1212050c0cc820b11c2020c0d381a90cf6265c27c8dad051d0f5e29882cb034236020ffc1ff262604ea060c67d0181096e12d9250841f04040a8c1a1052a083c0a886cc867b24c4006858b06790f560d0813e867b24cc6fe800d0b020aa4497892b0c1e1d2c19e89290b5a16ac4728211124d072e2d784e3098503ee252849f0145) (ReplayFast.packedGroup 6 0x22c7ed808308b21834319814e81173f6c094812101061164306903101b640f4677863306a204741158b9302fd01062dc80830082022c530822501a6084480d903c8117020c11581bf024211643068771023a2e4c04582132271022e04180411a7e049c116808b01e63f0c1858062837f04a40938592835718344ad8cee808316e4020414f829e12120c5c7c70a0e0e443494041810628340098041227104a608c811d03163d1c093812883170484677853d0b7a020c0c58fdb2082155c242418b824233bc29d81270106046408e818b09e613dc0d58a6b1aea02fa0d5c5bd001e02940588a1704561dfc22785590c91062e041867a824f062c2de81270242020c6778559045616520c5d28f03e6049c090808308b2183431984f7090233bc18f817f0ee21624515887882ff150c584814f80261eba093c121010611647fe9319207a18cc9478cef15d6062c242410f8786108408741218242049c088801682970a1c04181910ad609dc4d541299efa0b32093c12105120a1c04184590c1a444c81e8483018a18cc242412182420a1c144812700ea008c1ae846d068a020c329808e824f020c090828720d21ef2090c2870106012c0e1410f850e0a24011837b056e14fa074c8b50459036e1a1903c817f03cc03140bb867a05d45ba407f936205e44f4406390b223fa00bc0632756000c91f801700b7143c56d401780c6000c00b81910c16016c06d80d50176175c2aa917300fd02ee2ae802e80b7000c031801700b6020c33d859509f1016e0318017000615740a1832f0b6a182c05f85e30b161554963835d056a016c6d18a2d258224d405d405b8c16000c2aa92c700c6005c02d40bb88d202ea05fc063002e000c9d58ca90c163b2c2aa807fa58e016e1ae874c800701fc031805b14a600ec31f80170b16000c654855701d2010c01e8b1c80b7000c031860b05da189c1b2855702ce13e422c8fd4807714ec95f40038b1a005c031807f16e2160408380bf0b6a157c2c5800305da1c342b593ab0a760f040a181911952189c0288119023a3d1c002803b0bc633dc45a80d315a2250a01dc5c10bb218ec112805b01fa147c23789431f822b42001c70d0ad64eac2da855f0a760f04301858b02862dc42c081070c7e046415d85c10bb2047410b80fd10f606ec01d8fc1085a000a083c1cf210e1c3205fc0bf0bae18fa05fc01700fe163405f819101b6036408c811d1e8e175c305863d091e181c1ee855719a60c6205fc60b0c0a180c2eb8fd50c7d01fe2c0858d27560dfc29d860b08c6124c7ea864080c7005c0c885810b6a32a45b893ab0b1a2d4c031834d06fe415c01080150a760fd42af80890355018e2c5801716e232a45a981910b02018c044810f020e01fc090805113ae25fc4f789a10a6a05fa03fc10716e2005c0c8806301a60224654858b16a62564087813b0b1a0bb485486fb1b460c2c2cc826107ca042c64a901f017e157403f41079952005c2c0858b0322018c0698b710b6a2d4c2f1810f0b8202242c68039020e048417690a90df6368c1858261192a407c2ae93530c95048630580170322018c043862706ca10341f38121065a4b32090cb71002e16042da8ca916a6064403180d30bc6182c2c58627081a04841b284f115ea16340448959021e04ec0438039057618ec08e84951572114486c8199024e04a408c8c948253422c51181290f3e2d82094c5ad1eae0a045004127855e11ba090d0870e1a49e2083c10701f9043e9d581191d8a140c22e83c6820f0144083810f14a205d408c88f2821f2dc46548b53027606740878141092e04047a2832f0375043e1028be1064605d40bc8bd512ce24b45a4410794822bb41028bc48177278457789d680c702ec00b8b7119522d4c9d5860b00c64fa445a85d9260618fc141863d04c20fd41ab855d0aaa250441b8197055a1382031c01716e232a45a981912756182c031855512824c0482680dd02320eca07ec23100a103b645a802e8177005c5b88ca916a616d49d580bb06060fd403188b5226902ee305801716e232a45a983c9032202ec9d5835706a615544a092c7260241340878efd1a821f0c201842f0e3a3cdc9988fb51b09018e2da8b710c160c0c1fe83f50c6e432489a88a90451005e00b880900ea4eac03182ed22e6175c2ec81e90615018e00b88751012163403180ed24aa20fc44986c681db2024076884d02f2226a076c0171012018c2c0887501da212442b829b104903b6404801700c6160443a85b50b1a03b40bc814081db01d400c83230146223c3e688650c1e2a4c25182f70fda0664032c0832271018e2c58875114e210c1918896802f202405293ab0b1a113c00b858b0b02018c076885d116605ec08c87ba80c72dc400c8581039e162c03d9173105e17640ea81431166229c462888510de1f6c1d8842b07fd005e2c5876d0106374c12c80a5001e163403280750b6a006489c882f2756113c00d80170aae16042ae85d91d7618fc16f8649054e098c4378845226e33bc03140ed873220c40a181991ec2183c0f740d181a20eb2074c60b258e4b340118607030a0aec24790a8818706bc58940b5984a18e2059c65b02ea01f202cc0590b163a9c161813f016a3bb405990ff017e03a42c280ed13a6261c4e88ee30d961b143ab80c312e616c42e840c3a1fe3a9c776898713a2)))) (q (q (q (ReplayFast.packedGroup 6 0x183c8bc800b01220be40198297000e026c037807300da01c469d8dcb1b7a027c761932b0392371c6e48dcd06d21a72000d1791eca010c005809105f200cc30c860f0cba0a5c00481f10a820004761917f0afd00060fb80070002026c03780730f7236ec6e082130392374434b81d703490026005809105f200cc30c860f0cba025c04e8099013601bc03980b705e609142e98645021e36ec6e88dc103ae00242498ddc8087002c30c860f0cba010c03581871eca4bd478d937b042a02dc8bc87b9021f3b0c8c2857e80d7002c30c860f0cba01bc039806d00e224648bc8c391a76372c10f8eff078d010e005809105f200cc30c860f0cba0b6478d91790c5e002c04882f900661864307865d00d601bc039806d00e234ec6e5804307ce043c1e240618016024417c80330aee3fbc28687e10292018478e8126812305840058173001604a404886ab02a905860948161001505ce0d781291032184430c800a82c316040aad1950cb904a604881290f0e1b740a787670dba4124090414f8d6220d20a2cd4301e504a63c38129029e085c0a2414f8f0e1b7435841458fbe0aa40a08725107904a636e8ef102521ac43ef880124661f02094c60b0ece1b74037807300e2302c09486010a5e2b8409085a30b4a16ac2e0863f0c7a0b7c26282d70fea372c1f3882882531b743588ef10d0a002c037806d1002475c40e819905ce20b2090c6b1107903268849055209102460378071012204a40cc80c910a606843e240c980161d2c423827b0241024684188228017002c04880c902530aa442740c980160244064812182ea1eb2064c00b01221f140058091029e201409087e3030201b403892330d961ad40bf400b8016048415481790fe5002e005817905521f3a005c19d04be002c037806d00e2081c35986b71d9e1a240bc881d02520a5440a880d01ea412c0a2400b8302162c00581a3033a1f42005c1810362161409081ad030201cc03680710cba002c6a58d53212235247488d590ace35442c89056801704840d6814f012201cc038865502c2002c6f3909102e637843d480c90fdd002e0908655001605520b0c591030105563889057031600320a7d28f030104a613f806d00e2097c0ce81608243021415481210122053c09480a302ea1ec2094c1291132212c0bd87b2829f060494782a9024202440a780a302f2211a0a7c06f00da207409486870dce2042094c06f00e604a2090c1210122208c0bc857702820486090922f029d0486090806f00da15dc0df80a2824305e4257809100de01b409084e50d621b8c344881d02aa48bc42341bf957e1ac20d8c58b0303024442d82a902f222c20a2c4f326b22b248ae87d71d36149c0a287b88193034c064417f8f26162c429412780de01c41578dc481230aa4039806f012201644528127112a04a644687430d1601b440e41278252024402c88a509b201bc0398071024e12fc27d851d010a19048bc81b51b9d049e02c87430dca049a0a7ce8f0d6104a602c88b0824f1ac4420409180de01b4093805910821ac437086e30d6a1c5434484e5103a0554048889501ea34d4094860d09de3afc3fe4129865e01cc03680710f2622e41d083531105049e037806d1162049c3f9823f12fa205443984eb0faa1f943da4127824e01bc03890830281049e0ce87ce8243212c2bb884e82233be45ee41058c1a3254643410389e21d02074c2f104ea16e42b440c58b6e3d32042c04101061164306804b00b202143198ae104e2162c055c863044902160418d17011619ec190404b8082012c01980850221012e074808308b21834082804b002602ac4c2404b8082040c0258075020a022c04184590c1a0afc5108121207a2b0412a814f018a0c94383412180ea1834961804522f5040e22c860d15c1012e082808b008211643068a611d66040c81e90ff00961edc2ac8cef022a0a2a082c5bf024d040e08284590c1a3acc0d880c58c1a116402081031d660a2c7e940858116010404184590c1a345c5708127010a29847598129020a040c06280ff024104a6306903d00961edc2ac859f19dd02160418d17024e02141398b7b13fa40f2093c08b0082116430686330b7a4dfc3db8482810b020c68b8075008211643068b59044a021475989ab022a0486306802305162dda074c041059235d4987806281a3020c2dc93ab01d102ae27b8ede811702ac068808b008204461648d7481b73ddc11640ab81063bd404580ab069e3c0406880db0116018a06dc041035d03460458041017f016416240ab8b1a40f4055808b0f0102ae045804101560b140458fdb022202fc055c27501063ff43198fdb207a0104045822d049a029c113408b9fb6020c22c860d01163ff481e84b50c66040c05580db0e7603441cb8991018a053a068c63301060dd401d846d045a087406886c081b709d422c86811fb64dd40458ffd0c660104041841b0242036c1bc903d096a02ac0198591058e014456889cb01962a52090c39f01b71784045903d075a017c37f40aba4de3a7c1e183ad01561bfa045cfdb01b6022c22c86810106183484485b91205036e1a1834f0106036c12b8c0681b7022c22c86811fb6020c31989030c6644e40fa80a91465022e1a784590d0218347e640418082022c02580472079022e22c860d02523f34020c1190082022c22c81810082) (ReplayFast.packedGroup 6 0x441a9858b0aaa0d3c2c088e305ce12041a4847f180a263c1ac8095077e09e46d187f701b9004628182a9029e00442e692f7002e03fc1df80a70b1a00ec81e84590552005c2e685c10b0216d4305858b0bae02ec2af870d028614ec1cb80fd06fe414c31440bb808e48da01dcb531d890046008917301fe162c154814f0b02041c2da860b27563a341df863d08b23b2c207858d04c21dd42f18a71032600ec91b855f028614f42ab8397059202ec6698b2d138d00468b980ff0026004400a863d072e3fa20aac28b19dd053e1778b6e828b4d0451f41119fb60b8207bc4a3014501ce154861d0c32183c2f585e90bca179c0a282ed215245cc35580170df613ec2e0814f001a01cc07b84a70232186430785eb0c3a18540e2896312ba01043ce88f081ef04445eb85a91e0a1e745cc8a4d01ee11243bd414f9952051435589bb0c32183c30e84a3095222ac4b893be828b187430c860f002e051409d814f01461274006858717ae2f748d389e4829f04ec00b861d0c32183c30a8499094600342c3934913a6469c5e041458082005c22c814f05ba05120a7c60d1d664a8476c84868293052459782a902f2028a0a4c1f7178a16b4576848b02921b7c3708ecf0eca053c1768aa12466275a0a7c63f1df21704954805082930a0497e939305be40d43f440018002090a094c00102ad043e0008f8881430cec0d085af033617d42fb855123020ed204ec10105ca0a4a02ac545013a06b42c2922100aa277404e805512ea16c482f875b0d9e3d2c4cc405580aa016404e80af1e224be404880a10bb6177c23980d70c85028602a809d00b24be404880a107020d341bf8021002a26743f38de306d63372050c05500b2027404885450bb2177c2f081ad015e4be4788863d08e6035c2498a8c80e302849b64055821e14c402c809d244201542d8905f0eb61b3c038927f04fe0a5453a898902a60832038c0711d4e0b0404883810b0a0274910810f00aa16c482f875b0d9e0a3c13e81271e9615140d6805905522b14094825f14fe078a094c8d5094a2762038c09d2442043c02a85b120be1d6c36782951e9615140d680591bea3a9c1608ac504be03e446a405580e202740948975244215140d6809107023a9c16088eb00aa108c66e842d146d04a60488ea7058223ac25282a9148501c604e8975244215140d6810f0a6202442c288cd13ee12c43098071037a1d742b6838d1bc5049e30482a4821f161402c809d0122151459a8a45034606b44ee81e304be014c6fa80a1151103960b787dc813b151404e812704ea20bc07285cd0b9e043c1788f7c824f021404e83310276024409383370252083c4ec412981220cdc0bc820f1351049e09d8baf234e2732090c10f116a16e430480a90b9e11cc31f824f010644cc114410f916a16e45a980b911f2178c04481ed03d200f420e409d85520272064c16b27050276042809c815b0aa404ec08309f24f3a048c091013a00342c88bd517a227843359223234d027e3ab91b713c102762c68b0d16d902662d682810531024630a809100e602642c08b690c1e027418891950f0a1b4410b8a8104fe06f4430829e813b01cc2c08b690c1e185450e861906221e1c0ce8ef11e962b4a04cc0910b1a01ce154800d00e606bc10b9385061225d48d38a4680e72f1c3a58bab1fb603cc0cc878f17222f3c94280728123024404c800d15a62d340a182a903322d94271889d0b562daa04cc099013a1634578409d82da3d2c3678791013a073430c409d81320a040199177094e163408c894e813308e41834091813a00347ed809f15e2161c579860f0132024204fc281015a027c4e6858703420dcc5d640b7813e28da056cbab013f1d2c0808d6a813b163415486d4813706b407940918c321e1c7788f4b01222b9204cc1a11331025e3c89194812304043a58295039a3cca039c5ab156501c60de84b103421332037cd5f06e207f46f5406d856215f2035c0db14b901860d08be4809f2f5c4f181bd1555012e75382af2069010e20c8b9c80130184025896711e6281c021893f12ce188400481828087010c492806109ee18343a088f312ce1eec027806b12c212240dc910880d7117428183bf27560f1c2228ec480c3259c03088f30b5a24d4154813b0c4218ac3678ae880c3018449a82a90276252c4b386210086249416d85bf00d6066414a86cd0d9e1cbc31585a912c2182c2c68639192a13c477d895280d724d4154813b12ce188403589610b5218ac36782e9052901ae021892505b60184085893505520d942c6881b0f16160419e8c9505420fbc1f883bd2122165c1b58cc480c3259c49f85ab126a0aa409d894b052224fc4a5833b066625842c6893280870aa417c80628017189414093150bf23a4c36285491e9500260ce88de80030184000804300d621fc005809105f200cc9c288ad0ff202b4004406b80860004005816d0191010e000804320921da43aa90ab065e444c030807300e204ec46040438016000403093850ff222b4035861d00861e1a035c00b01220be401984990011010e36e81208013010444840018002002c04882f90066001e1548016800300043c386dd029d0006005809105f200cc30c861d0c1e197403080010c2a430c08c82510c36464a000c00b01220be4019806f00e20004003917905623712003c00b0c32)) (q (ReplayFast.packedGroup 6 0x30e04d8059177d02de04d8bbf251e028c0ba8944814302dc06180a100b21514006833701362f847dd89ef00c20ca2050c0c30136164449089ef01422e9c1dc8bd506462c1a061c0b7013601645e240b7813602dc5e280c3251e02dc05181751291030e05b8a9f01362f144ea80f10b0a2f0205bc13b0a8a030c05b81010b22003419b815101d2125c4f340e9866e2d5466c91968187026c68840b78136344405b928f1ec502de2a2813b0b22003419b815113ce26bc0bd928f11b9026e04d82a9016e013a04dc0110552026a05bc0b70e96050205bc07309fe1e1a00bc2a9002e013a04dc0a3012305e404a4087a7560532037c49d01ed013e0088032807714c429a8be48047357c0378acd1ac900460088103009d00460278007002203fc01193ab0bae0382011c04f0b1a013c00880ff0186026c30593ab01da3b1411b85bb0c2a008c1fa83f3077e03842ec8091010e209c164803b01d223dc0cc827f22520a0453240918136013c30593ab01da00442dd802307e60fd407f80c31d8a08dc30a8581077e03842ec8087104e0b2407480910c2e1e1c778803b237223da01dc11510f5008e027801101fe030c04d860b275603b4762823715ea25642dd832f068e0d5c07485811696038404885550aba170430b87870f1a3bc43948761004609f405b803b2115008e3058607032e119401140b7a476051405b913b13ea392c12e403b807616b42f689d481d32bd430a925523a6241c2d68f6e818713d4221850908690246308860f24b2051c54340118552013c04d80110b02001c2c68af50f1e2b64187823c80230044027c161013603a41c080910c46013c03982170f0e3bc402f84d90e9e1d2c0888dd6809f013c0b0814301d206bc7448121035e18540618b150c2e1e1c778919c809f03a402781218116044608880e8809f058404d80e907020244311813b009e01cc10b87871de2017c3a7874b1bad017e32d8412809f013c079809b02c2053c0a180e903a606bc07f83810122188c9d583bf01c209e46be805f0b8202240b5864b02421cf20b5c13b0c2a4d240b584991bae2b620b5ca4b17b2050410289e2809f026c0b0814f028603a40e980ff035e3a240cc8f1b035a3e648af83bf0896419481984f91efa4c9c31d816b04da329c0278c2082d73b1c17541618cd603a20a1c58701d1024e8fe809281d3333c0a181611df203fc2e48aa701e60b8478d82db0b7209d48198cbb01d105860a18ccf01fe172448c80e082871aac66740ed8c9a0f1a062c0c501e5038631f840f260d026e287809b02c242a40d780ed0aee050c09b9151027603cc0cc8763156a08ec54d80e10bdd050e04d8161215206bc07685770c820b7c079920d028606643b180e115690586278874109a217f41ce84cf0c824c1c7689064828725bc31586e51ede4c74534409b81da0ee404d41219bb241446eb40ed8c161bec141850f15b60ee40a190bb0b3e4c02017d1d71e96298a001c103005e157415480ed000600ca076c2a9020616042c5802f0242459c16380ed000904862ae800281db048403f406584ee4ef2017c0650b7a182c04193ab019200bc1158089226611ca017c5bd010608ac9d5802f01da176474641578a2619020a6c63f0312178a032c0070b16040c16380648243014417a81bd02f229ea032c5bd055216042c6814d00ca04849ef8039005d05361db81d322de4bc2090c58d0552050c2c5858100ca001417a8121000a01440de814d15162a5421584568243050c154858b020601fa032c58d0b0226440e888f70a76162c08182c700ca00e4154814302c2055c00280510b7a04842f1821b16f64e040b581bd15162c2c661416b863223f466141218b1a16044c881d111ee14ec2c58103058e019401c82a9028605840ab812082c300e42f08cd300fd055e2ec914b087d048647b82a900ca18042de860b0bc6086c5bd8639090e13e2032c5bd13220192047c013011e036a083c0390f15040e09090350242182c0818267105e001c177858d020e162c40d8d75059206a40d3855707a9048641783bf010a0aa4305932704ea0b6c2de84f920ca022406d8fc31ef9041e7e18f1b04d103f63118fe2812b269c04a8b290b1603f40198b2e81fb0aa44d38095002e2ca204ac1a1012a29cc07e8b2b01e2269a04ac10705520254212410780e61e1c7788f4b158503f62c08b29020e2b0c2c28b2f00e61e1c77880fd1e95041e2c08b29035e161459740fd8342269a078c5310c2612c4369875d01bb3b748498f5c81774eac3048083167a048204ac175014500ee4b5818d12e5007e2da8011003e189c9c0401f80220aa400b8033031e162c91e922b2486007c41087ff01de1f6a00fc5b5003e00ec1a481708077116415480170b02163400f858b275600441bf803b0a46202c38684810c4e0d9201dc18f00220aa400b82c7207a4294142401f88b2182c7599021017606cc81e401188b200ec0088555069e16042c588e305ce0d341a98359012a0aa4305801f002e4eac281917920624ce44c780c91d96209c09886731a8232c46a3838d0631007e008834f0b0200ec1a682a9002e007a01dc011069e0d4c30580f10b6a00441a9858b0aaa0d3c2c088e305ce182c240834908fe30141ac80952462053c028834d0076175c1d391730e1e18fc17f814d000a13045968d768077) (ReplayFast.packedGroup 6 0x18c431682250032044409b860b0c12183404d803080db18bc30585fd1f320dbc77e4063882228a202bc049193e4fc47ba8c808033018c0168057089603242c381d10032269421c4063803a18c4316802d0b0e4244057822500ae111c08c82b1190e01e406b4057805a0074318862d0bc6161c33b8b4b2122089402b82b11885015e30586090c1a0302026c2c718f901262498000805b00042498057005a0034024838d072a01342208c9c80af00b40068049071a0004136860d0c1232542498c2d025e3202024c02d0092033c1368beb025e2fca024c02d001a007431685e317fa0e241c78bf902ca2fda016cbff0002124c006860b0c1a0124016404d801a182c306802d86b600b2024cc9f0c161834316862f0d7a00341c58ca50bae000420c80e102123902000c5fd00021252016c43b07260e3464840018c5e149c07b806300da041408785d70092043420b80010c1618243484001801a1824306837f0ac215e40008393192a09b40978c288003031c0268609192e3184656802d0002323415782c9058e048c17c8056821f0414031801d0c1618c4306835b07da0c6c2ce91fd012607ac037836281ef0414006806d00c610a400e860b0c62183463b838d01ee31c41ad831b1a663d44220809300dd0436655801d18f20414006806d00c6182c3068393071a3264650835b07da105c69993370792110460d8c5102220432082c5fd092a0e7c031404980c601241cf811c80930034036862f0c1618243068c870a4e0e4c1c6810518fe32040248134821b03ec08d406d80c601b45ff80cf803a2fc431886090c1a18b41368beb01c649f48398be9045a2fb41018c11064e111c006406d97e604bc9f7406380da018c5ff406d80c6007431685e30bfa31d40678ca5021a0074304800d023a0e6c63b8cab190e325c20282c900da00b41578c61021e323208ec5fd092904560ed8128821f058c11a81db021d044e00e8c5903b631b2067c063194a007408c8c7500c6044c72080cf162d044e00e862d0bc6018c2fe810d8722325c0b28494819f32ac2028123025e390c61984331f0e438a04bc5750b25018e00e809700c631d40678bf0812f025c1368c30812f038c306810d2582025a086c12f1909025e00e862f0c1618c4304860d0c5a41cc93e8c85189a4a7c11682cd032a2b3a031c62f0a4a18340318c01022a09b45f5810b003a04bc58b406380c6025c28d81130e3a1c7c331868f021a048c0ae817c821b0e54006801d0c1a17f424a811d18d608649d980e320e600b40868c42823b00743188609059a0b24157830a812f00741ca862d0bc6182430685fd18f2025c6448495059209b40368297023a30d463190730626314204bc395001a161c04b8c890246007463c862d025e0af461a8b4b0052015c63140978c12322408c82c680c7007430482f900c631e464482c7055e0bec647406385f218bc29286090c1a146c05181130e3a198c08a8395001a161c03183950c1a028c09d860b0c1201749b793b121c60a540a886cf17b6025c9a441158c1a146c0518bf327d604bc0808bea8227146c202860b0c1a10cc2188381072a0e3c1e4932c80c7048c2508062822304440898bed03b630f2089c1dd1a79044600e8bf11882076462940af803a182c318862d030a02ba086c1dd264903de00e8bf1072631ba037c00d0c1a01bc9d440f584da308a05ec0bd18f5030e5fb8bf917da19645f740bd803a31bc6388c410cb2314a03ec01d018e02f4606403780fa2fdc01b8bec815f26ac0d6407d805a00ac623401d80fa00742fd80f501ee02bc061807d023e046400e862f0c161824306837d06f2124c00682750a4e06b42f08ecb192a313c3e987bf0fb20dac63040f78186046400e862f0c12183407b837909264d9c2938c9517fd03de03e801d0bf603d62ec857e80fb030c057860b056201f42648c4280fb030c158807d024602bc305860901ea09d40828acf05a20b8207ac587003901f606181b7015e09643058609023201f4004813f0d4201ca03ec27500f9035e3058609035a056a061c0f5015f030c52a85ff0c1202bc1248247057502be08980af25f24fa408c860b035a182407b40798c161834589938511d9007603c80d7003a044c317860b0c1218342f08ea30bb2164c0d683a30dfe08640988f31059a4a7c1708051159e24d46c840ed959e307a03cc0ed00f21824089860b035a03de40993eb059a01f40958c8680f3044c305860904f206b400883bf159e01e44808c3e81db03b408c80f581fe09e41df40ed8232030e08980c28093012476040c38c16182430681ad058e310c060c09b159d007612381d3039e004c00e82b10c1a086408c810c801b2c3415480ed001a030409d8121018601045af40c3801a030409d80ed018601cc3c38ef116b6045482180f501ee0a52061c00d018203b401982f90222184430c87871de2030a090c76307b24862061c13b16b63b9482140c18186003400380ed001a37f401982f9022218447b0861914321e1c77880c124660c42060cb8d23ae3b8c50d819901ea030208ac4e5143d04460088a6e81ef067418840ed85522dd427280c3144e0c640ce8add113a16b45c040e985ba350a061c003001902de154809b177e030c04a80b7153604ec4e8888b0b0a03245dd81bd03be28ec05d8b87177a16ac31082a30f2d))) (q (q (ReplayFast.packedGroup 6 0x13e00880070b1d005e01c8ea500d5004600b804f0136004402f84f30a1a01cc0798081035901ce98485770b6e010c220888712760b74044847280bf005c03b804f00e61e1c778809b010a017a03bc09b010a01da03cca8502ae02e203bc04f00e61e2404d8077003a03f400f809b002203a4517407781360044277895100ee03ca038c4f90051012e2df8d5c8033162c15480fb00b2161400c804b00f2292c59d895503be4a3c555404b80320aa4051813b0119006602c8497012a162c05b85850552027407d813b035a012c9478019147a03c44fa40198b62097c401869f0dd600645078070809701642c580b70b0a0b144748947009645c42d8801d0eaa03f204ec65b092e068405b407da2c602140418257017602b203cc58b17ad01de16e804280cb1a9c97f805a806f00dc551930f0aee00740328b0280df0b4401b8aa280cb0c8c5df403797ca2c0c01b801d09be01bc45d83bf050204f403b850916fa295c16d8085007e16e45df891d09f202740cc806480ef0a0401b801d0c4242a431e87dd0c822adc2e0805105be184c29a931d103e1b7c52b876b010a114c5df403791760efc05393ab08c2143c37d87dd006d01be45d83bf014e4eac2c3806f003a118428786fb006f00dc9e98001210101be45d83bf0b0e014429a866b095e01dc03784fb0c7a190458185c105be0a0413781e5123e021401f906509f101de1df82790152169c8dd858f05b6419404480db03e901be29a866b17b6136425788bb27561884037872716321cac3af80e11fb627ac2e08bbf1eba499c55b811912c101be2578be50076489c7f3806f010a247a037ca25177d00b62df84f5005901b6036806f00ee07e4700838d1c0901de71c838d13e501be0368393070e27cc0fc8e0880db01bc03681f919e20e14676406f99aa07e4675406d99ae0e1466e406983760eb40064063866a0cfa000c0010c99017600087b680af0004055405580020c92026c0010ba90126000899e808f00040b3404380023b7a01fc001264d00f60008fd4806f000468f403580024002019c001056500c600092c2805b000475f402b80020882014c0010c71004e00980150a85009600082ab0c0d0076154801d004a162c0148179178d00a602a8024803b0074012858b00aa2cca012c01d004a2cc459c801d0e9602540198b3700e61e1c3928041142500960bc8bcd002e007401980730f0a1e1c5e581cd178e16a4745853302820cbc0ff401d80b2004401282170039009600e8af7004a001c5e84025804a014452485b103463d2c04f86ca804b29241548af7244616041fb8bd0803b004400e805915522f444f093cb17a900760088103003e007402c8bb10202040c52488a70b022f540288af70a6a4eac07085c11559007602c82a92446040c5248aa90496490c07789e08033067c97d4001800200640188029000200ac390802d03d618c40008019003a18b401c802d045a00943058609159e03140374029800200a464280d90ef20002014c00d004a0e241c78c81005231fa018c01d0c5a2a92012c001005603641d5800100d200e4643802502a63062015c019003a18b42f14019800218b431880190056182c0d6803d2026007479880da805700c4136802b0032000400e860b0c6218243168c4f159e3cc41164025804a0002018c02b003200040988001003a182c31886090c1a18b47e0810b045a03b2016d3c5000100ae306809a804b04cc6194019804a0064000860d00560864071934a805700041d48c7f190e0eac642862f0c6218343168521014611c409680b48033175c642802b19020064643402b990a0034015838318fd00ae000862f0c161834316803f06b60d8418e803907f100a6000860b0c1a4e82012c5d7242d00660008165074631fc1c7800c80030004012802d003a182431680290bc6112c00c82af1e0e0b1a00cc01d17e631ac016802500320e0402b8c8b00c60012014c0010c76009601280190bfe182401482bb009900a600e802518da006462c823317ea031c089802d0702182c30682f904d61afc3319387200a01740148c45024611f461340258c62007418580010a1e18fc2eb802b005a009400c8049070200742ff860905764fb41638c75190a31ac61d80051902320c200823502be0452015c3af0002007431685e3084e170400c860b0c621824306809b078e11b48bf8111044a27ac4f78acf09d90096000932f004a00b403c8049075900960168079004a00dc00c8111006a000403b804907020074225843d0086175c117802b21ee07dc87480bc805700640888049005a0e0400e807d005612dc6388c490182304a012c02d006200d400c8381003a182c3188f73035a10740fb8025008e01b435693f280f300b401883a50c5e182c306862d015e0064088832f00620794016801d0c1a18b41d285e30b82026c03c402b803204440168381003a31cc62e8c4b182a08cc01580c1840643a201ac03100320794016801d0c5e182c306862d006a0cbc1d285e30b82026c03c8111015f11b47b983f918cd01e6305860913de1e0c4f54035805a1824024801917f60e04317860d0c5a2fdc01a81110186300c2eb83f317fa026c1e589ca806b01245fc801d17e2182c3188f73035a2fa420e81f71c9a0f44023866f17d61bdc01a8bfe80db007407a8c76806300040b4806d003a) (ReplayFast.packedGroup 6 0x162c0d68017055204ec007847b168a0fac31f8479036a01b44b9897b12f225ac4bb84530ac6159424b800a805b00141678ea6803f0064002858b001e164430f82c50a16007c167903c8047015496e401f85fa01747e4801302a9006e138801980b20012000c3b900b6000406640178032192a002c00f119a006c001800f00a2006c00b82c7000a004401681bd013a3474062401b801e014402f85350036007c008810f01e63604011401b801e014429a82a90276006c040809900e5006e00780510036027c04681bd0c2604140179245041500be05a83230a1e007200dc00f00a214d400d85b7033a00bc06d809d1526081410480c30b82096406f402f801e014430992330d961b143b086d101b9006e0078051003601dc05480d7005e032c1638017019e48cc36286d10d5e0b7c02f8e37040900be00788cc8037006c00182a9001e014401780bd015602bc30986a8805f006c001801f0b1a00cc006805f08ea00bc00e4033822602d2017c01b0006019200dc0110036043c0d0802d802e0aa403f401b802216bc007805123e2004401682cb003500b600885af001e0144298854d0eae0aa405e808109c645d2011c0231e960202011d3cb00373d2c04e400f855217243ee8ef90046003c2c0801b05da161c006802d0b0a03c400881ad021e0a0c030801d01da49cc29991090ea21d643ad86e90e2e1b3c01783350762079c0318df107b607ec086830d07f500b600d8585002d006e01185c9001e160400d85b90b0a00b42f187dd0552161c96580d5014a00440728061234a0664068402d8552038a00dc0230552006c1cc858501de00448d280608037161c0168585035a003c0878deb0b9237fc00880231df21f742b082a90036014c01c8d4f006637ec0308407021a171c88487730eb61a8c0f08d4d0072353c0ac8db901d6044443b83cd1bf100ce4ef8fa480371614087802301e206b40078ef90fba172400680110036334c2b98579091e00ca016c5851df20abc163401b80ee0f3c040400f8b0e172414193ab001e16042c2801100460aa40768ef9003a188c006825905be039445a8ecb01e2043c75c83350059003e00680230552003c00d807b014a02c42278809003a16142c080d900be0384008835f085639b2011cef90046092401b85b701ca1f741548585007e09dc041894d02761604037825716a602e420f83f511ce017a01fcef90046092401b85c9007e0c0497c904f050607a201fc585055216dc4a6813b0b0201bc08791a500bd008e01b85b71df203942e482a90bc610dc22285850b0241c4008805f0c4216a42998023129a08a409d810f2341008e2db85c90b0a160400880e50bc6017c29986210b0e0aa431b802316a6036435e87f1016e080434c801d015a136416a40238b6e17242c280e50bc610dc77c844520e2017c2c08011006e161c1778b71058e00fc25c8023044601cc68e809e807f16dc2e4858516e23be417782c704a603942f18437088a41c42c08037010606b40118cd300e500de2db8ef901ca172403a85810b0a00443f5803701ce178c5a983ef07c200ac1778253049e0b1c02f854710be1e740418072806f01d477c87dd0492034c28b402d9d32031a014c5450c4604ec39381770e560cdc051801125160242013cd1d016d008622f8048802f005c0168f7d0206009c2dc827500420f4c2f14021802e0b6c13a85b9089a2d640478fc2802f009c042810300220b6c13a85b9002e03ec01484f90042178c2e0846100be144402b4021802e021416d85b9005213e42eb8282802f16e416d8021004e005c0818275006e00fc3c5802909e200743118199010a04ec00891a300bd00fe1f7803e8043021401382db04ea040c2dc8093004200544d586a50fae172c2f1401785b6040c2dc8017020d00de2f1809700d1009e02f80372066112c4178026806f09d47be8e45265209d472282db020600442e085b909761b2c15e8037261a4c7c04e40378116040c00880370b5e04e40608103002201ac1eb858700a100de0818011006e068404581150eb61b3c7a5809a822b040c00880370342442402f403780d63f6c03b4011802200da037c01100dd00ee008803a822700440a440098022002203fc01100fd04460088c1680a30044028410f80222b3a086c01125b1042e008891a820b004447d41018022297a07ec011149d03ee008885081ef00444c140f58022486a079c0110b1d03c6008864681df00449b840ed802248aa074c0112445038e008921081c3004444240db8022208206cc0111165035e0088a94819f004451a40c780222c8a062c0111579030e0088a7a8183004455040bd802227a205bc0110fb502d60088a40815f004452840ad80221ffa055c011156102a60088ae2813f0044505409d802229b204dc01115d902560088842811b00444ff40818022268203bc011139501ce008897e80d700444eb405f80222c1c008806b157a017c5f0806100e62d2408185810b1a007c028800d178a2484309849713de1a540de801d1a16082a035c00700c30044035801113de018401b80731692231428c80a100ee2c1c7a586cb0d8a1d5c36d91b700a21aac3ee8ef90b922af416f9357026e04f400e84ef08b60ddc26980e1000249a203bc0110b1e14b48dd4073802205e4035cbe100bf0044583930f002215dc00e83231789)) (q (ReplayFast.packedGroup 4 0x175c00b85928017000c0078007002a016c00e800d055213e422c80270c7e17042eb800b0026009430f401380be00443d1801e8017180c00981ab0015009e00a805b055213e408c800f000e009c30183df035640f2014c651003d009e22c803c80370144008803b009e00a200bc003000e0aa494781ad076602cc3214015802a40d42878283098e0cac0234015801e415c03d93ab000e1c4c1e3810907c60054005c593251e019c03440038002000c00782a9004e18840158051002216a400d86a70016038c01784b5005a4ed4080833b039601aa005c0030022002c2788b710b72042400b814d014e02242e0929f0de225a2017c32f2769006e001802f055200ac008802701d246940cc80310bae17640258089003500c601780030056003c2c980030b7210f40058086805f0aa42dc8041010601c2016c0a90a0201da015c591000616e400782a90082020c65493cf04ae052c05d812722c613e2013c0030552008c04280a08047017c5ec8175251e257a00fc0cf161e02a200dc08304ae064200cc4ef08b6045c1b740178d4e2dc403c400b812a017c0138010800b043c8d24001800a02fc0028591001a007c00c8001003a162c0078ea7119a006c06482d3004601f401680ff0262002c1ad8dc300620d840228b1d0c4e178c1f4802a8017) (q (ReplayFast.packedGroup 3 0x4a3c00c8af50519004e154800f0006001c004800522e60b74021800d0016004c9478f0080270aa40018007001200148b982dd0086004409291a4802304ec491878e8017014402f801101ee038c01440098006001c00782a90b22014402f8011021e002431f9173234a0b7c07e80f504b6042a004c003000a013416e85910006001c008810f0bb2003c028804f20be1d6c3678da300110016001800709ae002c2c8805f000a0042004c29501f20022005c00b001e4eac1bf80070b2600d4753400b8c6e002c6a1801500b6007400680130c7e005c1578ea6802f45cc0018007001e0aa400d4013800e002c0078015001a) (ReplayFast.packedGroup 1 0x400780070012000c77685928007001400186270099000e004800d000a000c003800f055245cc31e82dd008628bc00580110026008c050872d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29409 : (runProg 6 (evenMask 217) (s29409,get4 s29409 0) p29409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4315 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1086,(R Z5223 u93 93),Z1086,Z1086⟩,⟨(R u7 Z1981 7),Z6018,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7539,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4540 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5446,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2180,(R Z6542 u28 28),Z2180,Z2180⟩,Z3447⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4807,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1634,(R (R Z5573 u93 93) u117 117),Z1634,Z1634⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6842 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3647⟩,⟨⟨(R u1 Z817 1),(R (R Z5088 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z5703 u117 117),Z1818,Z1818⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7059,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z5252,Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4635 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5471,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2258,Z6642,Z2258,Z2258⟩,Z3512⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4832,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u65 Z1695 65),(R Z5604 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u16 Z2472 16),Z6889,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3694⟩,⟨⟨(R u26 Z879 26),(R (R Z5113 u84 84) u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1851,Z5741,Z1851,Z1851⟩,⟨Z2743,(R Z7124 u108 108),Z2743,Z2743⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4415 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2070 120),Z6358,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7673,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4703,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1430,(R Z5510 u93 93),Z1430,Z1430⟩,⟨Z2320,Z6737,Z2320,Z2320⟩,Z3548⟩,⟨⟨Z625,Z4860,Z625,Z625⟩,⟨Z1735,Z5636,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨Z935,(R Z5136 u84 84),Z935,Z935⟩,⟨(R Z1920 u117 117),(R Z5779 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z7326,Z2825,Z2825⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4473,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1194,(R Z5419 u93 93),Z1194,Z1194⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6434 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3352,(R (R Z7755 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z396 1),(R Z4770 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1554,(R Z5536 u93 93),Z1554,Z1554⟩,⟨(R u62 Z2360 62),Z6810,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3594⟩,⟨⟨(R u7 Z720 7),Z4892,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5668 u117 117),Z1762,Z1762⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3789⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5170 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,(R Z5848 u117 117),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7495,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4324,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),(R (R Z5231 u93 93) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),Z6046,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7548 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,Z4564,Z289,Z289⟩,⟨(R u121 Z1277 121),(R Z5450 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z6558 u28 28),Z2187,Z2187⟩,Z3456⟩,⟨⟨(R Z488 u78 78),(R Z4815 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5587,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6856,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3661⟩,⟨⟨(R u65 Z845 65),(R Z5094 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5712,Z1823,Z1823⟩,⟨(R u116 Z2700 116),(R Z7064 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4379 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,Z5258,Z1126,Z1126⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨(R u62 Z3191 62),(R Z7608 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4655,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨Z2262,Z6686,Z2262,Z2262⟩,Z3521⟩,⟨⟨Z561,Z4839,Z561,Z561⟩,⟨(R u65 Z1703 65),Z5611,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6893,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3708⟩,⟨⟨Z909,(R Z5119 u84 84),Z909,Z909⟩,⟨(R u116 Z1860 116),Z5761,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2777 62),(R Z7141 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5290,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,Z6374,Z2074,Z2074⟩,⟨Z3319,Z7705,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R Z4753 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5515 u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2334,Z6766,Z2334,Z2334⟩,Z3566⟩,⟨⟨(R Z651 u93 93),(R Z4864 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,(R Z5648 u117 117),Z1746,Z1746⟩,⟨Z2579,Z6946,Z2579,Z2579⟩,Z3756⟩,⟨⟨Z943,(R (R Z5144 u84 84) u117 117),Z943,Z943⟩,⟨Z1924,Z5818,Z1924,Z1924⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7336,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4487,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5425 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7799 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),Z4774,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1584,(R Z5546 u93 93),Z1584,Z1584⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6819 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R Z5058 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z5682,Z1771,Z1771⟩,⟨(R Z2634 u52 52),(R Z6988 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨Z1044,(R Z5176 u84 84),Z1044,Z1044⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨(R u57 Z2940 57),(R Z7508 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,Z5237,Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R Z4575 u117 117),Z296,Z296⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5458,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6602,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3489⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4820 u93 93),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨(R u127 Z2441 127),Z6864,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3670⟩,⟨⟨(R u65 Z853 65),(R (R Z5098 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z5726,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7088,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5263,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),Z6150,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3206 126),(R Z7633 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4667,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1375 75),Z5492,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2300,Z6715,Z2300,Z2300⟩,Z3527⟩,⟨⟨(R u75 Z580 75),(R Z4845 u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1718,Z5625,Z1718,Z1718⟩,⟨(R u57 Z2509 57),(R Z6897 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5125 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,Z5766,Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z7158,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4444,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨Z3326,(R (R Z7737 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R Z4757 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1464,(R Z5522 u93 93),Z1464,Z1464⟩,⟨(R Z2345 u125 125),Z6795,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3572⟩,⟨⟨(R u14 Z661 14),(R Z4879 u117 117),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1753,Z5657,Z1753,Z1753⟩,⟨(R Z2585 u58 58),Z6952,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3775⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5151 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R u127 Z2868 127),Z7347,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),Z5432,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨Z3382,(R Z7814 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),Z4779,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1589 127),(R Z5560 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2382 126),(R Z6825 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5062 u84 84),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1790 u43 43),Z5688,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2642 116),(R Z6995 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3821⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5210,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨(R u57 Z2944 57),Z7516,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4347,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z6086 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4623,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,Z5466,Z1352,Z1352⟩,⟨Z2254,Z6618,Z2254,Z2254⟩,Z3501⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4826,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u1 Z1672 1),Z5598,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z6880 u108 108),Z2454,Z2454⟩,Z3689⟩,⟨⟨Z864,(R (R Z5107 u84 84) u93 93),Z864,Z864⟩,⟨Z1845,Z5733,Z1845,Z1845⟩,⟨Z2729,(R Z7097 u28 28),Z2729,Z2729⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4403 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2062 120),Z6246,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7660,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4687,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1384 75),(R Z5499 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2313,(R Z6721 u28 28),Z2313,Z2313⟩,Z3534⟩,⟨⟨(R u14 Z602 14),Z4852,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1728,Z5630,Z1728,Z1728⟩,⟨(R u121 Z2535 121),Z6919,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨Z922,(R Z5131 u84 84),Z922,Z922⟩,⟨Z1898,Z5772,Z1898,Z1898⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7310 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4031⟩⟩,⟨⟨⟨Z163,(R Z4456 u117 117),Z163,Z163⟩,⟨Z1182,(R Z5303 u117 117),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6414,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3337,(R (R Z7744 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R Z4762 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1472 u30 30),(R Z5527 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z6800,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3579⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4885 u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1758,Z5664,Z1758,Z1758⟩,⟨Z2596,Z6958,Z2596,Z2596⟩,Z3782⟩,⟨⟨Z973,(R Z5165 u84 84),Z973,Z973⟩,⟨Z1945,(R Z5839 u117 117),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7357 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4532,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5439 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2160 u58 58),Z6522,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3388⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4802,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1606,(R Z5566 u93 93),Z1606,Z1606⟩,⟨(R Z2396 u78 78),Z6833,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3641⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5067 u84 84),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u107 Z1799 107),(R Z5694 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2649 116),Z7026,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3830⟩,⟨⟨Z1077,Z5215,Z1077,Z1077⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7525 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4316 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R Z5224 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6026,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7541,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,Z4547,Z270,Z270⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5447,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2183 u108 108),(R Z6546 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3451⟩,⟨⟨Z470,Z4808,Z470,Z470⟩,⟨Z1637,(R Z5575 u93 93),Z1637,Z1637⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6843 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R Z5090 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5709,Z1819,Z1819⟩,⟨(R u116 Z2695 116),Z7061,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4371 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1123,Z5253,Z1123,Z1123⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4636 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5481,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2259,Z6654,Z2259,Z2259⟩,Z3515⟩,⟨⟨Z546,(R Z4834 u117 117),Z546,Z546⟩,⟨(R u65 Z1698 65),Z5606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),Z6890,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3696⟩,⟨⟨(R u26 Z882 26),(R Z5115 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u116 Z1854 116),(R Z5743 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2744,(R Z7129 u28 28),Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z6362 u28 28),Z2071,Z2071⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7675,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4704,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1439,(R Z5511 u93 93),Z1439,Z1439⟩,⟨Z2323,(R Z6738 u28 28),Z2323,Z2323⟩,Z3550⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4861,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1740,(R Z5639 u117 117),Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z6926,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3741⟩,⟨⟨Z938,(R Z5138 u84 84),Z938,Z938⟩,⟨(R Z1921 u117 117),Z5781,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2848 u56 56),Z7332,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4475,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1203,(R Z5420 u93 93),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6438,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3353,(R (R Z7759 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4771,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1564,(R Z5540 u93 93),Z1564,Z1564⟩,⟨(R u62 Z2362 62),Z6811,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3595⟩,⟨⟨(R u7 Z725 7),(R Z4894 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5670,Z1763,Z1763⟩,⟨Z2626,(R Z6978 u108 108),Z2626,Z2626⟩,Z3792⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5172 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1955,Z5855,Z1955,Z1955⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7497 u108 108),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1101 u30 30),(R Z5233 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),Z6050,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7552,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,Z4568,Z292,Z292⟩,⟨(R (R Z1282 u90 90) u93 93),Z5452,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2188 u108 108),(R Z6566 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3458⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4816 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5588,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u127 Z2435 127),Z6858,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3663⟩,⟨⟨(R u65 Z847 65),(R Z5095 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z5713 u117 117),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7082,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4380 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5260,Z1127,Z1127⟩,⟨Z2041,Z6139,Z2041,Z2041⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7614 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4656,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1370 75),Z5488,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2264 u43 43),(R Z6690 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3522⟩,⟨⟨(R u16 Z564 16),Z4842,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1704 65),Z5612,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6894,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3710⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5120 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1863 116),Z5762,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u62 Z2780 62),Z7146,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2075 120),Z6378,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3322,(R Z7708 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4754 u84 84) u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1445 u84 84),(R Z5516 u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2336,Z6767,Z2336,Z2336⟩,Z3568⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4866,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R (R Z2581 u52 52) u58 58),Z6947,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3757⟩,⟨⟨Z956,(R Z5146 u84 84),Z956,Z956⟩,⟨Z1925,(R Z5819 u117 117),Z1925,Z1925⟩,⟨(R u120 Z2858 120),Z7337,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z194,Z4488,Z194,Z194⟩,⟨(R Z1207 u56 56),(R (R Z5427 u93 93) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,(R Z6494 u28 28),Z2136,Z2136⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4776,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1585,(R (R Z5547 u93 93) u117 117),Z1585,Z1585⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6821,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3615⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5059 u84 84) u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1787 u43 43),(R Z5683 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2635 u52 52),(R Z6992 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨(R u57 Z2941 57),(R Z7512 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7584 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4576 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5460 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6606,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3491⟩,⟨⟨(R u75 Z522 75),(R Z4821 u93 93),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u1 Z1663 1),Z5593,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2443 127),(R Z6865 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3672⟩,⟨⟨(R u65 Z854 65),(R Z5100 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5728 u117 117),Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7091 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4396 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z5264 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z6154 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3207 126),Z7637,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4668,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨Z2302,Z6717,Z2302,Z2302⟩,Z3530⟩,⟨⟨Z586,Z4847,Z586,Z586⟩,⟨Z1723,Z5626,Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6898,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3725⟩,⟨⟨(R Z915 u90 90),(R Z5127 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z7307,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4019⟩⟩,⟨⟨⟨Z141,Z4447,Z141,Z141⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6406,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,(R Z7741 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4758 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R Z5524 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R Z6796 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3574⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4881,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R (R Z2586 u52 52) u58 58),Z6953,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3776⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5152 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1934,Z5830,Z1934,Z1934⟩,⟨(R u127 Z2869 127),(R Z7353 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4527,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z5433,Z1222,Z1222⟩,⟨Z2154,Z6510,Z2154,Z2154⟩,⟨Z3384,(R Z7823 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),Z4782,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1597 127),(R Z5561 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2386 126),(R Z6829 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3632⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5063 u84 84),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1791 u43 43),(R Z5689 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2643 116),(R Z6996 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3823⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5211,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,(R Z5990 u28 28),Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7517,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4348,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z5248,Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z6090,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7591 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4624,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1359,Z5467,Z1359,Z1359⟩,⟨Z2255,Z6626,Z2255,Z2255⟩,Z3505⟩,⟨⟨(R u75 Z531 75),Z4827,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6885,Z2459,Z2459⟩,Z3690⟩,⟨⟨(R u26 Z873 26),(R (R Z5108 u84 84) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1847 116),(R Z5734 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,Z7107,Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4404 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z5271,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),(R Z6254 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3257 127),Z7661,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨(R Z1389 u123 123),Z5501,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2316,Z6732,Z2316,Z2316⟩,Z3545⟩,⟨⟨(R u14 Z605 14),Z4853,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1729,Z5632,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨Z924,(R Z5132 u84 84),Z924,Z924⟩,⟨Z1899,Z5774,Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z7314,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4044⟩⟩,⟨⟨⟨Z164,Z4463,Z164,Z164⟩,⟨Z1183,Z5305,Z1183,Z1183⟩,⟨(R u121 Z2115 121),Z6418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,(R Z7749 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z370 71),(R Z4763 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1541 126),(R (R Z5528 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z6801,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3589⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4887,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1759,Z5665,Z1759,Z1759⟩,⟨(R u116 Z2599 116),(R Z6961 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3783⟩,⟨⟨Z976,(R Z5166 u84 84),Z976,Z976⟩,⟨Z1949,Z5841,Z1949,Z1949⟩,⟨(R u120 Z2914 120),(R (R Z7358 u28 28) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4535,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),Z5441,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2161 u58 58),Z6530,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3390⟩,⟨⟨(R u14 Z453 14),Z4803,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u16 Z1614 16),(R Z5567 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2401,(R Z6835 u108 108),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u16 Z777 16),(R Z5068 u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u107 Z1805 107),Z5696,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2651,Z7054,Z2651,Z2651⟩,Z3833⟩,⟨⟨Z1079,Z5216,Z1079,Z1079⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u121 Z2951 121),(R Z7526 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R Z5228 u93 93),Z1095,Z1095⟩,⟨(R u7 Z1986 7),Z6030,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7542 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z285,Z4548,Z285,Z285⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u108 108),(R Z6550 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3452⟩,⟨⟨Z481,(R Z4809 u117 117),Z481,Z481⟩,⟨Z1643,(R Z5579 u93 93),Z1643,Z1643⟩,⟨(R u107 Z2428 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R Z5091 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5710,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7062,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3858⟩⟩,⟨⟨⟨Z35,(R Z4372 u93 93),Z35,Z35⟩,⟨Z1124,(R Z5254 u117 117),Z1124,Z1124⟩,⟨(R u71 Z2022 71),(R Z6130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7605,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4643,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5483,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2260,(R Z6674 u108 108),Z2260,Z2260⟩,Z3517⟩,⟨⟨(R u16 Z557 16),Z4836,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1700 65),Z5609,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6891 u28 28),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3703⟩,⟨⟨Z887,(R Z5116 u84 84),Z887,Z887⟩,⟨(R u116 Z1856 116),Z5745,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2745,(R Z7132 u28 28),Z2745,Z2745⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2072 120),Z6366,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7691 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4716 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5513 u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2325,(R Z6744 u108 108),Z2325,Z2325⟩,Z3563⟩,⟨⟨(R Z647 u78 78),Z4862,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,Z5641,Z1743,Z1743⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,Z3750⟩,⟨⟨Z940,(R Z5141 u84 84),Z940,Z940⟩,⟨(R Z1922 u117 117),(R Z5784 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7333 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4476,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1204 u56 56),(R Z5421 u93 93),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6454 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3355,(R (R Z7765 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),Z4772,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1565,(R Z5543 u93 93),Z1565,Z1565⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6813,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3596⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4896,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1764,Z5680,Z1764,Z1764⟩,⟨Z2631,(R Z6982 u28 28),Z2631,Z2631⟩,Z3801⟩,⟨⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨Z1957,(R Z5858 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2938 57),(R Z7502 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4331,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u30 30),Z5235,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7557 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4571,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1296 26),Z5454,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2226 107),(R Z6586 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3471⟩,⟨⟨(R Z490 u90 90),(R Z4818 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5590,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u127 Z2437 127),(R Z6859 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3665⟩,⟨⟨(R u65 Z849 65),(R Z5096 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7083,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4383 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z5261,Z1128,Z1128⟩,⟨Z2052,Z6142,Z2052,Z2052⟩,⟨(R u126 Z3204 126),Z7618,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4659 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5489,Z1372,Z1372⟩,⟨(R Z2267 u43 43),(R Z6698 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3524⟩,⟨⟨(R u75 Z574 75),Z4843,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1706,(R Z5613 u117 117),Z1706,Z1706⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6895,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3712⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5121 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),Z5763,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2781 62),Z7147,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2076 120),Z6382,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3323,(R Z7714 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4755 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5519 u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z6768,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3569⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4876,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1750,Z5655,Z1750,Z1750⟩,⟨(R (R Z2582 u52 52) u58 58),Z6948,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3762⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5149 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1928,Z5821,Z1928,Z1928⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7338,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4492,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R Z5429 u93 93),Z1210,Z1210⟩,⟨Z2141,Z6498,Z2141,Z2141⟩,⟨Z3373,Z7803,Z3373,Z3373⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4777,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u127 Z1586 127),(R Z5549 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2377 126),Z6822,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3616⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5060 u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1788,Z5685,Z1788,Z1788⟩,⟨(R Z2637 u52 52),(R Z6993 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3808⟩,⟨⟨Z1049,(R Z5185 u84 84),Z1049,Z1049⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u57 Z2942 57),Z7514,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6078,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z7588 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z298 u78 78),Z4583,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5462,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6610,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3498⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z4822 u93 93) u117 117),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u1 Z1666 1),(R Z5594 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6868,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3675⟩,⟨⟨(R u65 Z856 65),(R (R Z5103 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z5730,Z1836,Z1836⟩,⟨Z2722,Z7094,Z2722,Z2722⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4399 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6158,Z2058,Z2058⟩,⟨(R u126 Z3208 126),(R Z7639 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4675,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1379 75),(R Z5495 u117 117),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2304,Z6718,Z2304,Z2304⟩,Z3531⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4849,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1724,Z5627,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3727⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5128 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7308,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4023⟩⟩,⟨⟨⟨Z161,Z4451,Z161,Z161⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R Z6410 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,(R Z7742 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),(R Z4760 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),(R Z5525 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),Z6798,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3575⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4883,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1756,(R Z5659 u117 117),Z1756,Z1756⟩,⟨(R u116 Z2589 116),Z6954,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3778⟩,⟨⟨(R Z969 u67 67),(R (R Z5153 u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1937,(R Z5833 u117 117),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7355 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4528,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),Z5435,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2157 u58 58),Z6514,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3385,(R Z7829 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z4799 u93 93),Z440,Z440⟩,⟨(R u127 Z1598 127),(R (R Z5562 u93 93) u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2388 126),Z6831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5065 u84 84),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1793 107),Z5691,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2645 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3824⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5212,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z7518 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,Z5250,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6098,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7592 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4631,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5468,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2256,Z6634,Z2256,Z2256⟩,Z3506⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4828,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1692 65),Z5602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u16 Z2461 16),Z6887,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3691⟩,⟨⟨(R u26 Z875 26),(R (R Z5109 u84 84) u93 93),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨Z2740,Z7111,Z2740,Z2740⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4407 u93 93) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5272,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2068 120),Z6350,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7663 u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4695 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1426,(R Z5504 u117 117),Z1426,Z1426⟩,⟨Z2318,Z6734,Z2318,Z2318⟩,Z3546⟩,⟨⟨(R u14 Z609 14),(R Z4855 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1731,Z5633,Z1731,Z1731⟩,⟨(R u121 Z2542 121),(R Z6922 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨Z926,(R Z5133 u84 84),Z926,Z926⟩,⟨Z1902,(R Z5775 u117 117),Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z7320,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z166,Z4464,Z166,Z166⟩,⟨Z1187,(R Z5308 u117 117),Z1187,Z1187⟩,⟨(R u121 Z2117 121),Z6426,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R (R Z7750 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4764 u84 84) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5530 u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2356 62),(R Z6802 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3591⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4889,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1760,Z5666,Z1760,Z1760⟩,⟨(R u116 Z2602 116),Z6965,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3786⟩,⟨⟨Z982,(R Z5167 u84 84),Z982,Z982⟩,⟨Z1950,(R Z5843 u117 117),Z1950,Z1950⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7377,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4196⟩⟩,⟨⟨⟨Z247,Z4536,Z247,Z247⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨(R Z2162 u58 58),(R Z6534 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3443⟩,⟨⟨(R u26 Z456 26),Z4805,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R Z6840 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3644⟩,⟨⟨(R u16 Z783 16),(R (R Z5069 u84 84) u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u107 Z1808 107),(R Z5698 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,Z7055,Z2658,Z2658⟩,Z3835⟩,⟨⟨Z1082,(R Z5218 u117 117),Z1082,Z1082⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨(R u121 Z2952 121),(R Z7528 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4320,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1097 u30 30),(R Z5229 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),Z6038,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7547,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z286,Z4560,Z286,Z286⟩,⟨(R u121 Z1276 121),Z5449,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),(R (R Z6554 u28 28) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3454⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4813 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1654 u128 128),(R (R Z5582 u93 93) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 Z2430 127),(R Z6847 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3656⟩,⟨⟨(R u65 Z843 65),(R Z5092 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7063,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4376 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z6134,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),Z7607,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R Z5484 u117 117),Z1368,Z1368⟩,⟨Z2261,Z6678,Z2261,Z2261⟩,Z3519⟩,⟨⟨(R u16 Z559 16),Z4838,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1701 65),Z5610,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6892,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3706⟩,⟨⟨Z897,(R Z5117 u84 84),Z897,Z897⟩,⟨Z1857,(R Z5748 u117 117),Z1857,Z1857⟩,⟨Z2772,(R (R Z7133 u28 28) u108 108),Z2772,Z2772⟩,Z3934⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4431,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5288 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2073 120),Z6370,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3318,(R Z7696 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4751 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5514 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,Z6765,Z2330,Z2330⟩,Z3564⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4863,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1744,Z5645,Z1744,Z1744⟩,⟨Z2570,(R Z6928 u108 108),Z2570,Z2570⟩,Z3754⟩,⟨⟨Z942,(R Z5142 u84 84),Z942,Z942⟩,⟨(R Z1923 u117 117),Z5817,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7335,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4484,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1205 u56 56),(R Z5424 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7798,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),Z4773,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u63 63),(R Z5544 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2365 62),(R Z6814 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3610⟩,⟨⟨(R u71 Z745 71),(R Z4899 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨Z2632,Z6986,Z2632,Z2632⟩,Z3803⟩,⟨⟨Z1032,(R (R Z5174 u84 84) u117 117),Z1032,Z1032⟩,⟨Z1959,(R Z5864 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z7506,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4332,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5236,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z6062 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4572,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5457,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6590,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3472⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4819 u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5591,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6862,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3668⟩,⟨⟨(R u65 Z851 65),(R Z5097 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z5725,Z1829,Z1829⟩,⟨(R u116 Z2706 116),Z7084,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4384 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5262,Z1129,Z1129⟩,⟨(R Z2053 u56 56),Z6146,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3205 126),(R Z7623 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4660 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u75 Z1373 75),(R Z5490 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,Z3525⟩,⟨⟨(R u75 Z575 75),Z4844,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨Z2507,Z6896,Z2507,Z2507⟩,Z3713⟩,⟨⟨(R Z913 u84 84),(R (R Z5123 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z5764 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2789 62),(R Z7148 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5294 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,(R Z6386 u108 108),Z2078,Z2078⟩,⟨Z3325,Z7718,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z344 7),(R Z4756 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R Z5521 u93 93),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z6769 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3570⟩,⟨⟨(R u14 Z657 14),Z4877,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1752,Z5656,Z1752,Z1752⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6949 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3763⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5150 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1930,(R Z5824 u117 117),Z1930,Z1930⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7339 u108 108),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4508,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),Z5431,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2149,Z6502,Z2149,Z2149⟩,⟨Z3375,(R Z7808 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4778,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u127 Z1588 127),(R Z5559 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2380 126),Z6823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R Z5061 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u43 43),Z5687,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2640 116),(R Z6994 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3809⟩,⟨⟨(R Z1072 u117 117),(R (R Z5188 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨(R u57 Z2943 57),Z7515,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4344,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5243 u117 117),Z1113,Z1113⟩,⟨(R u71 Z2010 71),Z6082,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7589 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4584,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨Z2253,(R Z6614 u108 108),Z2253,Z2253⟩,Z3500⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4824 u93 93),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1668 1),Z5596,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6874 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3677⟩,⟨⟨Z859,(R (R Z5105 u84 84) u93 93),Z859,Z859⟩,⟨(R Z1844 u52 52),Z5732,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2725,Z7096,Z2725,Z2725⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4400 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5269,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2059 120),Z6238,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3209 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4679 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u75 Z1381 75),Z5497,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2310,Z6720,Z2310,Z2310⟩,Z3533⟩,⟨⟨Z599,Z4851,Z599,Z599⟩,⟨Z1726,(R Z5628 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2525 57),Z6918,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3729⟩,⟨⟨Z917,(R Z5130 u84 84),Z917,Z917⟩,⟨Z1897,(R Z5770 u117 117),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7309,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4024⟩⟩,⟨⟨⟨Z162,Z4452,Z162,Z162⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2105 u43 43),(R Z6411 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z4761 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1471 u30 30),(R Z5526 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z6799,Z2348,Z2348⟩,Z3577⟩,⟨⟨Z705,Z4884,Z705,Z705⟩,⟨Z1757,Z5661,Z1757,Z1757⟩,⟨(R u116 Z2590 116),(R Z6955 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3780⟩,⟨⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨Z1943,Z5838,Z1943,Z1943⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7356 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4531,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),Z5437,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2159 u58 58),(R Z6518 u108 108),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3386⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4801,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1600 u93 93),(R Z5564 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),Z6832,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3635⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5066 u84 84),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u107 Z1796 107),Z5693,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2646 116),Z7016,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3825⟩,⟨⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z1973,Z5998,Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R Z7524 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4356 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,Z5251,Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z7593 u28 28) u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4632,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R Z5469 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2257,(R Z6638 u108 108),Z2257,Z2257⟩,Z3509⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4831,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u16 Z2463 16),Z6888,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3692⟩,⟨⟨Z877,(R (R (R Z5111 u84 84) u93 93) u117 117),Z877,Z877⟩,⟨(R u116 Z1850 116),(R Z5739 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2741,(R Z7114 u108 108),Z2741,Z2741⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4408 u93 93) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z5273 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z6354,Z2069,Z2069⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7669 u108 108),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4701,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1427,(R Z5509 u93 93),Z1427,Z1427⟩,⟨Z2319,Z6735,Z2319,Z2319⟩,Z3547⟩,⟨⟨Z615,Z4857,Z615,Z615⟩,⟨Z1734,(R Z5634 u117 117),Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6923,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨Z932,(R (R Z5134 u84 84) u117 117),Z932,Z932⟩,⟨Z1919,Z5777,Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z7322 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z185,Z4472,Z185,Z185⟩,⟨Z1193,(R Z5418 u93 93),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z6430,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z387,(R Z4766 u84 84),Z387,Z387⟩,⟨Z1553,(R Z5535 u93 93),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6808 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3593⟩,⟨⟨(R u7 Z719 7),(R Z4890 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z5667,Z1761,Z1761⟩,⟨Z2611,(R Z6972 u28 28),Z2611,Z2611⟩,Z3787⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5168 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1951,Z5845,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7491 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z4539 u117 117),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5444,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2171,(R Z6538 u28 28),Z2171,Z2171⟩,Z3446⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4806,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1633,(R Z5570 u93 93),Z1633,Z1633⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6841 u28 28),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R Z5071 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u67 67),Z5700,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2665 u123 123),(R Z7058 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3837⟩,⟨⟨Z1083,Z5220,Z1083,Z1083⟩,⟨Z1977,(R Z6014 u108 108),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7530 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29409 ok29409)
