import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s32563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 475147) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 14227947604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 138004682702958) (lf 121509793849485) (lf 121509793849485)) (lf 131407076245678)) (node (node (lf 1663115) (lf 85766202163224) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 918834384642506806) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 8191327221019652587528) (lf 121510330785941) (lf 121510330785941)) (lf 2056411)) (node (node (lf 10134659219) (lf 963880277192015896) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 9150539933640156676168) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 999876090070286348) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162407)) (node (node (lf 1946329101) (lf 85769021030428) (lf 1946329101) (lf 1946329101)) (node (lf 15503794371) (lf 1130514567077117972) (lf 15503794371) (lf 15503794371)) (node (lf 1876069) (lf 936839988938145830) (lf 1876069) (lf 1876069)) (lf 3391851))) (node (node (node (lf 1597579) (lf 100059853537291) (lf 1597579) (lf 1597579)) (node (lf 96218878664867) (lf 9150404810258172526636) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 1130525566220091472) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 7527046280383705464964) (lf 14227767320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416491669) (lf 125351036977210) (lf 12416491669) (lf 12416491669)) (node (lf 14564384979) (lf 8191020978444014092300) (lf 14564384979) (lf 14564384979)) (lf 210014640652382)) (node (node (lf 117108525670533) (lf 981902372551442456) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015575691422) (lf 8412697199984778100822) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869853) (lf 7010555462912068419604) (lf 6241869853) (lf 6241869853)) (lf 3424567)) (node (node (lf 6375596059) (lf 109962706092076) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 1130493676758532122) (lf 57730333745221) (lf 57730333745221)) (node (lf 65428391780391) (lf 999892582744703018) (lf 65428391780391) (lf 65428391780391)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 125353654517818) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1116987273641459756) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 6493920521460625080328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1728691)) (node (node (lf 1695889) (lf 94565113888792) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 125351439925306) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 7969687071156861091852) (lf 5973401625) (lf 5973401625)) (lf 3178761)) (node (node (lf 117659959222418) (lf 109961632350236) (lf 117659959222418) (lf 117659959222418)) (node (lf 1859779) (lf 1130494775062216712) (lf 1859779) (lf 1859779)) (node (lf 778331) (lf 972878684648833046) (lf 778331) (lf 778331)) (lf 3293515)) (node (node (lf 10625612833327407104016) (lf 136351656640566) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 119311039013001) (lf 1130514568150859812) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030211084363) (lf 972885284000301124) (lf 61030211084363) (lf 61030211084363)) (lf 3539327))) (node (node (node (lf 9740205143287027277830) (lf 981896874993221643) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 1026915280154820652) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7674611221371986198536) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 401425) (lf 119852807700504) (lf 401425) (lf 401425)) (node (lf 16644513974) (lf 1117009263874179136) (lf 16644513974) (lf 16644513974)) (node (lf 136903762026697) (lf 7453277316283856453644) (lf 136903762026697) (lf 136903762026697)) (lf 3326223)) (node (node (lf 50031738707987) (lf 8043600157037493141532) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840344261) (lf 1130494775330652172) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376071249) (lf 972878684917268506) (lf 6376071249) (lf 6376071249)) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 15435874368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1130514568553513002) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 999903577860980798) (lf 7315497005) (lf 7315497005)) (lf 126453166161944)))) (node (node (node (node (lf 155659) (lf 1138794) (lf 155659) (lf 155659)) (node (lf 126455515504802) (lf 136353804124246) (lf 126455515504802) (lf 126455515504802)) (node (lf 121510062301325) (lf 1130517868430622782) (lf 121510062301325) (lf 121510062301325)) (lf 17248936113)) (node (node (lf 80999653353768227677749252) (lf 963856087935844376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1026920777310011446) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 5534689831825006821388) (lf 119311307415701) (lf 119311307415701)) (lf 1711431637323710524)) (node (node (lf 10403111059) (lf 954875276826345496) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 1117002666804592712) (lf 4362592315) (lf 4362592315)) (node (lf 122610245066907) (lf 7010438369321756573716) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 86321998758028) (lf 8412616103305648078876) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503843523) (lf 1130493676490096662) (lf 15503843523) (lf 15503843523)) (node (lf 107598678058756990325784612) (lf 792726999885283370) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3285391))) (node (node (node (lf 873787397950750852) (lf 981884783653765174) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 94569476931722) (lf 954857684640153644) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 138003608305758) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 253969) (lf 15435874328) (lf 253969) (lf 253969)) (node (lf 11946721428) (lf 954873077803057210) (lf 11946721428) (lf 11946721428)) (node (lf 14967038163) (lf 6051207673089068548108) (lf 14967038163) (lf 14967038163)) (lf 2105593)) (node (node (lf 1237015) (lf 1026940568519524376) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 137998105485324) (lf 4362592305) (lf 4362592305)) (node (lf 6241820749) (lf 7674701299961603538964) (lf 6241820749) (lf 6241820749)) (lf 3473723)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 138001058578458) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 855780693203468336) (lf 15504007335) (lf 15504007335)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 136348770959418) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 6493929528659879837704) (lf 14027432137) (lf 14027432137)) (lf 958549)) (node (node (lf 1433759) (lf 900819985864507416) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 981894675969933376) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901717) (lf 7453223273088327909388) (lf 8120901717) (lf 8120901717)) (lf 3293449)) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 1130507969201946632) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 8191210135125922136086) (lf 6376087583) (lf 6376087583)) (lf 3244369)) (node (node (lf 2886000675) (lf 14362001466) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 1130500274633703462) (lf 58829174317131) (lf 58829174317131)) (node (lf 58830516477995) (lf 999917876880851032) (lf 58830516477995) (lf 58830516477995)) (lf 196619))) (node (node (node (lf 109960827576452) (lf 981901273039798283) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 936849886690279432) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 136347495383064) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115755) (lf 1117010363385823296) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117012018962530504) (lf 972878683977744396) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277079)) (node (node (lf 85232590957989897410068490) (lf 918820090991296540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 1130514566540247052) (lf 125907571875973) (lf 125907571875973)) (node (lf 729169) (lf 765702103586127908) (lf 729169) (lf 729169)) (lf 3408225)) (node (node (lf 125905692565667) (lf 116561655005256) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 138000118644778) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 8781587035567761784900) (lf 15906676941) (lf 15906676941)) (lf 136348770959384)))) (node (node (node (node (lf 548899) (lf 954857688331354156) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 138001460822078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140753462198480)) (node (node (lf 112710479126669) (lf 85769020735512) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 8486403093894271664182) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 6272559594774731063308) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105581)) (node (node (lf 14161240211) (lf 1035940071326973976) (lf 14161240211) (lf 14161240211)) (node (lf 4362592287) (lf 963882477557563468) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029675162) (lf 6272586620770541846548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260715)) (node (node (lf 120956816359564) (lf 8043699236229295472668) (lf 120956816359564) (lf 120956816359564)) (node (lf 126457663258818) (lf 138001058545686) (lf 126457663258818) (lf 126457663258818)) (node (lf 129757741859012) (lf 7453340383171314171946) (lf 129757741859012) (lf 129757741859012)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 112155286781963) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 1116987273641410604) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695947) (lf 5682227753418909384712) (lf 1695947) (lf 1695947)) (lf 2023651)) (node (node (lf 647179) (lf 94562295316504) (lf 647179) (lf 647179)) (node (lf 34638307581975) (lf 954875276826345530) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 7453160222693544607756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 1117018059967332376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5570650179) (lf 138000521404464) (lf 5570650179) (lf 5570650179)) (node (lf 14832853197) (lf 7674755343157132083220) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 14966579351) (lf 12214288438) (lf 14966579351) (lf 14966579351)) (node (lf 14564270277) (lf 1130517866014703642) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365720846502) (lf 8781623053369664536624) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473789))) (node (node (node (lf 188423) (lf 125351036977163) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 7896161321232462676012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 941365585509941392) (lf 7969669054559328321544) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147479)) (node (node (lf 1187857) (lf 981884780365135896) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 981896874993221696) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 747674510937079820) (lf 66526426865689) (lf 66526426865689)) (lf 3260685)) (node (node (lf 1677893641) (lf 774704901707366428) (lf 1677893641) (lf 1677893641)) (node (lf 97926681079912863791333380) (lf 1130522262853320712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177982670) (lf 8191327228716233981974) (lf 122610177982670) (lf 122610177982670)) (lf 3391829)) (node (node (lf 11476967587) (lf 868410) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1130517866820010022) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355929156955920744490) (lf 7969876249829001691198) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3892510731))) (node (node (node (lf 1138699) (lf 119856096428122) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 954863182198292534) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 7674701293364533772296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956299961)) (node (node (lf 14027202705) (lf 117653516058648) (lf 14027202705) (lf 14027202705)) (node (lf 11584834534455804051498) (lf 125351439925312) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52233044189259) (lf 7674755338759085572108) (lf 52233044189259) (lf 52233044189259)) (lf 3244315)) (node (node (lf 711654513434574986) (lf 85769020981276) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 1130534357749841932) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 7969849213937586257956) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 125905692565637) (lf 13422641224) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458688525) (lf 1130514568956166192) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960551) (lf 999906876395864132) (lf 7449960551) (lf 7449960551)) (lf 954848892238331932)))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 819749694074175532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1130517869235929162) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753461969072)) (node (node (lf 112711552835717) (lf 475160) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 112155286831162) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (lf 7986864223)) (node (node (lf 10537312403) (lf 981901273039798296) (lf 10537312403) (lf 10537312403)) (node (lf 105015575691422) (lf 8043744303011894837332) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 6272631656766815633428) (lf 1810525) (lf 1810525)) (lf 3244337)) (node (node (lf 516127) (lf 981870487788011548) (lf 516127) (lf 516127)) (node (lf 1646665) (lf 1130522263792844822) (lf 1646665) (lf 1646665)) (node (lf 129757741613220) (lf 909820590197129258) (lf 129757741613220) (lf 129757741613220)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 117657073008698) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 981879282807078956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 7453115184498247565320) (lf 1958095) (lf 1958095)) (lf 2056403)) (node (node (lf 81605370723245044590002182) (lf 963864884028997656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091763) (lf 981902372551442490) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 828747003226963980) (lf 66526426882133) (lf 66526426882133)) (lf 3449251)) (node (node (lf 118209782145171) (lf 94568469331996) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 1130484879457419272) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 7010501420816051503126) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 237593) (lf 119858981978166) (lf 237593) (lf 237593)) (node (lf 14564270217) (lf 1130494776941264932) (lf 14564270217) (lf 14564270217)) (node (lf 66527500738633) (lf 972881985465417790) (lf 66527500738633) (lf 66527500738633)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 9329000512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 8043744281021662281772) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 6493992579054663139336) (lf 6107619411) (lf 6107619411)) (lf 974903)) (node (node (lf 5435957261) (lf 109955995090968) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 963886874261880896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 7969759128750899150860) (lf 66526426767385) (lf 66526426767385)) (lf 3211535)) (node (node (lf 50029859676187) (lf 8412490002516081475612) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747289283) (lf 666609718516678668) (lf 117111747289283) (lf 117111747289283)) (node (lf 122609909481630) (lf 7674611231267590848538) (lf 122609909481630) (lf 122609909481630)) (lf 3359063)) (node (node (lf 12013854883) (lf 14227767360) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130534359494672422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 8191291221909447508030) (lf 7315742797) (lf 7315742797)) (lf 112159514787864))) (node (node (node (lf 614411) (lf 10469212184) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1035927976698921014) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237843) (lf 7969876220142187741192) (lf 121510599237843) (lf 121510599237843)) (lf 140754200477880)) (node (node (lf 1812111379) (lf 7114063896) (lf 1812111379) (lf 1812111379)) (node (lf 4094124077) (lf 136347495776320) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 8781559983183671934988) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 1286173) (lf 963856087936139292) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 1130496974890811412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 8781623046772594769956) (lf 15369789603) (lf 15369789603)) (lf 3228009)) (node (node (lf 10846928735012479320070) (lf 136353133035596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 1130534360165761072) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 999913473465630800) (lf 7449927727) (lf 7449927727)) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 1138746) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 136353669906516) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 1130511271360757822) (lf 130305886871693) (lf 130305886871693)) (lf 16040960209)) (node (node (lf 1155085) (lf 900805692213133336) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 954863182198341686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 972852293282758664) (lf 117112149942421) (lf 117112149942421)) (lf 893021)) (node (node (lf 10403094675) (lf 981894675969933336) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 8043744296414825070664) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 5682272796012252938260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 86322065875085) (lf 1116978477548437532) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503843529) (lf 1130525562193559572) (lf 15503843529) (lf 15503843529)) (node (lf 57731139018789) (lf 8191327237512327004198) (lf 57731139018789) (lf 57731139018789)) (lf 3441003))) (node (node (node (lf 1335443) (lf 100064886784054) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 94562295431212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1130534362313244752) (lf 6375989323) (lf 6375989323)) (lf 974931)) (node (node (lf 7527046286980976582794) (lf 14362001432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12349489316) (lf 126450682822714) (lf 12349489316) (lf 12349489316)) (node (lf 14967054551) (lf 666609717644263436) (lf 14967054551) (lf 14967054551)) (lf 210014640652350)) (node (node (lf 14295474325) (lf 1026938369496236056) (lf 14295474325) (lf 14295474325)) (node (lf 105015575691422) (lf 8486484176279750525014) (lf 105015575691422) (lf 105015575691422)) (node (lf 761941) (lf 855785094202769428) (lf 761941) (lf 761941)) (lf 3522871)) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 1130494776270176282) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012188368994) (lf 972878686393663536) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 7114014727) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 7822320301741961707564) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 828743704423596040) (lf 114912858317001) (lf 114912858317001)) (lf 1126035161941164210)) (node (node (lf 1302667) (lf 1116987273641295896) (lf 1302667) (lf 1302667)) (node (lf 135802505339063) (lf 1117019159478976570) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 8191048000041778364428) (lf 66526426882121) (lf 66526426882121)) (lf 3211529)) (node (node (lf 117659959279767) (lf 112160655638556) (lf 117659959279767) (lf 117659959279767)) (node (lf 14161633475) (lf 1130496974085505032) (lf 14161633475) (lf 14161633475)) (node (lf 778327) (lf 7231979443291280621590) (lf 778327) (lf 778327)) (lf 3457357)) (node (node (lf 1335331) (lf 524346) (lf 1335331) (lf 1335331)) (node (lf 972891882211803272) (lf 1130525563267301412) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 59930564976683) (lf 107764488405060) (lf 59930564976683) (lf 59930564976683)) (lf 85763786211339))) (node (node (node (lf 110510650499205) (lf 981896878281670732) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 8781415865796572561416) (lf 14698602707) (lf 14698602707)) (lf 16577781943)) (node (node (lf 663569) (lf 125351036928024) (lf 663569) (lf 663569)) (node (lf 34638710399019) (lf 981902372551442496) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117012018962530504) (lf 7969786150348663422988) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 819740901202378780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 112713432342661) (lf 1130496974353940492) (lf 112713432342661) (lf 112713432342661)) (node (lf 778329) (lf 7453340374375221149722) (lf 778329) (lf 778329)) (lf 3490139)) (node (node (lf 1351717) (lf 868416) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1130517867088445482) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941733) (lf 7969930296323065118788) (lf 1941733) (lf 1941733)) (lf 7113736203)))) (node (node (node (node (lf 286731) (lf 94561892663307) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 14630600794) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323533) (lf 972881980969123902) (lf 130306155323533) (lf 130306155323533)) (lf 16040730801)) (node (node (lf 81000833945388945089052676) (lf 981870486713761816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 1035927976698970166) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 5682263784414951669772) (lf 121510330671253) (lf 121510330671253)) (lf 2105595)) (node (node (lf 12013723795) (lf 963882476215304216) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 8043735291414593568844) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 7969669061156398088212) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 120956816408724) (lf 8486403079600620503068) (lf 120956816408724) (lf 120956816408724)) (node (lf 15503909059) (lf 1130494776001740822) (lf 15503909059) (lf 15503909059)) (node (lf 107598678076771388835266596) (lf 909828291207708714) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309935))) (node (node (node (lf 1089541) (lf 100064887128118) (lf 1089541) (lf 1089541)) (node (lf 95668988559498) (lf 981879282807029804) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712335) (lf 1130534363252768862) (lf 1712335) (lf 1712335)) (lf 679987)) (node (node (lf 385041) (lf 868376) (lf 385041) (lf 385041)) (node (lf 12349374612) (lf 963880277192015930) (lf 12349374612) (lf 12349374612)) (node (lf 14430134423) (lf 6272568601973985820684) (lf 14430134423) (lf 14430134423)) (lf 3187075)) (node (node (lf 47832447000599) (lf 1035947767908483096) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047702576) (lf 137998776573974) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 7969849205141493235732) (lf 6241820701) (lf 6241820701)) (lf 3506491)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1130507970409906202) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 8191291214212866113584) (lf 16577847527) (lf 16577847527)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 116553870213131) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 8412634126500250615852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724066449) (lf 828744803935240200) (lf 114912724066449) (lf 114912724066449)) (lf 2023543)) (node (node (lf 1695903) (lf 918834384642424856) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 109958276907072) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 7969732107153134878732) (lf 5973385241) (lf 5973385241)) (lf 3178765)) (node (node (lf 1677910025) (lf 126454307012636) (lf 1677910025) (lf 1677910025)) (node (lf 55530505183301) (lf 1130511267736879112) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376054863) (lf 855766399552307222) (lf 6376054863) (lf 6376054863)) (lf 3293521)) (node (node (lf 3422904355) (lf 14630469690) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 1130507971215212582) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535475786) (lf 118759604682840) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 1138712))) (node (node (node (lf 13422895236) (lf 981901276328181844) (lf 13422895236) (lf 13422895236)) (node (lf 11879702699) (lf 100059853570102) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583272)) (node (node (lf 14026940557) (lf 109955995140120) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115739) (lf 1026940568519524416) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354006221000) (lf 7453340366678639755276) (lf 136354006221000) (lf 136354006221000)) (lf 3293463)) (node (node (lf 87421711769747) (lf 954848888547131420) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377247941) (lf 1130517865075179532) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585318752055656528) (lf 7010555471708161441828) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3490145)) (node (node (lf 15369281699) (lf 117661166649416) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140427) (lf 1130534359763107882) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 8191327254005001420868) (lf 15906676909) (lf 15906676909)) (lf 10470121500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806915083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 15435907174) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 1130534361105285182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140753462198448)) (node (node (lf 112711552868493) (lf 1116978477548142616) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499315) (lf 1026920777712959542) (lf 1499315) (lf 1499315)) (node (lf 990909030104334484) (lf 6493920523659648335884) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105565)) (node (node (lf 7748434236364146507923) (lf 112157300195352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 9150566957436944203852) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 7010456383720266088468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309867)) (node (node (lf 1302559) (lf 8412634117704157593628) (lf 1302559) (lf 1302559)) (node (lf 126458200129730) (lf 1130507970141470742) (lf 126458200129730) (lf 126458200129730)) (node (lf 129757741858980) (lf 7969849217236121141290) (lf 129757741858980) (lf 129757741858980)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 112159514787898) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 900814488306450476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 6051162634893771505672) (lf 14966972619) (lf 14966972619)) (lf 2023635)) (node (node (lf 385055) (lf 900814488306286616) (lf 385055) (lf 385055)) (node (lf 65425170161703) (lf 981896874993221690) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 84023517546408279848181766) (lf 126450951569432) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644392003) (lf 138001460928574) (lf 6644392003) (lf 6644392003)) (node (lf 14832853149) (lf 972858890352525332) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 14966841503) (lf 12214337590) (lf 14966841503) (lf 14966841503)) (node (lf 13490495625) (lf 1130522264061280282) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755045) (lf 882809992917844030) (lf 66527500755045) (lf 66527500755045)) (lf 3506557))) (node (node (node (lf 319495) (lf 126450682822667) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 8412670155297269645356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 675614717875765256) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 1140957193) (lf 1026920777309929496) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1035940071326974016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 828755799320117260) (lf 8120901705) (lf 8120901705)) (lf 3293453)) (node (node (lf 5972893717) (lf 774704902110019612) (lf 5972893717) (lf 5972893717)) (node (lf 112713432342723) (lf 1130525561388253192) (lf 112713432342723) (lf 112713432342723)) (node (lf 1004422578034032798) (lf 972859989864153110) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424597)) (node (node (lf 12013838499) (lf 16643981370) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1130522264866586662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 882809987549134910) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9328607256))) (node (node (node (lf 106507) (lf 1117012563684425818) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 963870381587251254) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 7969849198544423469064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775325369)) (node (node (lf 936845489248239752) (lf 119852807749656) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11584834534455804051482) (lf 1117018059967332416) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 51133398212635) (lf 7969903243938975268876) (lf 51133398212635) (lf 51133398212635)) (lf 3277083)) (node (node (lf 981871590655615114) (lf 900805692213428252) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670172896167502018) (lf 1130485979774369812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 855774096133701668) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 15369281669) (lf 136352864600136) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710733) (lf 1130517867491098672) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833871) (lf 8191327257303536304202) (lf 61030076833871) (lf 61030076833871)) (lf 981870490002604060)))) (node (node (node (node (lf 1597573) (lf 100059450884103) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 819749694476828716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130525565817438282) (lf 1695823) (lf 1695823)) (lf 140753327751344)) (node (node (lf 112711552966797) (lf 524312) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 116553870213178) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315822162) (lf 7453151215494289850380) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 7986864191)) (node (node (lf 117108525670547) (lf 1026937269984591896) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819284142) (lf 9150548947436481200212) (lf 12819284142) (lf 12819284142)) (node (lf 761947) (lf 6493992585651732906004) (lf 761947) (lf 761947)) (lf 3260721)) (node (node (lf 778271) (lf 100067101294636) (lf 778271) (lf 778271)) (node (lf 48933703852101) (lf 1130525562327777302) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 936842187961401386) (lf 1892455) (lf 1892455)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 119852807700491) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 1026915279751872556) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 630578721601978376) (lf 16040845519) (lf 16040845519)) (lf 2056371)) (node (node (lf 1187979) (lf 981879282806915096) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 1117010363385823290) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 7010456379322219577356) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 118209782210711) (lf 100066027552796) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 995415378645057692) (lf 6494019608349008805910) (lf 995415378645057692) (lf 995415378645057692)) (lf 3547567)) (node (node (lf 532509) (lf 125356540198966) (lf 532509) (lf 532509)) (node (lf 119311039013061) (lf 1130496975964553252) (lf 119311039013061) (lf 119311039013061)) (node (lf 1621353597059760200) (lf 999903583229689918) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408255))) (node (node (node (lf 79791760533807327459983364) (lf 136347495432203) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 9150548925446248644652) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 738665112659066888) (lf 14430150867) (lf 14430150867)) (lf 16712130791)) (node (node (lf 139273) (lf 112155286781976) (lf 139273) (lf 139273)) (node (lf 9076653869361651826838) (lf 1026937269984591936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 8191120057635816423436) (lf 119311441764553) (lf 119311441764553)) (lf 3244303)) (node (node (lf 50029725442067) (lf 819740897981153308) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840311491) (lf 1130484879725854732) (lf 125907840311491) (lf 125907840311491)) (node (lf 1004422578034032798) (lf 8191120065332397817882) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490135)) (node (node (lf 15235080355) (lf 14362001472) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1130500274902138922) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 936853183077679166) (lf 7315742765) (lf 7315742765)) (lf 116557561364504))) (node (node (node (lf 1155211) (lf 774704900767711256) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 100062672142390) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 882780300735184904) (lf 119311307530437) (lf 119311307530437)) (lf 1153058410315055288)) (node (node (lf 1812127763) (lf 136347495432216) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 7896161336625625464904) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 936825695286984716) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277089)) (node (node (lf 1946378261) (lf 981870486714056732) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172895966150788) (lf 1130500273425743892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 1071946878650482724) (lf 15504007363) (lf 15504007363)) (lf 3309929)) (node (node (lf 10847144907794593103878) (lf 119860995244116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301387) (lf 138002266783818) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 1071971067906293840) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 1138752) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 126458199326806) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 909831586185822270) (lf 121510062301381) (lf 121510062301381)) (lf 16040960177)) (node (node (lf 24740152582149) (lf 918820090991050776) (lf 24740152582149) (lf 24740152582149)) (node (lf 1369121227842879504) (lf 963870381587300406) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237829) (lf 8781623031379431981064) (lf 121510599237829) (lf 121510599237829)) (lf 892989)) (node (node (lf 12013707411) (lf 1026930672914726936) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 9150548940839411433544) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 6493929535256949604372) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 121506572230805) (lf 7822320292945868685340) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909065) (lf 1130534358286712852) (lf 15503909065) (lf 15503909065)) (node (lf 107598678076773038304280644) (lf 7010555475006696325162) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457387))) (node (node (node (lf 1597587) (lf 918834388870463542) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 900814488306401324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1130525566756962392) (lf 7449731147) (lf 7449731147)) (lf 974899)) (node (node (lf 7527046286980775231620) (lf 14630469656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489300) (lf 7114063930) (lf 12349489300) (lf 12349489300)) (node (lf 16577667287) (lf 8781316788803793485836) (lf 16577667287) (lf 16577667287)) (lf 210014640521278)) (node (node (lf 14295408773) (lf 1035945568885194776) (lf 14295408773) (lf 14295408773)) (node (lf 35738356260913) (lf 9150566962934502342742) (lf 35738356260913) (lf 35738356260913)) (node (lf 761933) (lf 972878684514615316) (lf 761933) (lf 761933)) (lf 3359035)) (node (node (lf 6375596055) (lf 117659287601196) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 1130496975293464602) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911075) (lf 7674701315354766327856) (lf 16040911075) (lf 16040911075)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 7114014731) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 8486403088396713525292) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 7969660047360073564168) (lf 14027448525) (lf 14027448525)) (lf 991349)) (node (node (lf 1433739) (lf 100059450884120) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 954873077803057216) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 8781343810401557757964) (lf 66526426882073) (lf 66526426882073)) (lf 3227913)) (node (node (lf 963870386419851410) (lf 116558702215196) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 15235375299) (lf 1130500272620437512) (lf 15235375299) (lf 15235375299)) (node (lf 778271) (lf 7674701301061115166742) (lf 778271) (lf 778271)) (lf 3178833)) (node (node (lf 2617548835) (lf 13422362682) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1130534359360454692) (lf 1663051) (lf 1663051)) (node (lf 61030076801099) (lf 972891881070067792) (lf 61030076801099) (lf 61030076801099)) (lf 85771235328024))) (node (node (node (lf 9664798852) (lf 112159515033676) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 1035922479409578028) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 855785093397463048) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 5436219409) (lf 126450682773528) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 1035945568885194816) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374647496) (lf 792710507210866700) (lf 119311374647496) (lf 119311374647496)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 85766202408988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377215173) (lf 1130500272888872972) (lf 125908377215173) (lf 125908377215173)) (node (lf 778321) (lf 7010528450110397169700) (lf 778321) (lf 778321)) (lf 3539291)) (node (node (lf 1315075282931302404) (lf 16643981376) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 981897982089117834) (lf 1130522265135022122) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941709) (lf 8191291225207982391364) (lf 1941709) (lf 1941709)) (lf 9329000472)))) (node (node (node (node (lf 286739) (lf 94567328596012) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 126459138850916) (lf 126456052433063) (lf 126456052433063)) (node (lf 121509793800333) (lf 1130522266477199422) (lf 121509793800333) (lf 121509793800333)) (lf 15906513073)) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 100062672191542) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573217476) (lf 6051198665889813790732) (lf 990910679573217476) (lf 990910679573217476)) (lf 2056429)) (node (node (lf 14161207443) (lf 981896874993221656) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 954875278302806092) (lf 4362592311) (lf 4362592311)) (node (lf 120410684874907) (lf 675621314945531924) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 120956816408716) (lf 9150485866255372320796) (lf 120956816408716) (lf 120956816408716)) (node (lf 15503909071) (lf 1130496975025029142) (lf 15503909071) (lf 15503909071)) (node (lf 107598678076773038304034852) (lf 972878685991010346) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342703))) (node (node (node (lf 872488965) (lf 4295442443) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1035922479140782124) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 138004682096744) (lf 14966989007) (lf 14966989007)) (lf 13651122103079349665842)) (node (node (lf 647185) (lf 16643981336) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 981894675969933370) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 6493929530858903093260) (lf 16577716439) (lf 16577716439)) (lf 3195139)) (node (node (lf 84022336846697872777953286) (lf 1117012562409111576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 137999716098084) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 8191210134026410508308) (lf 6241755165) (lf 6241755165)) (lf 3522875)) (node (node (lf 14966579355) (lf 11543593004) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 1130511268944838682) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 8191327243009885143088) (lf 16040911015) (lf 16040911015)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 117653516058635) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 918828889097732140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027432081) (lf 7010438362724686807048) (lf 14027432081) (lf 14027432081)) (lf 991351)) (node (node (lf 1695919) (lf 954863182198259736) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 1117002666804314176) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 738667311682322444) (lf 66526426865737) (lf 66526426865737)) (lf 3195149)) (node (node (lf 5972893719) (lf 10469851164) (lf 5972893719) (lf 5972893719)) (node (lf 55531042054213) (lf 1130514566271811592) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 7674728322658879438870) (lf 122610245099727) (lf 122610245099727)) (lf 3342673)) (node (node (lf 6644129827) (lf 15301640250) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1130511269750145062) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475754) (lf 1071975470918910040) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 94560952975371))) (node (node (node (lf 13422952585) (lf 1117009265149542484) (lf 13422952585) (lf 13422952585)) (node (lf 11879702695) (lf 900819985864540214) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 101164197412872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583256)) (node (node (lf 11879456905) (lf 112155286831128) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 119853881704512) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 855760901994168332) (lf 136354006204616) (lf 136354006204616)) (lf 3162395)) (node (node (lf 120407194837147) (lf 963856087936090140) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289221) (lf 1130525561656688652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 7969786163542802956324) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 11611185285) (lf 125357748158536) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 138001058758704) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 972885278631592004) (lf 15906480301) (lf 15906480301)) (lf 85766202163211)))) (node (node (node (node (lf 1138821) (lf 981879286095626284) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 136354877866086) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132620) (lf 1130525565414785092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723101360)) (node (node (lf 95118293049477) (lf 11543085080) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 1116992771199942710) (lf 1466531) (lf 1466531)) (node (lf 990910679573102740) (lf 828743704692031500) (lf 990910679573102740) (lf 990910679573102740)) (lf 1941725)) (node (node (lf 1220629) (lf 1117004865827602456) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 1026932872340865100) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 7231817312605183361044) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178801)) (node (node (lf 253979) (lf 8043735265026314502172) (lf 253979) (lf 253979)) (node (lf 126458200178888) (lf 1130514567211335702) (lf 126458200178888) (lf 126458200178888)) (node (lf 125909249589412) (lf 8191210146121038413866) (lf 125909249589412) (lf 125909249589412)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 116557561364538) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 918828887084367916) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (lf 2023603)) (node (node (lf 647199) (lf 918828887084204056) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 112157300195386) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401685) (lf 6125012663782550487052) (lf 5973401685) (lf 5973401685)) (lf 3260675)) (node (node (lf 84023517546408279781031942) (lf 1117019159478976536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1614019) (lf 138003608412254) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 6272631657866327261206) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 999903581552459926) (lf 109963377180726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564335817) (lf 1130525562596212762) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 909831590682116158) (lf 57731273498697) (lf 57731273498697)) (lf 3539325))) (node (node (node (lf 1122313) (lf 126453166161984) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 954857686116761644) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 7674539163777948139528) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 139277) (lf 100062672109592) (lf 139277) (lf 139277)) (node (lf 9076653869361651925158) (lf 112157300195392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 7010528436916257636364) (lf 5973286937) (lf 5973286937)) (lf 3326221)) (node (node (lf 5972893705) (lf 7527046286976412385308) (lf 5972893705) (lf 5972893705)) (node (lf 117111478853827) (lf 137997836943368) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610177982622) (lf 828755800259641370) (lf 122610177982622) (lf 122610177982622)) (lf 3473749)) (node (node (lf 15235063971) (lf 13422362688) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1130525563401519142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 8191264200311683235902) (lf 1941613) (lf 1941613)) (lf 4295163915))) (node (node (node (lf 221195) (lf 1117018061242564708) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 981884780365168694) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 855758702970912776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141303956054201)) (node (node (lf 1204243) (lf 125351036977176) (lf 1204243) (lf 1204243)) (node (lf 11584834534455803985946) (lf 126450951569472) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909905995) (lf 8191264172823892541452) (lf 52232909905995) (lf 52232909905995)) (lf 3178785)) (node (node (lf 981870491076804746) (lf 918820090991345692) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7822338331541218279556) (lf 1130488178797658132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 936838889426518052) (lf 15504023779) (lf 15504023779)) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 116561923440716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1130522265537675312) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 8191327260602071187536) (lf 7449960527) (lf 7449960527)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204363) (lf 100059450884107) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 8412535047308448284716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 138002266128458) (lf 5436465227) (lf 5436465227)) (lf 958563)) (node (node (lf 6346382602072256233604) (lf 13422362648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606373) (lf 117653516058682) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151126) (lf 7674512144379207122956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986733119)) (node (node (lf 14295408787) (lf 116555346771992) (lf 14295408787) (lf 14295408787)) (node (lf 12819284126) (lf 1026937270387376212) (lf 12819284126) (lf 12819284126)) (node (lf 6241869909) (lf 7010501419716539875348) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 2080595991) (lf 11543199788) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 137998776467478) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 8781587021274110623786) (lf 61029942616103) (lf 61029942616103)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 119856096297018) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1035922479140831276) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 5534689829625983565832) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 1302673) (lf 1026915279751708696) (lf 1302673) (lf 1302673)) (node (lf 101717107957911) (lf 119853881704506) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 7231817308207136849932) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 100066162565266) (lf 10469457948) (lf 100066162565266) (lf 100066162565266)) (node (lf 1663171) (lf 1130488177992351752) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 7010555464011580047382) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 4362280977) (lf 126456051843126) (lf 4362280977) (lf 4362280977)) (node (lf 114912455598217) (lf 1130500274499485732) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598311496) (lf 104465953521726) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 136348770959424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 8412697176895033917484) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 7674593206973476683784) (lf 14698586323) (lf 14698586323)) (lf 16712130775)) (node (node (lf 3288473609) (lf 116553870163992) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1035944469373550656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 765688909446594572) (lf 136903762043093) (lf 136903762043093)) (lf 3260687)) (node (node (lf 50031738724379) (lf 819740898383806492) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 1130485979237498892) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376104025) (lf 765696606027989018) (lf 6376104025) (lf 6376104025)) (lf 3359067)) (node (node (lf 12013887651) (lf 14630469696) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 138001058709546) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 8191327250706466537534) (lf 7315693645) (lf 7315693645)) (lf 119856096296984))) (node (node (node (lf 1269899) (lf 819740897712504856) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1116992771199549494) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 7969930263337716285448) (lf 119311307530389) (lf 119311307530389)) (lf 136905708208312)) (node (node (lf 3422773267) (lf 918844280247222296) (lf 3422773267) (lf 3422773267)) (node (lf 4362575917) (lf 8486457146985404858440) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625000986) (lf 8191327223218675843084) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178789)) (node (node (lf 1946378253) (lf 1026906483658850332) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172896167501956) (lf 138001058529300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 855775195645329446) (lf 15504007331) (lf 15504007331)) (lf 3342697)) (node (node (lf 10847144912192639614982) (lf 125358553464916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 138003206307928) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 999917871512141912) (lf 16040911055) (lf 16040911055)) (lf 12214255627))))) (node (node (node (node (node (lf 548869) (lf 13691347020) (lf 548869) (lf 548869)) (node (lf 100067236438178) (lf 14362165334) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724033677) (lf 1130514569895690302) (lf 114912724033677) (lf 114912724033677)) (lf 17248936145)) (node (node (lf 42334217805837) (lf 954848888546885656) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381430800) (lf 981884780365217846) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510599237781) (lf 999873891047030792) (lf 121510599237781) (lf 121510599237781)) (lf 761917)) (node (node (lf 14161191059) (lf 1117002666804314136) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244527) (lf 1035937872572366920) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 828744804740546580) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 121506572230797) (lf 8043681221830785957916) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101699) (lf 1130488178931875862) (lf 14430101699) (lf 14430101699)) (node (lf 107598678076773038304280612) (lf 7969786166841337839658) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211631))) (node (node (node (lf 1597603) (lf 981884780365135883) (lf 1597603) (lf 1597603)) (node (lf 95669055742090) (lf 918828887084318764) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 1130534362850115672) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 139275) (lf 15301640216) (lf 139275) (lf 139275)) (node (lf 101167016476820) (lf 136347495432250) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564384919) (lf 5682272791614206427148) (lf 14564384919) (lf 14564384919)) (lf 210014103650366)) (node (node (lf 954848892909928580) (lf 1117010363385823256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592317) (lf 137997837049864) (lf 4362592317) (lf 4362592317)) (node (lf 761885) (lf 7231979442191768993812) (lf 761885) (lf 761885)) (lf 3391803)) (node (node (lf 6375858207) (lf 119858310889516) (lf 6375858207) (lf 6375858207)) (node (lf 57730333810761) (lf 1130500273828397082) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 7969849220534656024624) (lf 131407143526567) (lf 131407143526567)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 9329000506) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 9150485875051465343020) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 666607518621007880) (lf 14027448521) (lf 14027448521)) (lf 958565)) (node (node (lf 1695883) (lf 100059853537304) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 963880277192015936) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 7010501415318493364236) (lf 5973385289) (lf 5973385289)) (lf 3260681)) (node (node (lf 1677910037) (lf 117658213859356) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 138001058430984) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 7969849206241004863510) (lf 6376087639) (lf 6376087639)) (lf 3211601)) (node (node (lf 2885984291) (lf 14227767354) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 1130496976098770982) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 114361558171728) (lf 61030076604459) (lf 61030076604459)) (lf 196615))) (node (node (node (lf 109960827576452) (lf 1117004867103031372) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 9150620983040286703660) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 882806691161735176) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 9731940489) (lf 7114014744) (lf 9731940489) (lf 9731940489)) (node (lf 33539064422427) (lf 117654858416192) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006221012) (lf 909828289194442764) (lf 136354006221012) (lf 136354006221012)) (lf 3227927)) (node (node (lf 85232590957989897477251082) (lf 900805692213379100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853765) (lf 1130507969470382092) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 7969759141945038684196) (lf 761945) (lf 761945)) (lf 3318163)) (node (node (lf 11611185315) (lf 112163608428616) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 1130525563669954602) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 936856481612562500) (lf 1941677) (lf 1941677)) (lf 136347495104523)))) (node (node (node (node (lf 548883) (lf 94562295316491) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 15301689444) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898132676) (lf 1130525565012131902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248690353)) (node (node (lf 95118293082253) (lf 1035913683047514136) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 1116992771199598646) (lf 1466419) (lf 1466419)) (node (lf 990910679573217428) (lf 6124985642184786214924) (lf 990910679573217428) (lf 990910679573217428)) (lf 2056413)) (node (node (lf 12013756563) (lf 1026932871938015256) (lf 12013756563) (lf 12013756563)) (node (lf 4362592303) (lf 9150539935839179931724) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675210) (lf 6125012668180596998164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331)) (node (node (lf 990878240020267148) (lf 7822338307344378200092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117661570236610) (lf 1130500273559961622) (lf 117661570236610) (lf 117661570236610)) (node (lf 125909316706469) (lf 101166479114282) (lf 125909316706469) (lf 125909316706469)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 9328656442) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 94565114003500) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 5460866824533992112136) (lf 16040730831) (lf 16040730831)) (lf 2056439)) (node (node (lf 385035) (lf 94561892663320) (lf 385035) (lf 385035)) (node (lf 34638307680295) (lf 1117002666804314170) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038103) (lf 7231799293808627335180) (lf 14967038103) (lf 14967038103)) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 1035953265466703896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 138000118751274) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 855765300040679444) (lf 14832853205) (lf 14832853205)) (lf 3244351)) (node (node (lf 12819095703) (lf 136350985551916) (lf 12819095703) (lf 12819095703)) (node (lf 14027399365) (lf 1130514567479771162) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 972874283515314224) (lf 16577781927) (lf 16577781927)) (lf 3441021))) (node (node (node (lf 73735) (lf 119852807749643) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 9150503889449974857772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027399313) (lf 7674521149379438624776) (lf 14027399313) (lf 14027399313)) (lf 8121147495)) (node (node (lf 927837191354318986) (lf 963870381587218456) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015642742935) (lf 963882476215304256) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 7453232280287582666764) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 48929945346057) (lf 6715389547731715719196) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 1130517864806744072) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 936831192845123606) (lf 122610245099679) (lf 122610245099679)) (lf 3375445)) (node (node (lf 11208532131) (lf 15435874362) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1130514568285077542) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535279146) (lf 7674728344649111994430) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 94567328481304))) (node (node (node (lf 109960827576452) (lf 119853881704459) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 918834384642457654) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 7231979435594699227144) (lf 51132995625029) (lf 51132995625029)) (lf 1693419988130267224)) (node (node (lf 14026940553) (lf 116553870213144) (lf 14026940553) (lf 14026940553)) (node (lf 32439015923739) (lf 1117012562409111616) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 7453367388276404027404) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 120407060603027) (lf 981870486714007580) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 137998105378828) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 792723701350400036) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 15369347237) (lf 126457259802696) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 1130507971886301232) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8781623064364780814404) (lf 1957999) (lf 1957999)) (lf 85771235622940)))) (node (node (node (node (lf 1204357) (lf 94567328989228) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 16643981418) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 1130534361507938372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153052362329948336)) (node (node (lf 112710479093893) (lf 12214255640) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 109955995140154) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (lf 140754267504860)) (node (node (lf 46731190542357) (lf 963886874261880856) (lf 46731190542357) (lf 46731190542357)) (node (lf 96111964126363120197550110) (lf 1117004865827848268) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 7969687075554907602964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211569)) (node (node (lf 253975) (lf 9150539909450900865052) (lf 253975) (lf 253975)) (node (lf 126458200178882) (lf 1130517865746268182) (lf 126458200178882) (lf 126458200178882)) (node (lf 1062975421309026468) (lf 7453367404769078444074) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 117653516009483) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 954857684640202796) (lf 33538124898341) (lf 33538124898341)) (node (lf 1827023) (lf 6493884492663606050824) (lf 1827023) (lf 1827023)) (lf 2056419)) (node (node (lf 647215) (lf 954857684640038936) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 963886874261880890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 6272586616372495335436) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 100615985488019) (lf 136347495776280) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 1130480481410842632) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 6493992586751244533782) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 4362313753) (lf 116560447045686) (lf 4362313753) (lf 4362313753)) (node (lf 14027399305) (lf 1130534358689366042) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755017) (lf 936853188446388286) (lf 66527500755017) (lf 66527500755017)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 7114063883) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 6272631650169745866760) (lf 6107603027) (lf 6107603027)) (lf 974935)) (node (node (lf 3288473613) (lf 4295442456) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 1117004865827602496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 7453250294686092181516) (lf 8120901657) (lf 8120901657)) (lf 3162383)) (node (node (lf 1269787) (lf 8043555121041219354652) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 1130534357481406472) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610177917086) (lf 7010528444612839030810) (lf 122610177917086) (lf 122610177917086)) (lf 3490133)) (node (node (lf 11476983971) (lf 13690830912) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 137999850209318) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 7969930293024530235454) (lf 7315742821) (lf 7315742821)) (lf 9328656408))) (node (node (node (lf 352267) (lf 136348770959466) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1026920777309962294) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 7674728314962298044424) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754200477912)) (node (node (lf 1543675923) (lf 126450682822680) (lf 1543675923) (lf 1543675923)) (node (lf 4362575931) (lf 1117019159478976576) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 909804097522712588) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 981871590588432522) (lf 954848888547180572) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 1130494775867523092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 8191327236412815376420) (lf 15369789635) (lf 15369789635)) (lf 3457383)) (node (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 1130525564072607792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 972891875701358672) (lf 7449927759) (lf 7449927759)) (lf 11543085063)))) (node (node (node (node (lf 1335435) (lf 100064886734902) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 819749697295401004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1130534361910591562) (lf 6376005711) (lf 6376005711)) (lf 958547)) (node (node (lf 7526974222789667537028) (lf 13690830872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606357) (lf 119852807749690) (lf 12416606357) (lf 12416606357)) (node (lf 12618104419557713788950) (lf 7969660049559096819724) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7449862207)) (node (node (lf 10537312389) (lf 1117009263874179096) (lf 10537312389) (lf 10537312389)) (node (lf 12819218590) (lf 1117009263874359380) (lf 12819218590) (lf 12819218590)) (node (lf 6241869901) (lf 6494019607249497178132) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 4228112411) (lf 11543248940) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 1130534358420930582) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365607) (lf 8191327239711350259754) (lf 61029808365607) (lf 61029808365607)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 125351036928011) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 94565114052652) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448841) (lf 5682263782215928414216) (lf 5436448841) (lf 5436448841)) (lf 1859763)) (node (node (lf 1433745) (lf 1035922479140667416) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 1117012562409111610) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 7453178237092054122508) (lf 8120901719) (lf 8120901719)) (lf 3383707)) (node (node (lf 117658348609682) (lf 10469507100) (lf 117658348609682) (lf 117658348609682)) (node (lf 1728707) (lf 1130493675550572552) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 855785094336987158) (lf 6376087639) (lf 6376087639)) (lf 3195211)) (node (node (lf 532505) (lf 12214681654) (lf 532505) (lf 532505)) (node (lf 119310502109321) (lf 1130507971080994852) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598295112) (lf 936856486981271620) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3506559))) (node (node (node (lf 9740205143286557491204) (lf 954875280517398604) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 6494019600652427411464) (lf 14295916739) (lf 14295916739)) (lf 16712130743)) (node (node (lf 5435957257) (lf 117653516009496) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 116555346772032) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 7010555458514021908492) (lf 136903762043081) (lf 136903762043081)) (lf 3293455)) (node (node (lf 50031738740763) (lf 7527091322972686172188) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 1130488178260787212) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 909828290133966874) (lf 778333) (lf 778333)) (lf 3391835)) (node (node (lf 15235113123) (lf 15301640256) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1130507971483648042) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 972881980096708670) (lf 7315693613) (lf 7315693613)) (lf 126450682494987))) (node (node (node (lf 1400971) (lf 85765799510040) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 900819985864589366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330785989) (lf 936823496263729160) (lf 121510330785989) (lf 121510330785989)) (lf 140754200232120)) (node (node (lf 5570256915) (lf 954873077803057176) (lf 5570256915) (lf 5570256915)) (node (lf 4362575901) (lf 954873079279550536) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955624935450) (lf 972854492306014220) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195173)) (node (node (lf 6241361947) (lf 1035913683047809052) (lf 6241361947) (lf 6241361947)) (node (lf 14430052547) (lf 1130507970007253012) (lf 14430052547) (lf 14430052547)) (node (lf 1035953273856082082) (lf 7674728331454972461094) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 10847144912193109417990) (lf 126458065109076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 138003608961118) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1071975465952804952) (lf 16040911023) (lf 16040911023)) (lf 12214951990))))))
set_option maxRecDepth 524288 in
private def p32563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e943714ecd80a23b32779c0510062036c0a58ef180b23aae05c8eab0d813bbe5c88bff00a2109c05c4eed84f23bae15f82068de71e243794ee98c760c6c15f82a29dcf02f418f4ee5935a17c44d54ec583ae08aa600c2150e46300275bc1c700ee101c1fe8c17183e00e419780128e470afc18d42159d6e0852355c275063d08565ec872317f209bc762831f042a1aac1218beb04be01dc02981b318563a8c771c0b90db61acc3828ee29d8b1aac74980db1d891c8e3918bc517b20714355807b042a1a34140824d04ea08ac0118ec9176e01d477280e114b93b9613a86ab00f63a4c20d8ea3019e06cc6154a5d84b2014c05c86db0d660c6c38282ad03f11c8e3558215048a09245f58bf900ee095c3918193036606bc6158b9f1d46014407080b90db61acc3828a5d17b23b8e7598ee1855a0c6a76bc279063d3a2e745870094bb09e40e78a5d040d3b1e0ce812c8e471c8c76b8b568e470c7c13c8bd906361aac10a824917f209145f581c904ae0ab476387229daf1aac0228e9300c93b2e3d287008d571aac0618ee28d572dc410a8edd01aa09bc039868d0d562fac1288ed71dc606cc0d781ab18562e7c5db817d1d96052c0a38ee09d9703ec0288ea31d6e3b2c05c825f17b2081c156812d0dca1abc377854102c93b8e10a8ed31db93b865c28b570092395a76bc2151dba09bc18f8b71042a008c7648bb702fa1aac5f5868d04a2073c5ec825f00a6009c06a8eb700e61a0406581b3035e0f946158b9f183e3a8c07d84f71dad3b7e3d386ee8d572dc410a8edd01aa3adc1378073045a1a04120822b178a008c01380351d922edc0be80890d961aac376831f019606cc0d783e518562e7c60f80fb09ee059276ec68d049e094c03f82751db13a4e05e8e929db7094c76cc1d104553b5e0b28ed581721bbc3d386d89da709bc18f4215842a3002765c0fb00a23b2a768c6811d9f01f40b94ea79d4e05f403d8b709d9b03ec05c8ecb8db21b6c35786b30dde1b9c0b2853f025d3b260d58e8e9d8f014c0fc87010d561b0406e8eb71d8e052c00180589d8f014c0a5812d03f23b0637487890e0d3aee09680591d531b8c745c7a50d81085674582151c7e2fac347831f017a030c0d5828d17f208bc1198bc516e20a84022818b01393a2e18d82c1173e085471f8beb017e09bc5fc822f04662f145b882a1008a2e140328b570292226410988aa9c7f01fc75d47f987fa0f8a3fbc0811c7d0c7635b8708842b1a044d38215036606ac6158bb7042f13dc7504215935a26743fd8ebb17d6085410b8e8b063a175c2b887f70ff21a044d38ea906060c6c18f82ad017e09e41378bd917f207e438286b30db63b0405c80d701ba2dc4762cb571d8700ec0324ec19d460f3c35385cb0f761e063d687809d7f0b0409e4ebd8e1202e435b86de9d631a047584ebb84ea089a75cc2c106350efe1df806a9d53064c754831e9d6f064c3408195032e2edc5cf8eb580fa3ac2759c1c903f13aa60c98681018a03347598ea88e471c8c5cf4eb38d0206940d08b9f176e3ac608481769d5f0a0c756c0b90e2a3aae3d286d69d53155c6154ea782f205ec0be8b8516e23a96021809c9d471a042118ea19ca6307a745ce8b06353a7e74d8bc49d3b02f405f83229d37073c1034e9985be19e274bc2791d2b073c1044e93817e0c7a748c0411c5d3a3e3408e8d80fa05da745ca5d0d1a1a2c31b862f0b2216c42aa86109c2b193470a4a5d857e3002391c2c118010c763408a5d0a8230ac0d98723019a155a18dc31d01920c6a744c0cb063d3a0e1af8a638a6a1232391c1b314c60c8a35ec6bd0e4539e60ec81db0c851aee27086768cdb11cc3ab866d0d761e82531ce8314c639e426b88bc9cf3191473c83030a7a1afe3cb86bf0f6e3a1e32686a49cc7398c3924e839d0639a2742c293054939a60d98e69063d3a0e2518e809cff197c73f4e818cbe1aa473fc2df0cf539f6066831e9cf71aa433b4e798c9a19b273bce45005139d635f87b71cdd39ce0e8804503e939c622d84dd1cd539be32c86a49cdb116c29b8e6b8246123a38fc7b90e3d39a606685589ccf15ac3a887ad0ed13996322866c8ea71e743a9475d8f721d72731c7b90f2d1ae635c8721056d1d663dc87589cc3077c13b8224844709d41114e5f84e6089272ec5910d2a123225bc649096e11542384e5b802e00941ba4e59895e12a40894e5781da019272ac33d07bd394e0408431067a0f92728c2851c9f1c043d287148aa712bc2a94e4d872219841c74e4b8f121ba2724c0c70051391e34487730f3a1eba722c1d303aa190a721c66108620e42720c431071d38fe21983e49c7b10ec0674e3b820e11b271cc6310c7a12c271bc65b0cf938d6076806887bf020421883de9c672d3427b8b528aab10ac1d78335072115462aa80cb0aa138c621583b7072138be07783bd00cd38b621583b7071d38ae344832b0f561eb439b4e2983e607ac0144e278ca6135c3364e258a721a5a711c7b90f51388613b82269c3f191433585871c3b1e643b8c7ad0ee1386e3208633035206ac16b4e198c82047c1524e038b5a380a70bc51b09f938563358e138d4638463cb8e0f8f721eda706c6450ca213143364e0b8c8a194c3364e0988be11840144e0785220c14702c2f705e1380e0eb8273041d380628d853f08b213ea334c6450cd1) (ReplayFast.packedGroup 6 0x3f1e78c80b89f8b1e9c7e1c6d901713f0613886109f7f03e407b8ba317522e2a7decbdb05da2fba7ddc07f1f493e5603f824104513d1e7a381c09ddb073c7764b999f2a2e62367cf3f0d9d3ee607d812c9f6f146c22c853f09f93ed60d58ed29f1f19147c74fb38bfa1a2c3468fb282e701f4347868104da0a3405e80e902e63a3c08181909f6710ac3084fb184da0a327d7c2f706120caa7d6c26b04553eae3dd87278f5a1c9a3a6c04f01b6065c0e0812d1dde1be236ac74d0e6a1b527d4c0e904920a32793c07b01d209247934fa783c60aa27d2c1d704e608aa7d1c69f173d3e8613682069f3f19ac7cec6890f321eb43d54f9b807e0aa27ccc01700763e5e0c881749f2b05340aa8b3a97332e640a58b509f2702f4774466d8c8a115c268851d0cd93e461368e9a9f1f19343354f8d8f761d7e3d6875e9f173bbc387479b8f3a1e6a7c4c6df01713e1e5d58ba917253e163ad876d0f7d3e0e4f181bf11551d463d687509f0303b47744f7984562f7a7bbcf791eed3dfe5178309147d3df67bc8aa49ef71a7c5da4f79862a0c245464f77861a29ea38bc21f0e1e1c343ca87a70e0a1c5c7baceb3061a0a1a7b9c6570a861a927b8cc07084a304a7b7c07d0452089c01180c91d1d3db61d2803300b92ea60d48ba89ed301f43408f689ed701f4340802d005e2d9c5bf8f698206060c0ba4f6785220c541794ee58046005c0fa82a881af0a0431b862f01ae30045be85b11dc93c2e5d285c7175d38ce7198b3c8a93057c2a48bb481af09f418f827d01ae032c0d786010b5a3c2a7b2c42f019d3d8612b8259178d3c7621d855694bb108c79e49a384fa255e0d5831e81af0a044ab80d704fa22544d18f1d03563b241918ba9002e0afc52e8b8b02962d0278ec681134e2674347818b127205744d68f1d01ce3c5a4d1c9570502035c44a8681134e267413e868f1d4a268c01e80431e3a06340ae893893471a044d3899d12ae0a0406b827d112a3a9452e8f1d02ba268c49c4f1d97462cf415f814b064606bc5c34ea582063b224d1c28112ae035c08a88950d02269c2f783030c5e048c4d186490a3a115c75284730eae1db43df85410d4d3a9625984d11cf626ba5bac0bd01863a924d6c9ad16b605ec5af49ad830205f45ba495792ae3d847ab8e3f05021a3c31c8a5d002e00ec01e80411d92063424980e1112a3be471f89ad1272268c08b8b7894bb1a2c346806501de186a4abcf611eae38fc0708957002e3b2477c8ebf14b9255e4ab8f1d1d7f06bc75f4f1d9c7e255c7648ef91eae03847b08a5d935a2d0c5c6814b112926b613e825900a6072452e841b0c02166c7288f0c92af3d5c13e80e11ec209640fb80531c7e1a0431d8639003a00947b280bd019606bc0d9860107ca166c7b381ab013a3be408982a112ae1a044d389ad1e620f3c78e4f678c7618e40b5811902253d967ab8f6384fa0c7a7b0cf5704fa064c18f4f5f832e2e527aec197032a2e1a7adc193032a065c5d28ba917193d667298f1c9eaf0a0479a4f558d02394c5f04ee380a609747714f5380fe09d411581c314b93d46016808a9e9f1e543824f4d971a2de45a18f4b829204b27a3c6f91e7f1e543624f338d02394c5a646b380a63cca06bceb916fa3c2406b8b8b032e1aca784c07100ea01dc5d18bc703563c2206bc0d101ad1ace5be8b8b00a2300479f825d01721b6c35986e71e8e052c0a3814d16822ddc5e98f49807a0ee40354f479e720144340812f092e15442a18bd49e8b171c5e74f4381ce01927a0c14b03813cfe34084251e7b394c5e74f3b80a202e4782813481af037406b8b411d862d8279cc0f501f63ce2392c7b90e493ce67648ba29e6f1a047294eeb8e1a3bac1424f358d1a1a2c3094f33805e0162798cead05093cbe1568eb29c4718b43448e230f213cb635287b78d12388c3db4f2b8aa63082794c0eb1e4f011404e4f2380f23c8c02981af0aa62f9c0d080b90db61acc18d8705055a07fa791c0d101ca037406b8be316863c8c5b146af845a01e402986d90db61abc35986ef0e7e1c140ff81fb055a00340088e9d064605941e980c502f20f9c04380a316c53c963d3870c9e4700ec790c3b700cd3c0e78187049e3f014c7864553886e154a78ecbcf169a3c3406e8e509e3706540be80b901163c6636b87a50d953c5e03d803b01393c560338f138d1e00ec01e818e8ff310a43fc4f118db602e2787c1c304553c360e481fa8ff301ec34087f89e1718ec31782d90635154e34085529e133a3c13a8eff804608aa762c27504553ac6340842517db394c5f84ba980fa3ac25becec51dba38fc3918bdd18021c8c13c807717da0c6c18f82ad059e02f40c981b303562e445d48eff028e019401e8b7c9e0f394c5d74f0180b2000c0964eeb8f4e1c5a5f6c72317d93ba601e80649dcf020421480ce92af1a3c0c6868116c62eec5d28be117ce08f40be84f712ad3b1613c8ee9039e3bac774827918023b9c76b8193036606bc0d5831b055a3b1238ec71d01713bbe3ca86e69d8b01ec7628bed1e0201140324ba984ba2e445d4805101f603840968eef1e0b1b9c781c7950db53c0677c8b911dff2d1c028825d01ba2ea4777814b01f61c7636e8e4b02591ade35b871c9dfb3bf45da81a5170d3bf60ce81a117353bee2e38b949df301d403b8ba49def2e940ce8b8c9deb)) (q (ReplayFast.packedGroup 6 0x125c2a8430b860e0ab418d830d17950c1e0a580db025207dc0c9804f060e07f45d180751f721b8c37487a50f121b0436e830b01723cf45dc8f618062016279ec0db017a030c0278059005600b45b08f27013a2f241228f60977b00b47df430b8d0218ec3178a5d17aa06cc16e8bcb1fde3ddc1e78f3c83fb052c06d81f703263f441858ba703fa2e847ca8ba504be3aea0fec14b01b607dc0c980cb0192013c0e28ebb1e02099c3b38bb70e1207f2185c1931fa20c2c0a580db009e3ee437187a50d822ef45b2802d00b13f460a580db04b23aea5dec04f0296064c7dc86e90f121c1c37187a50d82036c06580c9177a3aec02c8267000a00c47d181fd83fa166c3004fbf82fa02227d1cbeb1f2a2f125dec04f0296064c7dc86e90f121c4438386dd00ea036c06580bd0192072412f80b90402166c1468601045a086c10c8fd10be60bb40d98c12860f0c1c34781f7031a0c2e027814b03260c2c7dc86e30f4a1b0437487890e0e052c06d8193019603240278ebb00b2096412f8267000a00c45de81fd0486166c3008bea8617052c06d81f70326032475d825904be2e9c1218ba4860f07dc0bc814b01b604a40c9804f0d022e8c03a80fb1f721ba437387890f2a1b74378816302ca3cf403a81930c7618bc27b8bd503660b745e58f77060e0f3c05c41f78326032c06480c30d0218ec3178ba9035606b40fb8fa306163f6c16e80db17962f548039009178e3dbc115822d0046009c0ba83e502f22f3c03c8fbf06523fbc5e48fed04861e245b086d101113efe0a5900701b607043a686fb1f7e1e245bb86d11ed202245b04fdb819603247dd8fdb201a400c7f8500d80ee01cc03c8b6317c21fe48084ff19fb63eec0d58193009e40345ef80db20263fc405c50139f7609a412d8beb17b6182c808c56517c53fc67d1814b1fe23f6a806cfa30296036c0d5900d201e3f6c0c9804f1fe202e2807c26104ae2fba806cfdb0356064c02780db1fe202e413082631826402e3058ff98aca30227f8c30b1f46064c02786db0f2a1b9c7f84fdb9f760c2c7d181ad0356064c05e80c90186013c3408c0f17ce036c0a5807704c23fe405c86d70db61e943ca86cb0dea1b9c7ed812d065203d400180f717ee05d45c1828d02f23da4116808916d93fe60d686810ded0c2e7d181f7035a06ac0c98681055a0c2c5ea8c0f1f762f9c03b82611ff22f0c77986f78dee3fa67298c1a8def032c06484251fb230aa366c5c718350c2e7d181f70356064c06580c90186013c3408fe901b62f2c0a58a5d200e40245e38f6f045608b4011802702ea0f940bc8bcf00f20c2c3d386cd01122d841218bc90652096c757430b8db21bdc05c830b038140260fb900714ba3e8c0a581ab1796036c0c9804f00ee09847785007805a00bc5b08f6916ed40160278033074a016a52ec68114b93fa606580c91fd2400e2138fd91d4540061348bea9fff036c05c4ffd86520a1a7fdc6811ca62f027f4cfe91f760ab47d181ab0326032c06480c3009e1a041038023004e05d41f28179180e2f8406d814b00ee098405c86d70f4a1bd418681c09fd33eec1568fa31f0606ac0c980791fd2171c5ef82691ff22eee7798bba9ff3032474d4fe9855a3fa47fc85ad1d3f0ab40648e9e9ff3032c064820f0c02073c5e24fe980f23eec7d181ab0326032c0648fd918262fac1308ef29f472ea40d68b9b03562e4c0fb8b8b1f463f8606580c91fb316b43004f6b8c1615945cb41f7835a06ac5d481930192013c7ec8f6b17262e6c06d82651fba07dc7f080b90db61e543828f0f8192030c75981f91e1e2e320fbcba903563dac5c9826501b63f6431d862f03ee0b740278b8f065220847f44ff382963aee0278f010ece1c240fc800d000a3aea7b5cfd9035a064c06480c3009e3dac13280db1fe6052c78087670e123acc0fc8ff79e1e2f9a780c04f0d921bac7804ff5884e3a8a7f9c5411fe53c0e78181fe9fe73f645d481ab0c7618bc0fb82dd0d0226e27b5cfd9035606b40c9804f1ed6303c06d814b00b21b043d286e31fe3150c0994fef8d020c2453a4fed8dd2064c027814b0a7e04ca7f1c7890e613f6e0c980c3009e1a040a5812d038203d47ed4fd99fb206ac5d4804f1726036c1328fe31fa60ca47f48feb862a20b27f4cba903562e4c19481ad17363f740c98fe581721b5c3d28715050d3f8e5d481ad17363f740d58b9304ca036c7c1819301960324061804f0d023f8405c86d70f4a1b2c7f18b5d005a3f940a88b73020605d40bc808b01120f9c11683e31ede2e545c683ed0b8e3f9e5cb860b173d3f965d48fe316ba00b40d68b9b1fba06ac5c9826501b6064c02780c91fc23bc27f1cba9035a2e6c7ee81ab1726099406d8193009e03247f080b90dae1e943608f6916e600bc0a880589fc301dc0398b8d1fbf090c5ae4fdd8d02108c7298b949fb306ac06480c3009e1a041588f6b01b6052c02c86c10d861e943d386d70d9a3f64057825904be2fbc5ef8f6f048608ac1168b67004602247edc17902e93f660d580db035a303c0c9804f0d02394c60380791faf108c05c4fd588463cdc6034fd397de0ac45c74fd184be072403b86dd0e0e02e4100859b0be618047518c2a9f9f3ddc5524fcd82020a927e5c7670e252ef65de8bdb1db301fc76c4fc984e218027cac1d11f29090e03d8243044d) (ReplayFast.packedGroup 6 0x72410c822d1d4e085c0b342e781b61b4c0d785f303ee1a041738bd5181e2ed45de8be705da3ce47bbc4251fd13ce65de8be7039207dc5da80750326013c34080b90db21e9c386821f179b171c7f44bbd83ee2ed403a819301960324061804f0d0208ac01381c303a20f945e18c1b006210945e642e781b61b4c5de82e71e72109c0c9804f00ea02e436b87a50e2a06bc34f80c901862f7c5f78227045a0a1279cc6d3035e07dc34f8baa85cf1b4c0d78bbd084e07dc0c9807705ce2e8c5d58ba706523ce25dec42701b607dc3408bbd1f062e8c7bb8e531e153dde0fb819301960324061804f0456090c01381c316be01cc0168bcd81723f9436b859b0f4a1b045e64bbd884e036c0c9804f00ea02e417386d70f4a1b2c36981af0d3e01d406480c317be089c121822d177a2d9a7b5c69f17bd0b9e21380db0326013c03a80b90db21e9c39f870d0dde1b4c0d786811ca601d421381930d021a7c5e58f511666301c27b817f8b8e2af410d83d707b20b9c177869902fd0ace15982af1c452e762e38abc8da717cc03081f7032603240278b8717162e6c03a8f0f1fba1b4c5c68f6b173e099c5ce8fe501ba034c7ef8b8e973b16745ce4f6b80c207dc5c385f31736032c0648b8b1fba3c3c03a8193009e18042cd8f771fca09647b58b8e9fcb3af40fd46d380c217cc5cd8fdd17163c3c0fb8b8700ea064c06580c9009e097c3698b9f0c02166c0fd87090ece1b7c05c8f7781ba037c5c7860b172d1b4e0308b8b04be17cc5cd8fdd1e1e07dc5c380751656064c02786811e6e2e5427b85c7157a1a6417382ef01b602e436c87a70dde1c3439f821b07ae0f640bfc5e1001e0cc41998e2302fe05922f9c06103622e2c0d98b930c7618bc16e85f31eee0c1c78781f7170e01d413280db0326013c36987090ece1b7c05c83cf1e6e2e52369c265061a07e22f9c06103622e2c78781f7170e01d40d98b9304ca036c31d862f05ba064c06580c9009e1a0436981fb0b3617cc3008b8f173e394c5ca842501721b5c36c87a50f4e1b2c3868fe5171a0bb42e3821e8be73c3c0fb8b8700ea036c5c98193009e3df47848b9f0be63ce2787c0c90186070c0e4822b17191b4e0278061036206cc5c981f7170e2e2c06d8f0f04ca1c043d287150da60a1c7e946d38362018406d81f7170e01d45c581b3172609940c9804f0e121d9c36f80b90e0a1e5438786d30d023f945c681c905da087c2fa8b9f0c162e5c729841d17293f960fb81b1170e01d406d80c90186089c121822d177a2d72787c07504ca064c06580c901861a0478787090e021c143b387a50f2a1b7c38a872f01720c5c1768b8d0456089c013822d07ca0a0c5ca8b8f084a10747f34fdb81960324300859b1c9e07fa7dfc54114e93d862e38bde9e73099c02780dd1fc93c2612c80cb019218042cd81fb1c9f393c1434bcd87220e6402e4a878246124a539c30913611d36116821886170c345394307861a3fba0fec681150e0c5454f406186163b840308307061607f40d98bd514ba3ce478481f71746052c06d81930192013c7dc874d0dd205f43c48b610dba090c05c8bc70aca098c5e8860b17b1018618581b303fa2f5479c814b01b6064c027868b0d1a2f5c30d8f6100c201648028399075a00ac016802f179a2f4c5b08b77080e0cd424483749ec31b043d286e30a8604ba0fecee103f91b460278f6086171b4418581fc8da30c2c09481f7036a0c1c0a580db032603240278ba3179603ec7dc86d10e9a1b9c5b0817902f61e545bb872f16ea3efc5e3826106270bb418b430b825207dc0da83070296036c064830b17462f2c3688b61062605e40bd8b7716ea3efc5e382ed11ad3efe116804f048609145e48bb904b600c414180591ef33cfc38c43138da22d840fb8ba3060e052c06d81930192030c02781c11d561bec18982ed0f122f1c38d8227048608b41418bc88da307dc5d18075060e052c06d81930192030c027817d03823aac37d82ed0f122f1c3688227045a00b40444eab81f601d47f68162861704a40fb81b50296036c0c9804f0d020ac45d580fb061605e47ed81c0861707dc1588bab00ea036c0948193017a030c0278c0d1ef230247df802b005a00c40198b67177e300c04e809f1e4e08b41ff8fd3180e096420e8eae860f052c06d812903ee064c05e80c3009e0c1c156831b06160ac45d58075200630347bc8c091f7e00ac016803100662d9c5df8c03013e3c9c1ff8fd3180e096420e8eab00c13efe0fb8bab01f604a40da814b01b6064c02786811f7d3de660681f7175603ec09481b50296036c0c9804f0d023de47dfc05b0d821e943718fbe9ef302f4061802b005a00cc5b3901718053d4606480c3038607247bc4c0d825207dc0da8681073240446048f5118060e8c60684a30aa140461d4901120253d460fb8bab01f601d409481b50296036c0c980cb017a013c80a812f0dc61e94365901908a20f9c2038f5116cd406605e80c302f605f45bf8b670086405e203809ea02b1a0479e4fdb9fb61be2809c39901960e7c6019009866a0e3a801c68f03ee0634156831b05622eac07d8129036a052c0c9804f0d02154424b812f0dc61e943609003201240462518c0ca0130e6406580bd0ad230241d18451080e300a801c14b01b63fc602780609fdb1a043788fdb8f2a1b9c7dfc12f1e7b))) (q (q (ReplayFast.packedGroup 6 0x1bbc386873f1d4e394c5dd80fb02d20bb46038c0d02964064003805a97772e4c5ca8ff720312e4610b80c90196018437b81b30dfa06c47dd8ee117751bde0308fbb0dee085c06480cb0dfa3004131872317b91bde10b80610dee05840fb8fbb1df2064c02780b91fc21c8c0d78c0103ee01847dd8ef90326013c05c86d90f4e1cfc0b086811ff6394c5c8800f01f640645ca4b919ff61a0472981f700c23eec77c8193009e02e436d87950dce1b643d3873f0dae1e9436081611722408c0a58497202240645fd50118196013c1968007071e0e6402d4ffb80c23eec5ee4fe18db21e9c39f870d0dde3be40c986811fc2059c0b2800f1e7a0bb46098e532032301a7f0c193017a030c34081791e7a3a9c7f08e5302f605f46038b7f16ce171c02183d707ce027a7f0c68105da2af472986cd8d3e1b32753cc131d4e0bb41168169001a086279ecb8917bd1b8637080b89df71a7c60d4bcd8a420bb42e384f709f23fdc10e821f07aa2cd434d8301203d1d365cd84f717290f1e61584f71d4105860308193019603243408bcd036606c41e386fd02c21d347298fd917833dc41768bc11d572e7c2128b949783013c808474d9f763f6477046fd8dfa09841318fd918251bf67dd8bdf1fb240020b0c3c7179a06c40fb80611f763be40c980cb0192013c34080b90db21e9c377870d1ca63f64362816102c6003407d821f1df62e7a0b0cbcd078e1b1436d87950dce06cc29e81930d0205841768fe08d8b1b6c3ca86e70dae1e9437a81b300c23eec7558bde878f2f340d8874d042e01847dd8ee1016e056c0ae81790dfa07dc77c8193019602f4027817b02fa0f1c2128f37172a2e045b4814b1e4e2dd45e0822d0062071c10c870f0f2a1ac436286e70026016c811832d0732125c1c743c782fa02dc0ad815d1d423a9c5b8841d079e0f1c116824918462ad410e8bc51d6e1c3c3ca86b09dc33d542128bea8e9b2f340d980611f76085c3a68b73a00240923a6cbcd03ee01847dd8ef90326013c05c86d90db61e9c3ca870d0dce056c0ae817903621bf40fb80611f763be40c9868102f605f479e8b7316ba3c9c3a64bbb83ee01847dd8ef90326013c05c86db0f2a1b9c36b87a50dea1bf45ef8b8d17d640547938bba979b07dc0308fbb1df2064c02790270dee2f340da82171802098c05c86db0f2a1b9c7fd8ee117353fee7fd80611f76409c0fb8bcd036a085c60082630dee3be40c9868109ee394c5ca814b1d993fee0fb80611f763be437b8193009e409c5e681b5042e300413180b90db21e9c386868102f20574817815d02f207dc0308fbb1df21bf437b8193009e409c5e681b5042e300413180b90db21e9c386868109ee394c0bd817d17022da47938b75045a3fea5e6c0610dee3eec81381f71df2064c0278681035e40a41768261017240b436c87a70dde1c3410b8163001a087c8158bcd18551bde06580c90d023f647fa86f6a05b05e40308fbb204e06bc814826105da07dc77c8193009e1a0405c86d90f4e1c3410b902d185640be729817b02fa306c5c18b6d0b8e2dd4116821ca05b40a4815c4f70d3e3a863408ea0a0531a046078e5309ee301a813cf5509ee2f9a812cbdf04c6304a7f0cfe11e7b3cf48114ee182963b847dc4ffb83ee01847dd8ef9043208740e38bc50b8e3fea5c4cfe717d51d365c68b5d17122dd40e3874ca047013c0a5812ea04302f4064828ca03f07340e585e11c4540760308fbb03ee406e7c18f0b176d40662e383d8a02f0bac1728e229d5707dc0308fbb174a064c0278eaaa02b01847dd81f7174a064c0278b6302fa1a7c5f38eab83622e340a58fb91d560c140e0500184c24002809c2ad040d40460a58eaa97ff1c8c5ff50038602388a7fbc26105da003c008816907a2087a7f6c69f17ed3f9e34f8be69fc3303c0d88b929e731b5c05c47f98ff2301a5dec32905da288a37ec68b0d1a085c30946d3a01e096c5ef45f381723cc436b87a50e2a3ff45ef822f177d085e7f0806183ee064c02785f30da606bc5de806117462f2c5ea8a5d00ea036c05c86d70f4a1c5410b8ffd1791085e03085f317aa1bf410b4061977a032c06482170c02166c2f981f70186013c0308f39176a01d406d8fed1fee2fdc1948f09038607247f34ff78d02182c6108fef9ca6107460d4fed832602e436d87950e0a03240618fe51e1a3fda7f3c22b17cd3ce65de80cb0192085c300859b03ee064c061804f0d023ce406d8f511fbe08ac01381c307ca3f9403c8bae9fbf3be45d28fdd83923f927a8c68108463c1a79cc07500c22ef406580c9042e18042cd81930186013c34080db1ca63ce40e1800d039208ac7aa842309ee02e436c86db0f4e1e54377870502d20c540ff4f399fca07ec20f84230e0230643d2860b0e2a3ff45f84061977a032c06482170c02166c36981af0be601840c9804f1f0e3d44607807501b63f547f24ea39ca6301a5dec2170da606bc2f98bbd04ca0964607900b17dd2ef610b86d3035e17cc5e58bd504b62f2437ec60b0aca2f4210bc6d3035e085c173c2e704ce09a45e542e797b20994609421781b61b4c0d785f303ee064c06480c3009e0b9c5ec8bb7182630ac751807501721b5c3d286fd042e2fac1158227038607441168bc50062079210bc1f7176e01d40c9804f1d4602e436c87a70e1a1bbc05e868105da) (ReplayFast.packedGroup 6 0x1b1620d815900ea013c340819f08720b9c05c86d90f4e1cfc729901f0d8a4044815d0191df5404634f8c1b17ce0f4c0ad83ed16d91b1602781590872106c03a819f05ce02e480f80610db21e9c37790250d8a0ea41cc86db0f2a1c14196800f002205a41769011092e0e4c813c59b062a0802808c41b019a031c10e869f17362f9c612822b094e404280fc6d90f4e1c34377819f00ea3a842cf8ff7203d40965ea869f17b11b163408e530db21e9c39f90150d8a407e36c87a70e7e1bbc0cf841b0182031c0ac80751d42167c1e982ed07ce0fa41f68167182e2dc40bc8047013d1b160cf841b019a031c0ac80750d3e1b1460d901917cd405636c87a70dde1b5c3d286c1033e405280ec565185540560ac8075009e001c007805b03720592808c023027d3fee2b28bd49fc303ec8114f2b81723c14097415982b21a040308f2b0aad3f76345868d0c2d3ee60748e4e9f4b1a047d1c08107c93cae0ac843b085a3ade345868d0c213aae12e826717913a9e15885c714f5393e13680ce96d72dac0ad8be283971bbc386873f03952cb613d8fd896531a04030841b0aad1bf67958b968487013c37b421d833e01d412141cd809e1bf20e5c2ed04c2067c03a84f909e63fdc2e383d5043e211c10e83e70bc200340e381cd039608b434d816302f20c040438e2316522cb402280a4982b10b421d8c22982701845ffc6810aad2f4e030804f0d02154c21b8b8b0ab603ec24b84a3025e053c5e94bf5809e3f4c5fa8b8f029e04ca5fdc681179b10dc2ab4bc384d201d40cf80610d022f1c2a98437171a156c07d82b10b43125c79d459f8db61e543828beb00fe3e945ec830305ce01840278fa304d6071411581f900460ab4158813d173d0abe03082ae8a930ac475d43cb84b609945e443258d161a3413b81610c350abe3408f1c848703ec1588f3a82b31a0472980db02b1056e135824282b305642a08c2b183610940ad8c0f04622f9c2e382af17fe2f52157c1590a8230ac1188be700ea055c11f8bf71dc615244e8423f80c23b4a118c0610d55056e0ac85411856109403a804f033e09a405c86d90f4e1bbc386873f02b63eec5f385c705da2f3410f800d02c5056e0ac85411856109403a819f009e09a405c86d90f4e1c345ea815b17ce171c17681c9043d056e2a08bd502b230ac2128075033e013c13480b909e613e40ad8bf700fe09a405c86db0f2a1c1436b87a50e2a2cd41438f31064a08b411481c303a23f940fc8bc30b42167c157823f1c45056e03f86d90f4e1ab436b87a50d96150403a804f04d6090c113822b16da08b40e1802d046202241e5815b00251c5e04087168ff30cdc07484188e2f10a407880ce8567300460942358b0207d2118c02d0119057e34f8c1e82b31a04729854102be01d40278c1b02b208c412a827104f609f413b8bf717aa303c5f380dd0392067c11a83cf0e2d08d602780b91fca1b5c2cd87a50aaa1b0460a8f6d185108c60ac842f0a82306c0af807500c2182c5fb816117ce065412b80dd0c02166c0278fd917aa07247868fe50e0a0f3c3ca870f043d05662a08c1b09e613e459a815f00ea013c61080df083a056412a827104f609f413b8bf717aa303c5f381c9033e02e436c86db0f4e1e5438687051e62087c75982350462172415941598a82306c610841d00c210e40ac8be717f6067c3fc4bfb8c02166c2a08c1b083a037c03a804f1fb22f5412f8fdc82b3150461080df02be01d4030804f0d1a01fc7d2822704562f5411681d1019e0a2c5fb825304b23cc4047815912792f767278eb28d8b013c7d2822b17aa074413286c517851ac635880b897831e943a28440977b1a2c346861a97232da41278ab984662ef20b0c68d00fe089c11580cf03a22e420afc15f02c22f0413e8ab9181d2f060308ab90ff30c7c607416182ba057c03a804f0ff22f0421e8bdd04aa09c413e827702c22f7c7ea8bef01a600b41198fc701112f765e0842f00c21a045fd808117ba0f8a5fdc7f909ee018418f8c0697831fe45e0827d20512f063468bc101021a0421a83e30d1e0f9419b8bfb08313a7e11780d697831fe427b80611ec6301a55cc07500c21a341768be700fe3e9413b8227157208ac5ea8c1b038607441328e9f1782308274fc04f01be10747f28c0d8b3610e43004bfb80c21a2c06780e90c352f7622680ce8ff313dc0af807500c21a34176902700fe3e9413b82270456070c0e88ab90ff22f0621580cf0c162e460758252957301fc13b822b004e1a0421a83e48ff3013c60c8bcf0872037c20f82650dfb180437bc59b1fc91b1605c80310d631b6c79f805c8793150c55c42179df6307a0b0cc0f18122d9c27b87f880c3036c03080cb01921a040b08e531fb240720fbcb9f182603ec176816882c305840fb80611f763be40c980cb0192013c34086f7036606c437e82170792394c35886c50dde1e9c36c8bc101711b160b2816701f60bb45c946b18192032c03081b30dfa07dc7dd8ef90326013c77086c501710f2610b86f7036206cc0b081f700c23eec77c8193009e1a040bc8b9117ba394c7558f7101f60bb455e81690bea1bc4750879502fa052c20e83c90d621b9c5b88fb918462acc75b8e9e97bb05e45c882170192032c03086f703661bf40d8816103ee3eec77c8193017a013c34080b90dae1b643d287a70d82)) (q (ReplayFast.packedGroup 6 0x30245e582b31ca6301c78690190b360cbc0e6c555180505860ac82e70d020bb455e8f3702c23d145ec4161832a01d40ac82ed02d203d4030804f1d663c341568c17027a07da003cf03032a01d40278bb905ce02e436c87a70e7e1b5c3d286c101fa03fc0ac80610d02001c60481cd17962f7c7298161180e02fc5988555180600cc197805d07a60e641f38450966301fc2cd8f6a800f065403a804f17720b9c05c86db0f2a1b9c0038bd917a63f82003c19500ea013c5dc82e701721b5c3d2871501fa03fc0ac8fdd178601fc5988f77019a166c0038c178d0217c455e8309050d001e07e8075009e02e436b87a50d823a84003855500ba305c1cc83a3072a40746134bc3977205645f58bc320053dde03f80b90dae1e9438a83eb1fca0ab40e18307045208b41414b3180fe2cc407e4f6d81d602727b5cfe51823070c114822d1e612cc61158b31044d2ee60ca80ff00ea013c7b5900f01721b5c3d286c11eee2ee45e581c9048615546018f6d18212ee603a804f01721b643d3870d0dde03f40ac868105da20f40b48167001a05e410c822d046608bc5dc8f75809e02e436d87950e0a1b5c3d287151ee93dde781819500ea013c07f8f6b201e02e436d87950e0a1b5c3d2871501fa05645e88c091d660ab418382869ed710e407f80611ed60c945ef4f6b832a03f403a804f04b63ca605c86d70f4a1c547fe4bb996c23ca45dc4b31838608b47bb40fd9e0603fc0ac80610d022fcc07e8b3117f22fb42158bf517b6171c5054bf584ea0582598c0fd1e0603fc5f9807500c2013c217827d02c20c8c3008bdb055a166c7ec8bc91826097c5fb81a107d503f607f80fd1e062fcc7b5842d182503f607f8f0317e610bc5968f0301fe2fcc2178bef033e2cc40ac807500c2013c34083cb179202e436c86db0f4e1e54377870d0e7e1b9c5f6832517ea2f6c7de80fd17ed407e17682b114e92fb63408beca03b125c253821d173d001e03a804f01721b643d3873f0dde056401580070006001401683d302ca3ddc5b883e702f208b40524fed844e2f7a7f0c69f17a93dde03a804f01721b6c3ca870502b23abc0fc82ad060d2fd603086810ab612bc24b84a317e93dae5f78f619fda2fe2781c43d1d5703fc5de421585ce3aac10a40ff81fe09b4030831f1e0603fc1368fbb02b201848088fd91fc23ddc7b08f6a9fc3302415980f10e2e3f840674f618d023d827b5cf6b17d5404621b84391fee0734801c69f17393fde21c842b18453fbe2158be29ec30bb441e869f019e03c46114f039ec23c0c07f80610aca2cb47bb8bfb181d3f863668c069eef3eec0ac80610d02155c5ce4be5892e013c25784a3171a2f9407d814f025d2e763408be71856394c1768b9d18353dc629e869f2039218e1f6886287931a041e44f6181fe0184136831e9e0710e421e8eb69667067c0d08c0e81ff018476980fe90e3106c5ff8b6e8b3f191470a43eb9e0602e20bfc25f1d6503fe34083eb01fe30240bf860b1ca63dc20bfc3eb01fe302403a8061009e1a040bf8c0f085a0654305855b05ce125c05c86db0aa61e545c986e71fc105fe1f580ff181203c45998bcb02b201d4030804f0d0206842cf860b05ce0acc05c86d90f4e1bbc386873f1ca6301c36680cf04d62f7c0e4817e8d9b1a0403f8f6110e1167e1f580ff039b10ac60440ff87d6018434080ff0836155c34081cd1fea3ddc61541cd8d02394c3058c210846306207fcfef033e0fac03a80ff039a40940cf807507d603fc0e682e702b21a04729859f1fee0bb43668abc9fef018434f8c2117ce03c45eb459f833e01d402780b90db21e9c39f870d0dde05643408c230b3e3a8407882ed03923fdc1e9883d02ce08641f3808702f208b40518b70839b0184138860b205e2f445f182650392073207fc3eb087210ac610869f184503f60e48ff7157a059c0b4821907a6170c2e4869d0a5a03fc07e90029fdf01845fd46998f4e1cfa1f5c3eb00c21a0434c855697af01fc13580ce8def02041f14699886e0fae0ac8075009e1a041f58b6f0d32303c5e581a11ca6301c5eb82e7056602e436b86d90f4a1e9c360873f205a0cb4008901f07321bdc1c84bd780c209c4300902f0b3630445ef83ab04be3fea5b7c681083e3fba34cc3eb0d320b9c81286811ca601d40cf804f01721b643d3873f02b22f5c1d4901116de40ac0cf807502b21b643d386ef05da05a407a806103ee309c80ac4a7027d40461cc8075033e013c05c86db0f2a1c1436c87a70dde0564196800f00220e44813816897af1a0472986d90f4e1cfc0ac8075202a2f5c815901c97af1a047298b6f8db21e9c39f815900ea40442cf469982b2018434082710c02394c2cd902f0d322dbc5ea8bd7178e0eac1768aad070a0f225b7c19f02b201d4030804f0d02099405c86d90f4e1cfc7fd83ab183a2fa41e983ed05da2dbc41e80e9019d3fee02780b90dae1e94360805d000a3f9234cc6991ff540be03f82270d8b0a2c06746998022067c03a804f04ca3f921f5c15900ea013c34080c7019a106c3628c0f166606847298439180e0b9c15980b90dae1b643d287a70d961bbc386873f205a001c007801106620ccc0b4816505f640bc5ef82ef0b8e086c1eb86990bc20fac711502f82b6089c5b3822d07da0232816d01907a62f7c1f6815b16cd407e027800700b9) (q (ReplayFast.packedGroup 6 0x2ea40308ed101b61a040bb810316fa09dc1e5804f04862f1c8038b8b16ee2f5403b814914ba3bc2121c16108720c9403e8ba900c23b4406d868102ee040c5be8277004a0f2c1f28b8304861b4a5c1c62f0d161a3431c8391072e12c41da861a8487072403b804f0b36090c78684230e122e6c5c18767056205247804b7d80c213d6345868d019e186c3478b7c87cb2de41f28b8c864b0f2c00380610d022e9c5d78ba301ba0c942ad84af09462e1c5d981a30562053c75d4325800e01841928ba500f22e9c06e8159176a3d447ba44f189ea13c47114b7d81d606423fccbcf0da72e545c083e58562052475d43e3800e0184340855702b10856340807d00c205dc0818ba916f22e3410a8bc687a7403c3698bda842b052435941cd8aca2ed20b0cf830d0208540e682b302c2171c7514161839a05841358bde839b0854030868f0d021a340e68bb91f7609b41e98b7d16d610f404083e307ca1fe47274bb98d02394c10a82e7039a3e0c030804f0d022ee403e8ba902ee0f4c07a810304d62f042ad849716de2f0c2e38bcf172a2e040e482b1029204c437487890e0e08042ce8c1c97872ea45f08b8d03462eea5b7c04f173e2fac5ec81a305622dbc37487890e0e3aca5e0c26b000e05645e0830717771a0403e806102ee040c07a8ba91f06013c03c84250b8e2f1c5bc8b8d02920ac45dd812c9783001c0ac868100fa01840bb810301ea2ea40278beb18562dbc03b8ff517771ba43c486dd1ffd2ee60038061176e2fec7bd43d38d1e1a041e94b6b800e406a0e6cf830d022dac0e68fbb1fee3fbc2e38e53085630625bec0071f0601845d88bb70e2e3c2a0e6c00716d62df40ac80cd018e0854030868105ce2ee45d48177004603d4081822b1ca607325dcc42b17612df606680c7000e3e0c0308681085a30542198bb1183205dc2e3802304562f8a0e6c0db03992dae0638215000e0184340843702b22df47dd900116d62ea40bb81031f764004003815901be106c7c1804f171201dc05c86d70f4a1b045dc85c7060f1a7c1834bb981be013c5cf8b85185a00bc0a483ab00b52df6003843702b2085417380df019a031c030868116d62ea40bb802301ea040c1158e53039b106c7c1804f039a01dc05c86db0f2a1b9c5b785c7179e2e541188b8096df013c5cf8b8504622f620e6c41b019a031c0278055039a2f1c5c68079056202e47828f4c96d7037c20d80cd018e001c7c1804f0d022edc7298f0b175e3e540ad822700f22e845af822d017200c41f68f19011921c60d18b9f172a1b362e38b8c84630ac47a54215800e0184347868104e208c43058271000e0184347868108721b3421c8061165a21c413884390c02166c10a80db000e0184027863b0c5e2fec817815903ee0b745d48ba304ca3f7a598c68f0d021a3403e807b01022d7c20a8863175d2ca61328bc6842b09c400380610d1e1a0410a8231975601f47688177020610e411842158c1609c400380610d1e1a0421c82150d9b2ec41e9c07d1da205dc08182318462033a10ac439165a1a0406d84391ca609c4300859b042a098403b800700c2013c5fd815916de02e436b87a50e8a0f4c5e78c1d07563fea1e9c0db1f060f3422083ab0aca30a210ac60b000e01843478681042a3eec5d2807d1da205dc08184391c9e08c6074819082c3001c030868117562f7c03e8160842b0854138800700c210e4300859b205e3d545f18bc717d201e420e826507562fec0ac8ffa842b034c06f8b6a839b001c0308681175e2f840b0ceff02ed05660d181a717362ea45da40ff81722f0436b400781b6056403080ff000e106c05b8161039a30045be8167042a2fd41188ee0839b03e40b0c00701fe05643408161039a059c3578007039a3fd45948c0e839b001c20d8b2d1d56058400380b5016e106c030804f00aa1a041e98fd51796303c2ad84af0946125c5c98b9901f6408c37186e90f4a1e24360870700b23c34019859b03990f4e1e9816102b21a04357c2ed07af0ca454f43d3800e106c59680ff17de001c0ac80610c7618bc5f6842317ee154c16e81f682c3001c07f815902c23fd40b382af084a2ca418341fd865207f2183c6811fd10abe34082b30652277210ac0071fea3c0c5948c2082cf3ac45fc4161800e03fc03080fd1eaa108c1578be681fb106c192400781fe056407e800702c230045be821502ce08c602780550d02272c50585f10426171c7ac416781fe001c0b08b7d042a300407e8f0302b201d40ab8061009e1a040b3823117ea2f1c50585f11eaa3c8c77b80b90d5e3cc2118c0611cfa001a0b3c23117c5058600380f980c23d8a051c04f17b9001e07e8f0301fe056403a8061009e1a040ca80071f761b4c05c86d90f4e1bbc386873f02c20c1c07c8c090566394c60386cd0b8e40641eb800f00220f9c0b2821b02f208b41198b6701d6028a07cc6d3032a01d434082ed107a05a40b38fdd001a03e407d8179043208b4119822f1e6e0f4c5dd869f0aa62e721e9cb8516e22f140248f6c860f0584781819500ea013c07e80ff000e3eec36980b90db61e54373815900c21a045f58bdf20220c1c2ad9002860f2fac0ac8be5200507de18381fc82c3001c07f8bbd085e2cb2003cf03032a03f40ac8075009e1a045dc82e701721b5c36c86db0f4a1e9c3ca87150dde1cfc382800702c2) (ReplayFast.packedGroup 6 0x3084374c17d07da25a2371c00716a615945a746cd8d0229ec53a83cd14dd0bae0d88efa839b001c5a182ed05d5056601a8f1a810b021400386cd1679021604280070d9a2d22042c075039a021403f826b044e08b40ad8f95033e1b5c366800702b22d3236bc0f10da710ac06746cd810a01fc135817782ee08aa0acc00716ae10945a0805302b11a764ad830912b91a6e07884f1885a033a0bbc0ed02ed0ba60038b57042f1a7c5a941cd810a10e4135902e82ef00640324159800e2d045a78b3f166e099401a83ed01b202367e3808c810b02140bb8159175505de0cf819d1666154c5c940859df2001c3408177039a406c17480851692301c15980ed0b8e085c2ab83d1800e2d24340902901f20edc034803d00763c4c4d68998842f10dc10b40858c7618bc16e81610d020bb40428bcf172a307c02981c901f60ac453d869f0be2306c10084370ab61c2424b87670dd604d2042c2ed0c7618bc16e81610d020bac076808509e20f4455e83e50b8e0ac45ec43d185da0bac07680850d02155c1e844f18c7618bc16e843703ee0f4627b874d05622f52042c2ed0d02206c40f8a7514f60f3c27b83e50b8e0f4407d8bd9185610dc0e4855b092e087409a86e90dce1e243ca86b50e221bc4009821902c600ac042822d02f202745b8430792b60c344b242eb800e2d0459d8ea716ad0ba60e68bdf17d62fec7f342e5807601a2171c40f076601a2118c2eb05ca13e4279869b0b8a170471141cd8c7618bc0bb82dd000e1a3c34682710c1608c47c18bab175e2cf45d18b87176203b41588439019e01ec0e68b30847f1a7417182e909e108c60bb823108722fec30582710c7618bc16e868f0d021a3411f80ed019e01ec20a8307180e40a4604886316cd0c1e34082ed103e20f442388330e9a0f341588bce847f18ec31782dd000e1a045a08b3b169238cc80f42318c1609c431d862f05ba001c34786810d1a2d0c5ef8be1178e2e3407682b10872033c03d882b1052073620a83cd104905de0bb81cd2036154c11f80ed02c21a041838c0720520acc2e380f9076e3c54118899902fa2d9a183c55320363be4366830705da154c0948681084a171c4218abd09ee072c3d386d9017203540718b6d0dfa0edc11846cd85da154c0768681078e13d41db8f1504621ace4b7817d16e113d66158f7118450c9607180b8842f10ac10b841b02c20c946078bd5185630845ce805301c63f140e5432589ee15948084217842e301a11fc0070d022d245a68b5705da171c55e85531c650736305823f1762154c0e6423f84e205dc00384390aa608fc5a980ed019e0054003806516a508fe305823f09ee090e2b28c18847f182c11f82ed1ff108fe3058271000e1a0441e83c9019e129c0768b510ac22d3a10ac00701c62d3a0bbc177042908c601d8e34842b154c79e406f808201ba0bbc007168603b413884390c02033c00a801d00ce0e1409f416182c2098412f8bca82c32ca45ef40f998121594607406197c615945f340078d02394c0b080610d02085403e817700463b1410a8ba902c203e460080071f063d6c2e38f5e81f303e40b0421582c20184355816100c23d8c5b540079e6e05840308ed701b60584030800704aa0c7a003c21502c23e0c00385f51801001e10a841b000e01f40308ed102c23a94118827d09e908560b0823f04ea085403b807917c108567c1823102c2001c11f827504fa0f8c600804f01721b5c3d286c1042a171c7718bce847f018418f8160800f08c40038ba7175e2e8c11f841b0846304c5da423f800e2ebc03c816100c2013c05c8f530db62dac5d2879504fa1c147978322846308fc0b0c68104623a8c00382311f0e2eac340807d00c205dc0818b7f029203d4011816101b63e0c03c824317963eec5ef83d30b8e0acc13d8325032e0abe02782af01710c9620d8b2c855f013c36d87950dce404c0964243800e08c47c3819702c208c45f780071f0e2eac340807d00c205dc0818b7f0292036c35986c10f4a1b8c36b825900f203d402780b9025e106c21184970ab6303a118c6811ca63e0c12182311f762dac5d48871048608c47dd8b6b0d0201f40308177020603d4012802301b62ea47c19001009e0abc7508b9517022f84017814900ee0c942fa80b8864b013c36b86db0f4a1e5436086e700b604bc0968399092e0ab419242af848608c47dd8b6b0d0201f40308177020603d4012802302c2036c5d48f8307c64004027807907ca0abc05c8425079e2e140a4832911e50abe7c18fbb07ca013c02a86d70db61e943ca86c10dce0abc2e38b791e9a00bc0a482ad00b604bc1cc8497064b081c066838e855f1b5c3d286c1009e2e140178a5c846306640b0824305ce1b34340807d00c205dc08180db17521fe412182e702c21b347c186d30462059c21283cf055d08c67b780790d0201f40308177020603d406d8ba9009e02e436d87950dce0c941184a5d82920162192c079064908c60278b8f16f608c45e446d38d0201f40308177020603d45d48bbb16dd1b360038061176e2dac5d38baf174601e421286cd02b3068c0ac8553170d1b3606e807f000e013c05c86db0f2a1c143668b87056230440fc46cd800e01842a98f7a87cb1b345cf43e397e22f6c2e38bf8864b08b40278f30848710e4596843907c610e434080610aae058421c832500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc13b822b076e019e00c806682cf001c5a480ef17de038402982590be603f601f8f2080c3018404283cb033e01d431d862f01fa030c0648167179e2fc460f8053065203840af8c1b03620b745ca8f7d056229ac17685f505ca2f820b3c0fd017a0324061808500c2059c0d8821d044e08ac116863b0c5e0b740fb83cb033e01d4192832901c23df41e7823117160144757423180a63aba10ec63b0c5e0b741e5823103ee13cc27c819f00ea0ca40708f7d079e0f9402880b90dba1e2439882e70b8e17142e08b2f178e0ac410e8a6b0cae405a173c19f17b22fac158831284630f8c7de8fce82cf021403082311ec103f604280610796067c03a868101fa2f3c5f8832901c2059c0af8c1b0aae106c1e4416797e20ca40038b4d0d161a3413f8be105ce0bb403d80e7078e0baa07ec08500c203f40b382310d02155c345868d02b10f26029807f019a0b96113822d1d5d08c60308231011a0ba2118c68f031a1a0419482e50d3e2cd45b6817d12f62594118898085cb1a046158b7109ee05f44bd416787962f240b38bf90d3e2fdc172868116ca03541e480cd0ab6125c10e8553171d0f2603f868d1db6089a1e3c0cf02b310b430b40fd97f60562030c68b010a1a34030807f04ee08ac0e1801901fa02f419283c9000e2d04070805306523c22192c019000e1a2c34683c9168903f6346807f04ee089c11581d104a6006411683cb033e01d400380fd064a10ec06780e7078e2d12192c3cb033e01d41928f43078f001c5a080e100a60ca47574325800e2d145fb80e7019e10bc2b28bf280c302140308325179e2f840e4805317e20ca40708f08864b018405e80850c7618bc345868d02b206c416e83250dd20bb41e3803b07933c8430d43c7800e2d045a28b3b06520ac45354325810a18ec317806101960324300815903620b740fb859b0796067c03a868f0d1a093c0c6832505da0f1c1e48ab916c10f260298f0d0392014c38487050ece1e5436f870f043e0f3c07080b8878f18ec31782dd17923f4c27a8b64864b0f2c5ed8bc7171a014c19480e105623f6a030c08500c22f841768bf10d020ca478e82eb8d022a7c2a08c1a85cf2f845f8868d17210186030842f0d02155c0ac42e5800e02345a242e39c5e105a10cc6dd017105660428159011a1a3c346824f031a086417682e305ca13dc55c8b6c85cb1a041eb42e38d022d945fb817d09ee25ba10cc68117b62d8c5f3817d065213dc4bd4159800e1a045a18b451c661aba030c061178e0bb40428bc90d020ca454f84f71e3a2f52046c03b1e850186042808d07961a040ac8f1d00a6067c03a806105da072417286d90f4e1c3410c822d05c50b961728bf3184203847eb42e5883a0c92171c03b01ce01ec347868d1e2e028478a83b3081d056634786810d1a10540c68f1d0d02018417686fd09ee25bc0dd8a9e811b1a0478e86e2810b021406180c9032605645d58baf174601e4029826505c6406c5db8f9502b6089c115842517422d7c1168019006a0b9406a808c85cb001c59e83ef07da2eb47178bb085c72e8c1328053175e01e40c980cb0192030c30586011762166c20e82e502b608ac5af81c305c50b965d7860b1762107406480cb0c02166c5d18007167a064c17280d902c22d7a172c26500a63f7a171c0d91fc905660428159000e2d2405e863b00ca3e4c7cd41cd807e395a0b0c03b1cad056631d862f02c22f3c171815902c2307c175808482c3056417380850192030c347863b0c6e18bc0b082dd039a3e540ad822b031a009c17283c700ea001c3408b4116762d5c59f8b3700a60ac4212803502fa03544b18f1b079a2582172c1591d6d0736042863b0c5e058416e8159017a073475b83b705ca18ec31782dd039a1a3c0c683c905da1a742e389711f2626b234ecbd916e22e7c15884f582fa256a1e4c68117d62cbc5e38b63171a0ac40be896112b608c44b143c78b6238c20b0c159010a02f406480c30362058417483b71e2a0f1c00c803b045605da1e3c0bd00d105de3408b8905da05dc5ce869f0d6505de27b83c716da171c0be897082c302140d8815905ce064c06480c305d205dc03a806105da05846158b9d184210942e381cb01c61e9c36c88430171058634f84f482b3021431d862f0c1605645e7816105c70b745ca82b102c729cc4d94161983206c42b28c1a82b30214064860b017a030c003868f0c7618bc346815905ba05840ad822b082a00640c6816305c601945a042e385622d743fc817d060a24fa0b1c1f70d9a057434e41618c7618bc0ac82dd010a182c03a8193017a030c003868f0d1a05841e486e905da206c5c58b4117a2014407d803b083a038c05c86d90f4e1bbc0b1817905c6027a40dc0bd000e206c1588ec31675206e0e480530192032c300859b0c16064c34786810d1a1b3453d8a750402103c1e78709008e1d9c36f80b9042a0ecc71a46e9817a001c7618b4287931a3c3468415031a0f2417686cd0ff20ac45e886e916c11fe65cb86e916b90f265f18bc716c62e341f6817d0562257a0acc0850192182c05e80c303620f247ca815b045600640328075000e2d0459b8b53169e085459f805304ca108c1f68158879302140d8860b07921b8c05e8ec2879306c4305868f0196032430080bd0d1a10540c6806105da1b8c37e84f707920e1403646fd96da) (ReplayFast.packedGroup 6 0x12c237fc07920311bf60cb90228df7065c7e8405d809e017202cc04f00b1017e027805e80b7013c02d45898c8e16222c5c6470b1507e602981f8843701dc10d416580ea05920b4c07502d10226039808887ab01e41ea420180a608020fdc05303f507fe02981fe826b014409a412f80a204ba098c051026104ce0288132825b0144096408b80e6022a23bc64908ed11d6324847488e71924239421f80ee087a335c6450cd519be322866e88e31924238458d8c8e16322c2c6470b09161e32385868df31e7439046ef8f3a1dca2e2c7ad0b891bb63ca87788dd31e9479c46e78e761ce2371c73b0e591b7e3b6876a8dbb1db43b146db8eda1d6a36cc76d0ead1b363c787848d971e3c3bb46bb8f1e1d0a28bc7b90a2d1ad63dc877e8d671cd43c646af8e6a1df2356c7670f151a763b3877a8a2b1e9c28a46898f4e1cf2316c7a70dfd17ce3da86888b931ecc34445c58f561a222e1c7a90d1117063d886888aa71ebc34445178f2218b2009c6b5002514563568012847f036c027823e82ff014c0bf451381f6014476345118cb61aea287c5371ce113e603f8e6089eb01fc72f422380fe088a052c07b0149028603d80a087c302041f0422b80fe08aa112c07f0449089e03f8226845301fc11444f38d0214421f9c6810a250fc6340851487cb1a04287409f80f6027a04ec07b013905c603e817082eb01f40ba43e38d02145a030c3c500c10f660038f3287af196c73d43d3867a39021e8c00716a50f2e0038b508793001c5a643c7800e2d2a199c00716890cc60038b42864b001c5a04313800e2cfa177c00716750bae0038b3885d3001c59b42e7800e2cf2171c00716910a0e0038b5484870a846c5423f9e8e0162118c32904b60a1a10bc5ed0499085626f865d0ced07f60be817b193507de12d80e106520a0a0e5c5ed081d070611781e482e71d9c399415b84ca014c0cf83131d661c143ca872e80c300447da801100c20c6a07cc54314b1018607c806101da18ec77482a481f3018417240b98892103a030c2ad1f060184008826f063e06cc05e80c31d723d7403c80b91f2a056c71f8fad045a00640328007167a38cc59f8b3701f600d40be80d50112059436587a50dd902e6008826f063e02f475c8f5d018602e41468ec30d1a073412840b9800e2d045a1825f0b8e03e45ab4061802209bc18f81b3019602f475c8f5d02ee0a0403c83030d022e2c5c38b2b1e1e2e6c3a68423051a08b40308b8d0172097c576821b157a0bdc387871305de0cac3ca87670e6e1c143a087ad04020f643c9865506620ccc3164061800e004475c8b3b04de0c7c0d98b870e9a2cac061828106061a3c340815b1f5a06345ae801902fa01844bd896f13220bdc1f983f11c5502e603c8b8d07ca097c3058601172e166c0718ebd04010186347868d05c61052008c061000e0854030800703fa00440b98fbb07a601840e580791752001c5a280e1167601440d18329042e2ce407b8147038206b45a9842301721b6c3ca86e7025a04bc156853f03ed07060038ba91676014403c86811da205e40e086f90df61e543c486e70dba04bc05c84970836108c2ad8b52842f001c5a18b45164e1a043468f6902062cdc1278e8f04663dfc51c81ad1446170c2e4823f16a505ce030800702e608560e58b4883fb072c5a6417380c22ea431d862f05ba00440b981cb8396090c34780651e8602f411841cb82063e4c74741739752001c5a08b4516760ac419489b2802301840fe801101da072c0304161804a0dea008c16104da01840038b4d010a2d5c008821700fa06b434d4011800e3eec5a185c7084a09845d48b3b00a2066403c826d169e085405c86d90f4e1c3439f8173045a086c00881c707aa2cfc1f68fa9166d0b960038b4682c301840b081fd800e07f45a442b3820600a2121c03d00fa1a3c3408f9884630644768416180c205840fec0ed039701f4347868100ca3b0c00b803d1f2d05de0288053171505867c18ba900fa001c5a08b4d167609940cc82b101f22d5c2e38b4304d608ac0118e8f035a085a07cc07900a6001c138860b169e085420e80b90db61e5438280f90402070c0e4822b168503e61388c0c80c303e40308fbb010a406a07cc06101f2021479a415f839e07d207cc00702be03e40bb8b4881f3057c00380f902ee2d3207cc0611f763be40af80f902c205de0bb842d01da1a3c34683b700d200ec020841708a105de07c8eb682c3067c7dd8b7304da001c34086370d1a2d5c5a184250b8e0bb455e884303961e9c36c8787017208542fd8b550b3608242aa81cf1696164459f85831581057e0308fbb000e057c5a48c0717be03b40b082b30b8e0f420b0d00b181d057e0b08c1b02be306c305824282c3018407c82e91f761a3c0b0818d02ed03e6030808588722cb2030c0611746014c5d78079010a2eac1e58ba70332038407c81fd176e109479441fd81c22eac1948ba300a63e0c31d862f04620f3c0fe82ad05ba3f6c2a9423180f203840cc80531e51087603f8e2081f302140308bab17460f2c5d380e1175e01e40cc8053176a3d44794406180c202146038f3517de03845e5825900a6001c5a480f908762ef407783b702ce2efc0e28bff01860324300859b03f61c043d28715050a08b41178fec82cf00fc03440f9832a001c5a48075181e108c07c80ef02ce)) (q (ReplayFast.packedGroup 6 0x81a728c4f702d1390e0ce80fb026939061a286428c33097c10046158c2a1a4430c4e3d821a12ac0a24e3583062e2a719c1a30269153629883db0a99039e07380689c5f055c1794e238412007c0674e218f321dc42c24e158c9e19a26c5c45b1ad71994321473b8e760f0a689c03d00d534462708e829a1f0d34681c5710b09337e1a68b66998f15d42c84b778b2616440268b76996b0a5c08e82a889f7146c2a084fa996717b404d824e995f0d5c1b4802882c3005c0b04ca7808e029243acbf710e91ed63da805c985b1914269852715710fb609583ec9857148c3248bd29853164c31f82a28cf7137c33d43ed87da32cc1f48cae87db0fb41f78d4c984f196c33c4c238c820a925b7cb6f18112f4e148831517a5308629c841490cb17844324c1f8b8a30763cc866e902f176440b4bf780f601fc5f9c5eb17e52fae5fb8beb05da2fea60dc07b00fa14dc091818e9833191418a8e1497f701ec03e8bfb17d52ae655c8552982f08e41178cde982b031c061808100fa2fbc2ac83f29827331c1198d6a982315c42c34bf797ee05f45fb807b00fe05ec6484b398a462ce2607c553181b1e6c59d4b398c8a13242e485530db22ce2432c5db10c930262658c0788ae11ca600c08100fa14bc6004c0388aa12ec2394c0188ba0fc25ffc69503192fee5fd82b11a0606046534bfb80f601f4687818119692fe6366872897ef01ec03f807d196e06046884bf5862a0c244114bf383de09423dbc7b70d452f4e17c8bd297e318fc1544beb80f601f45f4cbe917d51af632986bc8d731ae43de46bd856e399435e87a297df020403e846307e119ee32e867a97db2dbc2384b2d8c8a2cb25f5cd13030232ea5f4c17b02fa325a5f2c27303ae08225f1c3a50b0627b25efd00517bb3aa40964bdb84da3a525ecc04701412f564fe89f5069627a25e0c5db0be217143dd8bc097a7176c10985c30e4a0bc20eec1dd03be190a5e8c07704ae3e225e7c0fb17512f2e1f08fa30a622e325e4c07908461ba25e3c265034e3c425e2c14f02652f0e0d58170978319543514bbf88720e5211ac22d04692ef670e866a9777116c735458b8ae2162a5dcc04d0efd2ede3228e0b05fa3e725dacc9f029e32225d9cf8d09f92ec62e3821a975f16b4107432184de0c82044c6cf01112eb603f8275019d03de07b80fb1915102e20585e701412eae0878e8c975301447954ba7809a00a25d2c57b1747198c3214067819a03040338208974306a40848144970310c45c04b9f862a382c70886a496af14e45ab4b9d9c1e1a824b5c96b05fe2a6a5cdc56f0b0d2e5e22a84b508e52e5636f87be8ea71d4c3de4b938cbe2e463548678971f19343364b8d88c613ca5c5c10302e12e261a38470970f12345c2c63d0b212e0e22e848c96bf0bdc5af4b81867a0e425bfc5e70d2d1bbe377878286fb178c30d437386e6006c1be4b7d8d521a5a5bdc0eb01412de602383ff16ef0cdc1ba4b738cee18c42c94b718c7e165a5b7c6d90b912db62f185910c6219da5b5c52f08ba123a593c5d7164d2d9e3a887710b0a189c2384b658bc61a5a5b0c45d09252d7e18482f496bb07bc1544b57813606425aac1ef0b252d4e33282d696a30d945a7c45b09212d361b284948b83170436685d0867318f42c98591009a0ce41ba4b4b88b6123a5a4c36b0b2d2d1e2bb8590968b1d442a18b438ed215aa5a0c3651cb9214e2bc80288fbf1f7c0df885289ff150427f4b3f8db22cf63d08e648ec31d843a98472967719347324b398f3611cc3118e64966f04842494b358af215dc01446b58d6a170a599c4c908e604540c84b3188ba0f92362c2890d892cbe09182a8965b3e743344b2b89c239ea594c1d104492c9e03c807714e92b063cd8782957b1d8455cc79b1cc929d62b885d094df01e421286e894bb14c41f84a59866a0ec41c74a39808e027a18bc25b06520c5a4d6c03301ba0e9402e454d8a9a118c1f24999835204240b849638bda105a4b0c1a90279257e1948199047d256e0d182b1025921c60fa829505491dde19a84af0eed218e0b88ecf02220f9210dc22f038e086a302c6050d2d0f061e0806c857b129c1da8141057a1db2421c1b30ab120ae018805c905316942d58642904b15fc321481b80f6063a3fcc5370d2d0af615e82c90f730d0419f86428f6b3a2c0fd47b388560e423d8c3b507291ebe7c5821e8f5b071436887ab9d1607e23d4c29305451e9e0d780ce8f4b09bc146479d8bca182434b474184be072403b80531e223d3c3a047958a36154a3c9c27105191e46307860d0d2d1e3e1318f108f1b03c414680cd08a11e2e2f382508f1309bc0d9869a8ef706cc3bd4787824e0414151478589b6116c741477f86760de23bec2590b3a17ea3bdc27d1c791de676081fe8eef10dc1c747738a6a123a3b6c42b071d1dae14e86428ecf10ac2284763866a0dd23adc02706ed1d5e72281f48e9b09642ce8e5103f51d0e19a83968e831ccc0fc473f892e166c1cb473d9e7e017239dc42b072d1ce613e87378872033a39ac0a10a72062a10dc2571dd6086a399c2ad06311cc6075840701410cee19d83390c85144e02c8ea90a251cb613e83208e431aa433f42db85b604fa389c14b0a250b6e33282d485a70b4c31a82da8e1b0684766470980a63f921f5c05307d5028e12c80a28e0b065c77947019c86) (q (ReplayFast.packedGroup 6 0x176452a4a49961a176c52450778032009c1ba4b0b8a4a146c5854ba38aea2e8a83ac3cd09f527fe4ff85b713d141ce265906ca0e33ea430a4ac589a62b12837c1151e5d41b648384c7123d41a61ed840e9fab10cc2ac4f9b9f363f54834506b9bee15946fe5069963612f45804ab98c8a2ae2833c4eb09192a1e29b85e30b2218f45435065925a1304592490189ae12fc26989009b570ca46d54dd98ac615a46ec50639bae15946ee481b80fa206a830c5250a36243282fc36b20bb0cdc1f04b17962e17642ed8a4e962f29a42f08b16a0b71a4433b4ae38a862b8a82cc63308f619da82bc5b120ab10e41c74fd98bd23f62829c543097e2e7260bc3450b21299660b8a64a0a30cdc1ef4b218a822c82827c30d1ee5413613686129627146c2928b12a097198c2be8642a09314d404b836d08312b4628d852515a1411e2dc89d4a08b0d1c2495043891a0d1c5de50419c3a19a2607c645181d40fe3308642a053175c8144e75886a18522b3c567061a382c3cb855f1ce9264e2928527132540f63318f52a07714bc22e9039809a01242494e2b861a38aa807c5e3201d40de28d8527132940d63088f459e8a18525dec5d7177a340a70ac5d7162a16cc70a50338bbe171280bc6a1202e15aa818c5f10caa1a82817c45717d940b61a78b66a057112476650298bb628ea7ffc4350c211dd67ff8774a04f150c3505025851a1852811c5f10b4530b62ed8c2c90a716642c9836f10a5407e2f790109f833f0430d4fc99f92186a80ec66305b1406e2728676a033197473d4bed8c922fb2687c5b91a1d405e21e85ef0c21404614086149c830d0c720500f8d521842525c5d714952c562b985f10b952986078828c949b29842ef85dd1499298653085e11629292e2ed85d91495263e29185270a4a263a805c045013d401e140824ca00703ac04f50019c3a19ba7ffc6d908ed3fe621483e09fef0cf421883e09feb09f430b4a0d8b6e28327f7c11b00513e767ce897c920b134c26b89049fdb06ec44842b381021234247833705652c862a18b20966f14d41b68b369fd3008c012822b019a3e8a55ec0c901962af27f3c0ef00d1112e22580ce94eb175c53a4fe58cb20c343514fe1868a3e8a599c5390f321d445994fdf886a09dc55e4fdd868a0cdc2c84fdb83be07442c94abd8456009c7d144fb8c9a132455e84fa9fb30d846634fd78f3219aa3b0c4fb08ae13243b04b198a82150c58c4f9989963e626d8cdad1b621a7c6d34fd5897e134c57d44fb88ae13ea7e9c4670c853f462a08f029f9f1afc7324fc78ae617c42e9436386c610627e2c5c50f323e3a70acac11c293ef63268e1e9f5b1e643344f9d837223d27cdc4c7099212d45824f99898e12d44804f97897e245a710cfab0d452e7e32c8b9e982f16cc7104c13982e304a7c6c0e5050d2f1e0298bc6814703740514f718bae3dc27b6c6511ed9302628e8c089ca306847284d0f8bae343a205c0eb081513fe28d84fe846303841184ed1835a3b42766c5391d99162e2eb858a975f09ec5d74f87861a39ba7c1c1b30e592e5e2918b9692c304244b04f0780ea1a0403c8f069c4f1a040ba80251d9e032c7d181ab0021205e3228e268a1306b428444038bc2205a123c403048e3e0c7c380a09f171bdc1f0845d066e124a7c3c0190036089406683e09f0702fc0608225004e0f827bfc437094629627bec4b508e13dee26d848c9ef309b410646cf9dd60dda069c0d301161b3c02e495f82963bda017c151005e257a7bbc43b12ef06cc2ab4619839218624b5c96b05ee0bec4bb4f7585ee0bec4bc49918a3a26427b8c34f0b153db625c8455093d2646295852913213dae4438883099a224a7b0c6650cc60e4a7afc665095e0b627aec34f069a279a044c02d0111142608885089eb73b040994f5988ba13ca7aac1ad17153d4e321833b1ea315f40144b9d8c9a2e727a6c3350ed913d60eb84f48113034c04480589e9704442868e8c86a300e41ce858306a13b462198ed09e8f042475f4f458bce0a327a1c26d04113cf6023809c9e7301b403580c11e6f006c1c74f358bba1612710c64f0ade38843354f338bba387a797c53903213cae14982a89e5314d42494f238a3a115c2384f218d4238447324f1f892e1bf278ec75108e133060c0817b19813c6e319864105b93c660d18ef6967b0c2478146db8ca2126c36d8b3c9e2f199416e4f158b2218f42494f1384b2097c62f4f0f85621bea786c5e3198d3c2e1098e069e1307243844f0584be3c7a781c6bf1f1d3a7e74f8330879301841e44c078a3a301a5cec669173a1e5a77fc5710bae161a77dc5750b253be618f82dc9def09942a44ef38c0e1a5a775c53516953b8e0cb8c889dc319bc2b885d71c413b6e77a812c9daf19343504ed18a16155a766c5ed01361062763c3091d0d2f3e0ce8bce987f14bc34b4c31986230bc0be8c3e986306040bd8c309d8b178c2c84ec38a363cb275ec45508e13aee7bc8284989731ac0a68c4a9d6f051c6254d07829605446834eb384023b0409a4eb18cb62e42757c6e70f813aae29986969d4f17ac0f78b7105450c5e0cc83169d4709643844ea18a66064239ec1c504ce07ea073c73d0e9100ee01d80e6877f01041df4e8b803600840138e719c121242735ce490721398621c83909cbf030405f86008a1314247464e5d9cf2) (ReplayFast.packedGroup 6 0x8c3408e8d1d92032c733cfa50021388622d84ea9b5b0b6416a81af027d2de67338a46962709e410440f99faa0fc2048c091162603e42f185990a6601ec714811921d92aee13e8600889710dc1c8409196262aec07c8f0d0bc62de429c80910b2218fc3d9844a81472b8c0514d9f954616dc54b444b8c6218dc2078fe1089603348124b7996f2011455d80f91e1a2dec0508d9d81d22f6672f861496f303e45854b478c8a307a589c0f90bc62d1a545ca8d1502286c5458a7f042610fc6ce4aef852635aa574c3dd081d028e6408d9f1b5a028c6c142db85b60b4a55dc0f90bc62a560f78598951f1ecc73086148f3b14cc3ce4a2188ce044a3cec46b02de187c398d07d07e1187e2998ad909e60f840b78e488a8f05b427941d38c36437c30940f9a1d6178c77d804700f6187c07c822d0e6243ac2ba85e31df6011c03d84b309da14dc1b5835d091211ec5ec80bd018203a430a861b0bde1a2c82f818b02ae074c01490e502de190c5d1864b0cc21e745898a2115d2151c5774a2195760be47df8e210f76084c3938a8e8f3b39943cb8e0f1f7e431207cd0eb0bc63bec023807b01f2187e30f835d03d63c5a353ce2921ca2a5230fcb7921d615d42f18efb008e01ec19a83751c5204643538539219e3ea43ce80cd04da187a353d0d10bc643ac77d807b0e620cd47148119008e0dd404886150c3617fc2fe8693019e05ac0c5461fa1720e3a07cd0eb0aea178c77d804700f612cc276853706d60d74244847b21a21cc45ec80bd018203a430a861b0bde1a2c82f818b02ae074c01490e502de190c5d1866101f229045188b1714be2c4c51082f70c3d03e607c8f2083a7008c0e98e8d20f61a9c8794c2b8cc643743214ae18bc607bc77d4aa794fa435254ac119054929b61848a6c93ff13244ff4a8f9ece2a5253dca7b15c1058e86c816294f72a3c5538c2b15f129e653c8a7aa1e7117456c4aa989a62aa2878c10d0c8543ae02390d121d603a4050828d06b603341c850ef8cca3f4a876c16f031543ae86887310c2a011c72f80a106b63982874c5930c7e15dc2bc82a921cf046401450e5852a0a5c01450d786ba435a86ec29921b91cc60238730a1c7118c56c50e191662c026ffc54114bd1a9e2a8845d0d4d37f66ff8ddf0d3e37f286fc42f08a1437614d8028a1a307bc86850db8c02185286cc30d062a270a709c27b041123fe26484d711fd2b0e3268e128d4f154429983f102da156421d842d0c291a8635086a70caa2b0c1848af69e43193479050d78246432a868d0d121ae13ac09185370bc6123c31e8592a1af43447368489218543565538315151d434e2b48db6a1a3011c04d85e306ea41ce2bb8592964b150c592506d8a7a2b62580d073160241b2867c0111f6a062a866c30905ee1a947d582f49c43388455d50cb996a0aa414a802894f72e747818a8b062a29ea545ca8d0be22a2a53dcaa50be22a8a53ccf8f1e061e5c184830d1c1e29ec8188a7887ef17641fb50c982460aaa521cfdb045512ee52184baa18f1994233829b0c85431657186a09f7f1a8c7df86a0937315044dc4f178a6e3824014811b091d2afe35d8abe8aaf3ddc2ab855103623c5a861c2ab05520a4c1704fbf9fca0c247df4f9994fa36e2610c09b18410226635808919d1388618482f71c420bd2185c30906152b5e5628acd098e2b82562c4c915892afe55f8ad69c0b0c2470244bd9f3212f2860ca9b062a2a0a53ec30d061229f255fc54115dd2aee55d8abe820b04140838642a17f0a6c16a49638a72258a85ece8d03112aee2a38aba95b314cc1f24ad795ae2bbc5708e67159912ee25d8ae09487290c25c8a4309a223c2521cad9098a23ba25dcae9097623ea459ca43099a13444594a439486136445b4aff89922bfc26c891ca1770bf47964a5194a212e426888b894a3294426288b6a17319842d850b794ae296c25d88c2a16b084485850b38c661232858c3c50ba142be19a83928b9715c42e550ad82464252855c6630b6142a632b849d0d412ece17082a28a8f195c2a3845917661a82853c537091d428e25f90a2a14b0e1427650a389ae248a30fc5410cb23e1c18687bb1e5a1d7c30f8e16a14319843218f518af63d4205cc5e506be02e284fd04b005142761ac84929f0b01341bb802703e912767c2849ca0f719847a944fd8c5613f27dbd07b1f6d03fe07180fe9f9f19347e75001a002161a4fdc52313f530367b98c0d0f7930462eb8c10a13712fc26b89209697136c5a55099809a1d5a7b8c34f0eea3dc252ac5df0bae2952608c6691c3a304284bc7590f2d425617082a4a1270c34195509189ba2d2a847c65d09be39ea74cc6a90cbe3a62846c5391499422e26f867c81f3150407c50898a82150c4904ae38a822b8a526c5e516f9112e21a8e411f45110e221844a9497292c5265087822a12cc2394afb979a12c225ec4bd15f6130447f4e139c263992580c4d5160142160658450a02f04340a047698ed21eec80b508388ca190a48bc2df1d0912f625e84d5122d2d1608f81f3055112de2638b45096d420633c867f0cba1392733c349087e131c7338f22a02f195c2a19016a0ff32bc2c8507d88660f8283dc157031541e62ba8594961b178c77d4b0b8bc616623aac1bf12111aee2918b0a87ef115c1e684c7069210fc23883f70d761d52524ca490bc2)))) (q (q (ReplayFast.packedGroup 6 0x3d32214c42920b943ae00b90ea9a0b0a441794c41835a05c2527cd05149e3102756c07700ea32da6bcc25d1d5a35e2875c02506ed438612b8286878303bc1e050df8bd616424bfc88f037e25fa4c3c541130d418e6ec9062a1af075c1398206a1ab04047c9813c98a3042462850d188620cf41cb50cf8b3a1cf438586af0b7543162a1897992f206fc0dd888892f323c40dc8978a17b04040a050bb84f6083285bc41d0881422e32e908a981b12fc6065083946a06fc45a507382463a121a2c63d09e60fc41a2907ca0df1a042998b7c916f135c26488b6a06f295c26588c294a3294485b50338a6a1062817ce0909193f6e17d85c4983f191429682ff183d3f4e0268d0a9bd712e46f58b3a8d73196435c8e6e8d63013c358435187d20d42278c0ef036613c27e4c07f04e6033a3bbc3af0eed3e660ce812e9a0b05440a58d049eb314bc7ac4f8d81ba01727a9c6c700b53cce32b86b91ee53ade75b82dc9c5f0a447174f2f8a4a171275bc3031f9d39d62b78f329cbf0d947624e5b8c8611f41544deb8f321d4475e4da38bc636361b28cc69b0f07741154d858b5a384a6bcc25d1f19258e04d89628b97175c2e540b98a6a02e26bbc523206d340e2eb8d02969317a45a441e98bd607a25c1c52f17051c7672980108e1b014438e441380ea1c32208c4130d2a10426b6c39f0066016a6b3c7070d8e016400281fa979f01d45e74d658c8e40ca5cac56b172a1a922a9c1570246062a28fc51f0aa5131632884c50cd1341e025837499d3078c2c64cd99f92184235fc6bf0cdd31262a08e6e9887011c0258188981701f403d818c968701ec0408416964b01f404083f0962f04e416c4b0fa1ba43ba56cc07d00f6062255fc57706ba164228ec51d205d293e0a881471891231618488c4812306cc18f4089812202240f78a4e95670dc486b4a7d9ae235dc6bc4a7b8d5606ac0c641e98af207a42c94a698bfe08aa533c5411649297e37b8010949f178c1288fdb0d4d206e2bc8fd48f1b199484146179cbe185a353c25104a60a2411546a383e61a9a044c78d0bc6022425986a31e1a3bec0268a4f03d6048c247881b1c11293e2f186a31df602443c680891e1a07ac0268f9b149e0d6c52dc191031a04645334a4f8bc63bec786804d07160dd2523c29317491a8e3518089160202243c6809115ae27fc7c787990e4e06340ab90e115fe2aa43fdc21316bd0ba66838eb71885035e19980d705d1022604486a38f1a048c0488190896f0d7421fc45f09250ce628d85251565063e2f085db15a90226044878d0122178c0c78f0d1df60d1c0f981eb126e0ce41ad8abf082a10f474887fb03e615d440c8a57148e43947148523096e13b452d83cb07ef19847e9433983e615d458b8b0f1cb60ce45bb8375004210fc1fb868115b214f427686a305260a7418d8f9914f51a8e5d18f53063629ec53e864b181642ea21fcb0f1462295c5208a47149e297c32482f7087e2b642e2853d1685063e3c680910bc61a8c0c78417083210a4862418f8d4602243c680910bc616442cc83390aee15e40f98d6707ee063c1f88a6780fa00a2351c0890f1a02442f183470d4629a41b78a6703d624dc55f84151d221fee27683cb0f221fec1508f2e957f178c66c8e3f2189299e874807f21aa299a534c5e314d207cc3b143f7961e2afc0df83f694d341cc8674a6789da332a351ca3114ae29045348a670612192429182f70caa17c435187bb0ea2171423b906f162d2c3e2918525161d29ce6f58dd08ff736346d1823319d1022604884ed14e61fec49b81791aca0a846898d8d1b4633a41198089037e267a6b2c0910f1a064266cc5e319b2338c8624cd996ee15dc6b347fb8bc6164c31f85770af22d1427682a919b204643fd80289827304c6c28cd5047a35926b3c3df07c2063c7244d0b8102342a66cccd90b25338e2228e7499b315e41148ccb9996361c67182391ad9332e665822f047a3362665cccb0466359a74fc30d061228626f7c30905e535de34f8d769b3f0ccc0088a8b9d3e0c4a53cc42d0ab129ce3c680910bc61e9471f8def00221e4420a90d514e63c3477d8e5b066a38a2539c7932042063486a841506721e9400890bd1c7e2cec32687971c1e434401285771d1a2b6429e85590d4a2bbc53c8a8b1f0e29ca545cd9f062a2a2a868d0d1219d435605d80c50519434671481190321433e2c985990c7e2d141ba4def8bc637bc862d0c50aee0d6c2c850c581023e8c0c78e2910a5063e08c816f031d37be1f0857716ed37ae6f5869f1bdd42f613582269ad7118c6b54e3f819a38fa812c21305e10106020806a8f1b178c3c68539217a07cc29b8693204a074a85ec78d0a721a4c2f18efb03a5421627682e11b7141ee05e908483a7074c72f861298a306a409f478d8a7214dc3498c5103e61e34812c7631e191e363c685e32049417e14b90bca04b1e4c3084c518a6e1a4c04885e31df61e4c62847a59d261e923c9ce5f0f253f8602685909fab178c2c94e3f81820a3206bce3f01ae08cc198493783a208a21fbc937125a247c48383f7122937fe0d58e8c9a170cdc0144aa989922aa2628c5390a66178c2c985990c22184c2bb8e5b01e211441ba80cb009642f2622cc51188a052c6854c51828e05446284b7984ea08aa52fca4f14be295c6ff8b789d3f38fc74f4fbf804e) (ReplayFast.packedGroup 6 0xcf4650859d04b22d643a681fb0e163d3c35787190b7a16ec143864d0bbe0bf4796851917d630bc1db8e2d222612a464f848f15fd2fae3858ecb0d5e1b042de8ff102aa3f3a5c8c59d172201dc0058c910e9a09d411682269723096402987091e62070c0e4822d04463242403c59d0f6a201a59cc19503362ce207ec4310b3a2eb464881c91e0a1d34765822f0d8232347fb83f9193226b407e8c2e96df069c0cf8b399942142c64541459e8e325202acc9d0b3609643da81fd00aa0a045ad8ffb0842107c6528ca101e61dec64b8f0f191206c4257814507a51ed6000800b0f692c0603c841d1ff505161c0838503fa16942cd8145055a43fc76586c100ba00ac09f810d185505160a28e3d021620a22a4cc89176a152253bc38f14db12bc462c69f194107060e381c0811f023c0c848b7960221d626988fe90db221c264889290d70a8c7428049024d219622d911689f70c245188a2909f628aa42fc85f15120c54550485f861a0c2453b44a5894a1284321485d9d3e286c18a8a22895b12a42568e78908f16b485d484182ea06d241ec0db1e8120e641c8239045e32b241ccca9046634da41aca3709922902419c8b7206d207e09d88158cca12c22a3c5330a8d0fbe29c840e87d30fa469883ef19390fa61fa83e91935039e06f80e7101120460a58132901b10e46c285ad004e0e5a3a3c01b07210f561f488090b8e1d1c34c83d490130fa485b480784ce3fea0b2c19d1c961bcc097853f02c91b5636a8440900b231446347f18fd61f6a3f7c5230a4e25123f5c1bf037224fa3edc89b037621e23ecc20905b91f161868a6c8ec30bfc17b89668d6b1d4c791440381da01b21bdc45b207d090e22a84b908e508de2f487c483fb202412187eb002a01ec00f802114b614e43f881fd100a201c03d807d031204543f78123002a007c0108a5b0a7208dc17b85d90d6a176403d807d031204543f78123002a007c0108a5b0a7208dc17b807b00fa062409186450b921b641bd81bf0fb50dee08a8457099211ca11bc01500420dec040807f106a1f4c41e88331082134422b834f0bba3dc41e68d9717da078c11b878b1019090e3f5801500f6007c0108a5b0a7201f40c481230fde04543f881fd048620d441e84031065090e3f5801500f6007c0108a5b0a722fdc03e818902461fbc08a87f103fa090c40a90831022100e1e6876084871fac00a807b003e008452d853917ee100c03e818902461fbc08a87f103fa191417c86b504861f645b7885e8d6b2ce4435424384260be43f5801500f6007c0108a5b0a722fdc20187f103fa191435a808100fe0f3403d87eb002a007c0108a5b0a722fdc201807d03122ffc2e8856d0486164a3f9ce0b1cc6381a3f5c8050fd606dc3e540878426020403d807f00fa021c66b8cb7079a057442343ed88920fb20beccc102f91fc603d8021002a007c28c87f10a4e296c28d87f28fe301ec03e8c010fde062429385230fe11f1629a836b16851e2e03d807f0f15100e4328403210507f60fe87c510e61fa403d807d0fde06240dc87f48fdf300403d8021003a005400f81270a66296a3e2c1fd0f8a1fd4424851b0fd201ec03e885d18160bdc0c485370a72045443688670c92302436c85c90806177443a47c583fa30d21f6c08100f60d8420841fd818e008400e8015003e07f4735908f072d07f632d87c50fde19e40fe80bb0f8a0054010807b003e01f40c487ef14b614e43b38bff018a01fc1f647ef8d26302a3e2c0c7004207f41c7865b018600743e28c0109ba116c57d813d0cb60a4c16f8c5705ae129c71b47c59d32007400a8127186d07f61c2865b018e031405d807b00fe007c1eb83b509c229645c886950d2619e416f820703fa2b641f6c2a104a20a3430d41fd818a030c18c807b003a005403e81270f8a2fa40fe8bf5103d07f6040807b0822030c00e813f17f62fac0fe88390fa60fb441947c58f8a06fc3f74b91870a196c5c883d7002a007427080c300f6007c0108a5b024e04fc06282df0632081c3f5880317d61ffa61bc0c501860c6403d807d100a1fac61b8be898bf08e41198d1a98b317b47124c378612317a61ac1bb10b930ce61a8c59186608bc61b4c59846608e462c5127991a160c64c4c5f861a207a62bc0c501860c7a61acc3518ae08f462f48538bd2214a892c5e90b21448e2f38b7c9883176429685c494bb00942348a5d18820f92820d0411a054486128911f81d2027a70ec3010a4e17122c4ce1d0b11447612c81faa2371b0402c4407880e28e26bcc0e51af1446633182dca22f12c426d8e608f6f196418a82fb0f6d401e17b83051c0e0cac1089006a22b012c861511389460f4a888c3430a0e3e8a7aaca5d1eaa0f92887cb671f591d6e00c875aa21b14d41b5848c961f2c3c0144af5947a2bd41098aa29b3f1a341268d9e987f1a0461f449d8cae1274352510b9cce0cdc008510980961232883c31505220bc20f2c7030c5a0792882c5e90b31440e081810709e5440629b84929ef7116c7bd50ff84ca07fa6aec07700ea357287ec277045543ee2158394a1f314d424a50f786963cd2295c6490a56171265ec17b030232f268bc01b00d105f664f817d1a2d34560be8d149897312c0aa814b1a8108361068209058e39e262dc02106ed00b6016803518b543d607d812ea1e70774112505d875e)) (q (ReplayFast.packedGroup 6 0x2f260078c8f00a6064c36082af179130d65e28c9b00f2003c647895f19421b0c1cc83b5193e1df47f886c11e7e3bd45e38c97035e06ac6448c8b093203dc7cc4bc5801e323c3618193186a0e641da83af193200cc8788ca5178a0abe12c82ae978b1df40078c8f00a6064c7788075191606a40d58bc4a1e3099c4034c35867a003c64780cb01922d6c5c083d31c9a166c61a8c9900660e9402e86c11d963c146488e5308c6361a361c0ad12be32842118c9b0d860e641d290f08d8702b44af8ca10d861b042118c9b1fe201743be8033076a43c664c8c3587f241ea4afc00f191e064c0d881b31912257c64b4bc58a92325a361cecb016e003c64786c30b363c140fd8c910386032411546c39dea02b40078c8f03262f1464b86c3194206c44af8c88978b06bc0d581b3191203dc65086fd0846125c8688c9a8d8702b405b800f191e064c065853d0846326c5c0833d21a20ed42a481a91795156e34a861a8a0f0974143400f801e2e842ad400f8a0e1b0c00745078ab602146448051019230d410490f10cc616a46498c95194a0974070819316b60afc15d8c970c8608c438a8a6f19361a7c65084a90a0e1542055c32f192d003e0428ca51912064c617870b01b602ac64f800f178a43be72586c71fe20eb46514d0b829630ba055cc2f01b6052c6858ca51b0a073c646803100b21b0477a80ab032606ac89680f7025d342e617814b01b6064c38286c31a16000400180310e1a323412e82631e6f324c7ca8c909a17052c36180db0326342c02c800917b9342e385804f0326036c36185131de2322c13481ab192d003e6178c9f0efa1264650800f1945211e06580bd07723cdc034400f836206cc0078c888efb055464f470b829632240d78c9703622312382c427084210946508c9d19360ed488946c3855a156e0648c35040d02ae651800f8156329400782ad108d003e0558ca5185e036c0c980cb0ab63234018851300b2322c36086c3035a3bd43448ca1102204b424b8499001e327c2d68bbf14b243441da8c9919360d4464e455b8156156c65240ab985e036c64b80ab191606b446246b3a1ae01dc648455b819216b474a42af8c16324a055c12902ae06d403a80ab019630bc5ad82af004e073c2568c8d072e16bc3828e79084a444464d42af81f602ac0648c2f055e10842128c9d1936156c19e8193019603240fe8c2f16b63a6c1568bdf193201342aa83af1a1643742d490ef071d0abe07d80750326032415740ab819230bc055826304d209746488c971926075c0d781ab1912322c0a58f950ab7323401890130a2503f602782670b3a1c243748005223502a60fe80cf175a095413c826f1922323c64980770392156c0fd80dd1d461c2c05486b307561df464e85c701fa326a2a2c267086e10ac2188ca1193a326c1d580df0a8a2c02896c5ad092e009c895c439072d07661318ca504ae324c2d681d8a253435c64850f1a1e203b4703806ca22f159465050f181da433e1db806ca177231465250b7876e345c7184b1f8d3e325a3bccc8d224e433a39cc77902651b861cc83a507220cd464c455b83fa167439c8ca481cb09cc648807704da324c13d8ca500a2095406680c901ca10843708fc30d663b7c2fd85c70d3e326c650855b09de142c64580f705da05a253bcca5084203942cd8255019a125c1c28a77191201440d19083191e09cc6488bd10d5a17ec2e3869f1936328472984a3163d420e0d1805105623acc7888f3b1e9e00341004eb38012002c7594a77871629da58fcb6b193e0f5c45b4b0984023b047214aff994a109c2128ca11936128c64f84a3070a3fdc77583d70bea2bfc58484c7163d40fe0cb819919120b3c64b503784ae2faa3d6c10b21e1076606880ed185e03c464e87ad191e02fc0ec820883b7156465041d981a203b461780f1193a1eb464781d903b6009c0608b5b072e129461b4ffb855a3a723d6c0770296065c12f87ad0e0a3bdc156841f0842325c6508f8319493dc60a58f41827a3222798c281087a38dc0794f098aca3a7e2578ca09cd70e640688c9d01de0ed46178c9f02aa3fc271ec42119390c8e28481b304ea0c8c5ad8be50cc60b2c2d486429c6f03bc703cc9d1b2f0ee461b4d37886e09d42b48c9f09460e3c013822a8383125c07783b70856070469b862d8b3a328a0e0c7030e0e18b47258133025e0ac400180f7192e01f40b381ab175a32340678c9104de07046494d378e7a059c6464d31801a07ea68dc0ed019d33060bc817084c301dc1308f10996f0cf47164ba786762e9a656cb5b0da20164646802b039e00cc014833b193132a664a82c5191130de2b48c9e986b073c0ec82a8981732446468c93049608bc4d44bff96b6006401381db03b22ffc0778c9f181315a464e4bff877212941c780c100d12fee06f805c97d708bc1424ba1858a32525acce9b19192ce61cc83d2865f0afc64a406f865e32641d9806e8e9b01dc784442987f210a2357c231192d13c607084f08a0b03bc168c1fd0ef507fe0ff8c911e0a1c2c35985fb0b8e3b4464d41ff886e06cc5ad8275175a14240cb8c89095e3ad44cc8ba10a0a0b4404790f2815302a42ce8f050e161acc0ff85c719362ce472944f18a8a2e420ffc3030b3a07f412c877d0842109c2128c9d1942326c0d986af0392324413a84f1185e2fac39981fe8d5f) (q (ReplayFast.packedGroup 6 0x1b4e156820a846b09ec2d682348d5f0424012802308361abc5d785ad053628841cb46af994a1094399419f821232240d1807700a202ac01286f10de63cfc7778219033e323c357827b194a108464e86d30aaa38c464c871b985e1c264d68ca28da709ec6528421193a1c1420d8109004a2bfc716838f185e0e645da8ff08d5f106c0848c8901ea009400e8023001e033c11a85ad194a108464e8e6b0da60e3c78f8c2e846b083c1cb82ad092e390a0cfc6f11e9e0724085c2b103f1042605580f5004a04246458075033e1c6c11a8ca504e209f413b827b1926325c6488c8f01c20bb4029810b0e1632843848c9b1ca2108c76a410b846a3294086810b16b620a211ac19f046a324c135826d1922323c35787030e8a166c7824745833e08d4649810904de325c08580cd004a0e5c72c88c48d5f0424645819f046a324c1378c9704d63244176826d191e072438d80cd015603d40128f251dbe087c0b485c709de3e8c64d4235833e0334086810b004a008c5ad8235191e16bc1cb8139041508d638d819f0212322c03a80ab046a3284213862d00a603847c486b70e9a324413a86ae8e730eb464f45bba1e2328a11ac0e10156009400b80230e8a10842128739193a326c2cd84af0eda1ddc65b8399193230bc65189ad0ef21b2435b869d050a08d42dd474580a6038438d8109191601d40558f890d6e1abc0708b9119451c6e0848195191510b600781a18152328a0cfc19f0342325a0cfc42d087210b4086810b16b620a4012842d0e1604246458025021a067c37980f5004632843888c9b1ca20bb41158c908e233e8c1f0853109e51c26384912a8e1712bc895419f885a1c440848c8b033e1c2c647805300ea043408580ab004a00740078b5b0d8e086420d80cf0e8a328438d841d193612bc41490d08e370094085810d085a1b1c0848c8b033e01d4055870b191e014c3888219003a003c20d80cf0e8a328438d8c9d0d363ff4649474596b6107c4148e6b1cc11c4600e800f01a2038c067842f193910b600e800f194a1c4406880e3019e327421688c48e73042c0848427084a328464d8e5921a11c4665281091916067c3858c8f00a601d405580f5004a008c1158c9103920bb4388821f0b8e326c39c82190de605a427787f711891ce60858109004a0074007841b084e10841f08ca1193a110c72c876c8e2301d405580f50e223c943798fc302d2109427787339ca6326a385cba10e1516be2d485af0c851b4e00e80ef0da51c2e011820681571c2c12a8023040e1c2c3998ca504d202aa399c70b04aa008c38bc5ad04111c2e647800f04ca325c12f86ab19210abe13382af19491c2621a8bca83433ae464a4145834a06840d38c891916051464b4545801e04fa220c59d0a89098e011800f1e821084071859b004e2d6c02881970e12323c13681d70b5e3974648807704c63e2437486ad0e8a17ec2e38c9b0862394c1f0846307ce2ce42204709832e038c0e1801f001e099c384807700f2324464d826b03a210c46468d1b185e07ec0a58ecb0d821b42384c26700a2108407181c3001e3c447a7820105620c8464b46c38842109464e8717193508fe0a5819701ea000c07b8cc1047d09860d18f3f00a2038c1308c910d8200243748265191e16b45f2450583460144071814b0b421b0c3608f3f1dea20440968497001214144068ca48d87038c344c0fd00b516860d1805101c600040018031025a32347778bdb0b5a3294282c42104d23c421f4c439001e09c40fe8d1a86a309640e281fb0e061a2488b84390946444c7bf838f193632641968351194507061388f64832703bc03641679946059c19e83351932064c64e841107d20e7447e419382ce03bc68b4167886e112c1c784a3193e064c647856902ce32720d9c00f04aa09742824167994607f400780ef1d22059c7e48e4f20f2449c60541938382064c64e8437001e07f40d9825504b2141668d8c928367112c2cd8437071e125c2578c89032e06cc64b80e30e9a34dc64841c18326327421b838f095e32240cb84970896166c00780b7084232940d98c9704fa1ccc39c41b385623d6c87f4193886e0e3c2578c89032e125c225859b001e03bc0c98ca50a0a325c0fe82b1019e04cc13b86eb19220c7430c41939912065c0e0400f8efa30bc00783990b4103f61d58ca2801f03f464e80e3001e107c650819312be30ba0c9c0fd193a003c20e8c9b083e32843618c9f0772444a007c0fd193a06cc07e8c9d01c61c2c3be8c2f0e12003c647805301fa32740718bc5032609947888f4f0562420c1008497001a211c3868bc9829a327a5e2c0fd193a038c0078c8f019601e403a80af1936322c19e81a9035606b46448c971942420c24b8499071e0ee464f477d81fa3274071895f222d1c2e2cd80fd193a1c2c6178d97019602f468b83908e17166c0078c8f0326032c0648ca321e218046524709991206c488b41b3992e06cc88b46c3981203f607e8c2f076e03f461785a1817a01b207ecca301b6003c647895f19421b0c0c98b5b178a326c03c8c3501fa1c2c3be8ca50e12325c5e38f4f0b4232242539055004a0af464a45a184ca0ac41f581f90b3600342d08bbe8e1306bc0a58c8881fb2f1464d8079001e323c4af8ca10d86064c07e8ca51792401436880591932323400285550b361c24751825f1e6d) (ReplayFast.packedGroup 6 0x65e7bc80f1193a05a664a82ad058a0afc6448505192d04d612c80e1000a003c79f8f4f1fe2152c5da82ad0279015621e825901c2166c5808055193504c664481a30a9104be06d8c2e821f00140078a6d027d02b613680ac8213003c36486b70d82013c0fe80cf1c9e09ec13c8c93194a325c0708a6f0622141a07ac0f1038103960fe800f01ca09c434d40e5985e324c0728c8f185e03d420d800f16b615642d684ad0411039607a800f0df63c3c15680e481eb09ec13e8c8f1e1e325a072c319192d02b61978206815710ac64e405f821e04442d74005821232240cb8109191200140728c8f0562325c056805f0b360ab4055800f063209bc13a8c93192203843a640e5815a00141568109191201440118fa121ae081c6498c9104f2038464b81a302d22f4418286b721c102b60848c89002e02b461780e5192e03d409740e5815a30bc05a805f0b36001415681091912009401182b1191e16b41038aff01ca38b464e412f815a30bc20d805f004a0074007812f019e09f457f8ca51c5a38f2097ce3701de059c64e841f194103d610c806a815b001415681091912008c00780ad176a1c146528baf191e0ac43968c96815b04c405680b50836017c2cd8109191202ac07a80251fe20e641c78497025e392c6b38c8f0b5a329465187050e7104c620d8005055a04246448131193a1074210841f193632946508689191e0ac47c18c968263009420d80f5016a042464486c11dea04bc24b838f001e0ed464f849903b5017e0848c8901ea009409883970722125c0cf8c9d076a0edc6178bb500be02d4056812f1d521ab202fc02502620e440cf8c9d076e30bc1d78c9900660ed40848bb507320e5c24b8c8901ea04d465081a5025e392c363805e826b067c64e8131000a0424644801d001e04d4649878901e2325c72782b1191d04d601281310722067c64e83b7185e042464480e1032e04d20cfc02502620e5c2b28ca1094630da09ac02502620e441cc8397092e042464480ab01ea04d40978ba91c9600047a94135804a04c41c88005055a0424644800f033e323c1588135192e1cb4652419f8046082a098c005055a042464480ab01ea005c01180cd0182106c21b8431085610e41078ca1193632746528c8f034a01e40718131175204d40348d0a826b32241cc82190b7630ba098c42b193a038c0848c8900a2106c21b8ca1034a02ac2188c9b00f21ba43608005004a125c09584990726327c1d883b9193235b46174005800a10dc65081091912106c0d2842b193a038c07a80ab0862326c03c85431e75001600b83cf000a32740988fe7185d04c60cf8c93004a0f3c1c78467092e0e440848c8901ea04c42518ca1034a04d4725814b01c2166c0848c8901562d6c6b38c8f0b5e16b40878ca51916109c5e74131833e324c0708025079e0e3c2338e4d0212327c2588bb521de04c20cfc005193a00941e78391071e0074007819f01e2070457f4005804a0f3c1c8859b071e042464480ab01c613dc65084a3193e1bc461785fb02622ed41d48c930dd6392c18b831d0d8e323c02d800504011bc60a681668bf700941e7838f09ee32842518c9f021204c47258bb507521b1c35744f781c600941e783910b360e3c23384970212322405580f516b6069420f8f3b00ea3acc6458c8f021e16ba1e7c10907320f3c72586c70bf630bc27b8c8f062e324c3578bb507621b4e3848c988d5f03847f846ad876a0ebc5da8ca3200a3262344c1090046108420f8ca519422ebc14d8ed12222044a18bc023001e067c136831689ef17ec61783cf1c961b1c375831d073202ac2a584f7192602b40cf45fb876e381a27bc399015613dc02e454b9f1a13de00281f8879f04246448197079d06860d08ca48263042464480f5092e128c5da8130879f042464480f5025a0864685426b8b5a185211ac7b507d508661dc8bc8833f04246448051015603d4012821904e209b4137826b194a323c64b8c91034601dc0cf8f1101c6327411a83b51946167430c831d076e1bac6178bb512b508d61c78391092e166c7198ec10c3108660848c89015603d400e800f019e1b5c68d80d1193a30bc0a58197025a1c3472580010d8e1a220b4c0770212322405580f5003a008c00781a302d2324c10c8c8f04da05cc68d8c2f029608d438683178d861c5c652423584da008c809421982e6042464482b1039205a464981a300ee014405580f5004a067c3878f11043e17d465283e91fe630ba0b4c1091912068c07a802502d2323c1588173033e1cbc18b416982d205ce21b8439217505a65ad81691916043c08885af0432326c03b802500460e5c3788497084a05cc65282ad175d08660b48c8b0222043c012802316b610c410c8c8f0b5e0e5c24b86d302e7042464480f51c661bac0b98316843310c40b48c8b021232240d1807700a202ac07a80250562067c7888ed102fe3284383854b1c9638ca0cfceef1e9e04d439f861882d3042464481a301ea067c0b484ef0e6603d40848c890346067c0b480ab00ee13bc11a8219191e0ac40e4802509ee0e5c24b8f3b1c860f3c3d744f78b3618643838fe3062d08d621b8431194213dc64d421980ee02ac0848c89034601440ab86af0432392c5e886ad004a008c11a8ca50de2166c7298c9b0b8e17ea378c1091912068c05580f5004a008c1cb84971e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384027800f0b3a02a464b80e514de0fac18687150a0d039664b842b001e068c0d38c89194212bc2ac4055994a00ac02e80e7191e09640338c2f01c2015464b80e521a22e041cc83b5194604c440384af034e3282072c0e700ba329402a8c970056323c0338c2f01c2166c07283990b762dbc72940e581ce01746528055192e00ac647825900ce30bc07083d3092e420c64484a7095e327c65081a719460eb44034055885600ac033842d185d00ae02e80e7191e09640338c2f01c2003c20d802b00aa04c45da8c97175a32440728c9d025e059c6528555193200cc02c86c119463b2c2ce8f0481cb0394650805d01ce323c12c80e100ce30bc01580550262325c210841d194a326c040877a82cf003c0978ca5084a326c20d805d01ce323c12c80e100ce30bc01580550262325c5d68c910b362bfc78283d31d961b04356412f81ca328402e80e7191e09640708067185e00ac02a813105a2325a072c05d01ce323c12c80e100ce30bc01580550262325c007841f084e108c64e8ca5193609f47734055801e1c1465280551942107c2118c9d19360ed477385ff170101563828ca5005632240338f7f0946326402a80e5193901560338c2f016a01740738c8f083a0e7c64d805521a100ae0338c2f00ba039c6478005001e2d6c09e813f055a12ac25384af193e328420f8427084632746528c9b194607f419e8ee7075a09dc648817f1d961b047c689ad0056326486e903d0aa904260728ca081cf039c13d805d2022039c02e810904f2325c0338c2f075e328c64c89ad0d921adc118410981ce09cc648827b194a01740708067185e328c0848c8d043640dc2e3871919363cfc21489ad1931042602e80e71946019c6178273192209540708005039e04247e98c99074a26b4364812f0d6e0a1410989c4825f019c617842919320e944f84109839e01740338c2f01ce095406680c5000a326c08489ad1932013419a8028821f0a745d340e781ce3274007842b01eb07f406740e780ba0a0400781fd019e082c02e843d050209aa02ecc9300ba328a055cc9705623d02037c033073e039a02ec067185e07f402e859b00de323c0e0826d00ce30bc0cb80aa80df01740fe800f0b3a03d4652405d80de32940fe8067185e003c02e8c8f04ce059c5eb80cf192204bc13780771e0a325c7a78ecb0d8206cc7f8810f19122ed40d182b10e0a08d20d9c067185e0e941d68c99193e3dfc3828bc71941017602e806f194a07f40078e4f04da07f4002800f0dae10dc1c4838d0706327465081b30056392410182628367019c617826d03fa003c36b8c9d07562fec364869d0b7a199c2b084eb193d01760fe8067185e003c02e8c8f04da1b5c0cb8c9c832b39e4104405d80de32940fe8067001e059c5eb80cf192204bc1378f05192e3b2c3608067185e1b840338c2f1fe20174019810f19322ed419a83b10721059e0338441185d03d6138873680df07f400780f504e2327410680ce80cf019c652806f032a059c6478bff1c25059e0338ca507d2324c0378167191a06cc3a586b70462325c3a48f4f04b207147fd81f882cf059c03741b3832a328c0338ca507d2324c03780ef193a038421c81b31c6e0e420dece9f191106ce19a833d1932326c1ce8808832b06546488067194a0fa464985ad191e16ac2cd806f01de32740fe800516b63cc464a81b3191a0d4461b41b3807e0744014829d0f7106560338ca507d2324c2d68c8f04b2166c03780e11e0a3d3c38c8beb191a059e01f8e3700d501be0338ca507d2324c21c81fd001e033c12a827b04ee09f46478c91192e0724037859b03f63d3c38c823080df019c652827d192e066413b8c9100ee0fa4649827b191e014c12a80e102ce327411887190e2a3d3c374817f083a107c1588c9b1942322419e870a80cf328c037859d191e166c03380bf17fe0822033cca300de166c0b38c9d0b3a323c6cb806900ce1d1a0b3c0ef216d01be0378437194210ac2b28c9c80df07f4007806f191e059c64980ed1c9d059e80f815b81de433a037c06f19422c7c2138ca303fa003c2788c9304de346a037c1fd036601bc05a8199032a325c0ff8c8a80df328c0fe81b300de324c070815b0462086464b8c89172210843828c9d193e0edc378415b80a607f400287190e2a3d3c53781fb0e7a326c0e18c8d067a00fc014406f83fa06cc00780ed17ae346c648826f192e01bc158810f191101be78287030d3203b40378f050e063c940e48309043e17d42e3874d1936038c0de8ff7193a11240b3406f800a003c0ad8c8b1d1a13bc2858c9b084a01bc37f4219800a08c464b8ebf1929083e0028544841b10ec88b420b9926038421c8431194a326c10481cf03ae32345d88c90832f076c6508b5b17b6323401881970862326c65183ab01ce326419a8561193e0ec41c984a1041a32520cbc197001e388a0edc00f086e076c13681971c45076e0ed8c9f075210dc5ad8c93041e0e5c24b84af095a32245da86af0d823bd41058209055a09e409981a3192d083e0ed8c9f0752038c013832d066a0cf464c8c9b083a2f947098c9107aa32920edcf7f01fa128c64c90d10066039c64d41c1801e065c727419f833e40fc1568c9301c20014007832f192e0ca40e08c95058a0b1c15d8c89195a08fc5ee41c1992e324403e8c8b05da200a0cfc14b1951) (ReplayFast.packedGroup 6 0x27b2120c11f02323d4211fcf5d17a908e620c85311f46104211ac1bf152d08ce0c68043031508c62e68bf905e108be149821f948e427a10dcb3521bd08660219002841f010c04f420d8f720e4a07bc69501ee2dc4154420b8ed619e20ffc46b08d238a20fdce670c85076e1858a8483b3132459641d78046005c0fa41d1807e01aa0e0c2fb157106f687282a883672fc42ca41a7869e3cd20d0c36d1e51067e0f68197823e0aa20bfca9f05f625ea0b9c2ff05ee25ba0b4c4d702d100360068ce5199a08bc66e41698982132c58d41678a862c8a0a2c135123e12d449340db81b62f7a09ac4c91f2d04c648484c9122904be0648208825b3204642869f18e5042e12f874c821311743268b6b092612cc1a3904081fb116c88640f786ba0dc424590ca81e70a5c08c8b5c81cf0d7c87c40e58bd6165a068c3af0c2102de1098291062a0be417840b58c6a18cc0919101055202ce1a38ce8815b0d1c81540ab86062b0a054c53720cd023e29b848f0776440203ecfd90111019e39a818880bb11541a7852908e1016e1af84ea80b3073430d40558232062a027c1ed024a0aa2019c0eb013900c62f68c20805718fc31882d4801f2014186831511ad00360068d89047235ba006c23d046635a2004c693032100160d5818880070ff45bd801b1ff1000600282ad0012323c02a8c89000200ac0018f91191a07648944005800a000e0018c92800b0024647800100aa32240158033192e001464881d9191a073c05640058066325c0048c8f00aa32240338c2f029600ac0688005001e075c0068c8b0a2600c46468241044500ce01580f1193a002464780551912019c617814b000202dc05980d104d2168465280590d82098476d400d9786088c7468533011d002664a802b0002097c6488265192e099c65282af193a096464980c1001e2d6c14584f90aca32847c18f770ab20ae46b540038002096c64b8257192209746528259191e0cbc70140018002019c027802b01e6002464d8055191230bc02d8c8f00061b0477a8ecb089e0f4c5c084970b3634c437e400980aa3224033842508460022001c05b191e01546448067185e052c027802b01e60034068805900661ab40018c990aaa3d342cd84971ace392c37e405b801a00ac05f8b5900aa32240338c2f029600ac06886d10d921adc0278c93001a00ac1188e9d192d013e0068001016a0154644802b01a202fc0338c2f001e03c43618c9d194a107c027814b1942323c7c18ef7192d003600080b500aa322401580d100ce30bc156800d1fe6323a006c2ad016a0154644802b01a2019c617800d191a013c64e80f10296016c780819f01ee1adc0eb805d1b0a329202ec02b009e32740788c93084e08c46508323192d013e0338c2f083e10846508ca50b5a076a006c02b017e328c0e7805500ce30bc10485ad194a10843828c9d193e2ed41d6844f113900260848ca48003000401580bf001e0c7a000c02b01a2019c617804f00aa322464b81a300123c447a78eef0dd21b0400080c10066326402e8c8f05620fac085859b001a38cc24b874280bb00040338c2f00ba00c464681cf005602fc103405d800201546448c970346019c617804f005603440048005001e3dc4778403380ce30bc019802b01a2019c6178005001e3dc402c4009800201546448c970012323c15887fc80131acc000c0551912325c0d1802b01a2019c6178005055a0174647807d00ee01e40048c911936075c0008c991fa632340a5805b825a3aa4368400180fa002400082ad00aa32240d1802b01a2019c61780a9192603c464e839f02962f7402d40a980fa01dc648802b01a202a436486b7050a08b427a40a980ce1c6a03ec2ad00aa32240d1802b01a2019c617804f0dd23c4436086f51dde02ac03e80a90da6324a055c0551912068c0158067185e00140078c9d01e2324c38983291916330441e40a980aa32240d18067185e00ac06880bb000a2d6c64a82bb058e02a4646803101fa1ac2054c1cf174d01f60338169185d017602a8c89192e068c01580d100ce30bc77b80551912019c6854055841e12bc65084a70ac6327a015c05d005610dc0a28ca080570174771820f0152325c02e802b00ce30bc0078055191206740d28c8b194201f43bd81a080ab01547848c9c815301740d181a70379017602a8c9d005601740738c8f04b2019c61780e1000a003c0978c9101ca3264019839f01521ac4360807900163b2c64d81f908620ab45d680aa81cb04bc648807f00aa3274015805d01ce323c12c8067185e0384027800f066a03947888079193610c45d680cf192e09dc65281310b3629dc59c87b48263039c647862d0fbd03960978c9100fe015464e805d001e03940988391175a033c1c78c9704ee29da098c12f1922003c0b986ab192d04be02a8c9d005601740738c8f04b2019c61780e1009e003c03b81c90e9a2f44788859b1f963cfc0548c99066a03945c08e610722326c65280cd0b8e35e410f83090e82325a072c067185e01740738c8f00aa327479f80a919320e641d88134815300cc1cf8bfa80ab00ac02e80e7191e09640338c2f01c2013c007842b00aa328c0fe80cf04ee324403b80a91e221d3479f859b135a155464c40a980aa10ac00781fd019e09f407240559946015464d8079194a10ac015805d01ce323c12c8067185e)) (q (ReplayFast.packedGroup 6 0x14dc70587990e4e154c2d5419b846a1f1446482570a6e0bdc4048c1b024630340cd895b158e12cc23d8b9f0a7a150456483ff21c508d611a88d884af232432987c510e20ad412b8ad7173e3994606853d0a821e645638ac90e4e14cc7178b8c84af05e445b8256856b0bdc56b8b9f181a14f42a08ac70e022b2212bc1bf0522382c5cf87090d7a1e643d184270e4e1b9c88385ab1f5e095c15a48718f8a21c47e78c0d0a7a15045558aad0e0314cc2318b8d21c613b44b0870107162e02512c09b0a720632464ca7f037e2322483c3151c1e1c944838e6e935b04ac79949078a7a241c68249658a823b0a483c1571eb1104e56681bf120d0ad60708412855f2594247419b935a026c157410b862a0a4432687091c161e643cb87a3173e066c393871f0dce109c88382b51f5e038408547c58f8a29fc3e28315152d28866a3814b18e528560ee8228941b06fc46c49f78a4e1c4a4f9c04d1c1127be22d90a092b7124c3bc846108be07b40f380288ec31d844ad8a96939b43ac5d349ad8a6e123c24a845f06ee011c0c849998926388439f497b83ce38221ffc53709260ffc0c8497398a2062a404c809152e0bf45124965824625924b7c1ab03152596320909492bf0984154495b85ee0bec4b9495197da188c55c491f8526098a484c4311f592316268881090e32aa455748539cfe421c48b48478bda026c128483d8ca61c4a41cc5b313dd20462188c1c90130be417b8a328de30db424646e98de21ba2403c35914c5201608f90e69007080c85547fd820204fa3d6c7ad027d1fe60f785eb18511ed62ee851e8ef31de415447af82462cbc32091008f3b048c5978641091d15162f485448f1b19343bec52d0e25053e2978b60810730cc665814f01051de632084928eef048c39f47758c822cba3b5c09b0bda094a283c5dd0a0d1d360918c2322011d2e4f98a110b6a28523a4c04d10e11d1e2dc89cc8e8b17a41b585351e291d061b284e10cee1a443498b868e7f14dc24a473d8c6218cc2708b408e7318443098a61017e03342288fc0839f15e40e785928e6f3eec12547358ad237e2399c37906ea17a477d472f80e601e465f472d9c12124a0b4c78d161d05160b4814488d31a04321846b08d200a21a1c343148d017e1c0805f00511abe31e86ae8e3700fc03280bf1d2a16b401f806501de073430a471784b6171238ac1011f2604fa389c6451f3d10d621a83e08e1f38e485c40dd81ba3aec4d6470b87562c02384ce0b1c223f92382c44b1c711c0e2b1906a8dff117423581268dfb317c00046f38de6062237dc189032214cc6ff46f99d0a0c6a37ac3530b411bce75081a88de3125c48084c1120d07c62f581f103d232ba375c529069e1dd40d346e99202249c26a8b048dc306b42198e8f004a3e9236bc6350c7e16c2369c4151e7a103a368d10d0c7a2d22364c21105e90bce393875f05e618ac70b4015802a316a363c54105e109ae2a0826a833b1c9c37c819d05691b0e26884d913091b060a68c3c8d7f0c7c1378ff483e307c42c846b78272044a359d04713bd07c659a81f10b311ac60f4907e84d70574290826a860f0c1c184831512b91abe0898f508c4b0c242e18f2d0e4a18942d5434988c60d22356cadd0be22b7a1a4c34907c91a8669181471a7d0d26231834917190bc61848fce833b3414178819d1d823c120bac17507e114fe18a8f7289370c5473744598ca2116429f8669212e126a212c52f084910c62ee8430826b135c09a469d8cae409a1eec3dd14b916f601185bc8d37091473946998a6a427206bcedd01ad1a2603d8fb88c5b136c5a846098a5e2cc2302c0731d5906a60d48eb4880f03ac20345fb8d1a1a2c30883b70d020e142a883d1076a158c1e545f59dae1a822e6c5e70d4d155e21d85568b8f196c2d845bd802e1e722ddd09b20c916ae17b8dee8b4314c4574459d8d0235aa2cbc299209516562dc8a0c887f0cd421f456f8a862c0a2b0c0491ced06760ce90f487ff011c19b83ff06ed152e0d58bac8a9318c431f86370419151e090811b1ea115161b0840e8a273e9c2c6450b8a1606e40df89808a173fb447c45078a4a0d3c264910e8a0b150c5ca44fd8cba137433b44f98bce1fe227bcd110c662caa278c5e906d62afc762863d0af2440459b8fee89df170c3928d048997150c18a8f2c890304ac24044ad8a822e52245c7430785120618a82911e65078610181e08883195c1848faf1d5e1a92218c529205910b63228fc4884b2e0c2148b30883b191c2da856f0bba391c87b441b86d63c320f2c68108ba40ec3ab4035838a08f401a81e487fb175c2ef8a3e8333066c0cc86be87d3153c2a343d58afa08aa1e7c1ef21850e262f08e1c86a30d847624083810620e4655434993321c02197d0d31b7109e616b82d904f20652194c31b1b710c8e16f87a8863b120434b43198612303c18bc55f1f9d0c1626b8b3a85db18a485842d1805616c2163c1b10ab1017625a805c85730c247b942af8a6e0642142c2930c8509f615082d884f7182430242778c7e0a6c14c8273995e3b12136c361220909ae74387bb0e4e1d7c27e82f284b7096c4a982f712a1096e17e82f912c905d60b88175035a0f9211fc23f04b627da041c083107234d411e8d3a84c71ee41c742618032008c093425d8046009c83b885306f1096e5ea823f0692) (ReplayFast.packedGroup 6 0x7f42d886150c7a15f42bd828101ba44641818e9304de255c3d2871107c60c7c03286af0786045412083471aee191473287990f461d443738477140225ac19585c50bae2b6a06ec57d052603748108137063e3d4206ec13f0d8a04040eb90c281472e9c04ac04b0551017e018844f08920c440fe809501460814067880d0406081414983110062198c0fe85fb0c860e047fb805f057e255c06e8e85063e201437f8e3a81bb0a3435e82a507e638ea02fc6631fee00c41c082930bf6190c1018205062207f402f8e1b05ae0434236802907e60c7c14686bc80bf198c14980310bf6190c7fb838104060814188864d0cce05140fe82c501ba0c7c02f81b481bb39943cc864503fa292c14686bd01ba0fcc0b6898f1572096c17f83010382288a06ec453061e075c23640a3812a0a4c01884490cce0c4427381450cc616c42f78381076e3fdc1e586430cce0c440a2829301560c4433381450cc60b74628810d08da3c841f98533218902561888663012a16a4149802b05b206bc0fd40958b521694188864d0cce051473281fd00621124227857b1ff215f431b863d0526139c15683b701ba0b0409480c903560f541f180a3025a1e4429d8805012904b62f381fd0d7a093c126812d2015028e0fe87a50d7a028c096c80512dd04a6181864d0cce051473284e71da61aac35e83e50252179c12682a1188a42247e741298d563b4c33384e7028a07f4094812d01470c14051412d900a062a094cdff10c6046477240dd80620ebc1db81fd06221124227857b1ff215f431e82930cc60b740948c5107c61aec06e80c9026e3d44096831f83da0aa4119c0430b9904b63cb87590f321914525828d0b8a1af4119830512d63db44ed40dd8cce139c0a281fd027e033c08082551dca08b4144812d14e603746d84311870a00c2187c7510d76292c2e282a9022a2014239896a859f179c12942b385661b6c4ed42b38db60bc44e441fb85260b047e6813e806307ec33384eb120200c421b830e806307ec480866709d600c416785ef1e42154c340845d1eb2182429785970de20aca167c1fb1202199c27580310526198c167820504060c3c7d980c103fa10ac2d786151c12013c146430f8cc63ce41e5891e847f18f42bd823e859f07f42d885570c7a15f42bd8693047f127c2474031806207ec11f85fd062108fe34085510e1500c60fd80310a7a1b3c35982f1059d00c633381fb09c61b3c33180310d26155c3f885390a6608fc2a982bf1b9100c60fd870b0cce138c36782930cc607f4187820504061fc438080c1019601b418f86e9088a185471f803116ae0d0c40246e983fa0dcc37487b9085641c4404470b8cce138c36786810aa63092380c1fb0623198c48f430f8d66199c0fd84e30d9e198c2cd85b107a63ce431e857b07ca1db42a98df51f9e360c6f98c8101c60c44187870a893f049424f46d78ab206b41f845538aa616e4590423f86e608fc53946cf899a27ac25c89e88aaf1b5c2d886370af6098c3b680cd018240d20fdc1fb0bde155c3598ac306120b3e3a38a0c84e30bfc12d41fb83f60e2c149845b04e20b3c15f85a90e2e2bba167c1fb07161b3c149845b2172129c2be91190fe2048c29b8b2f092625bc026818b06ee07d47da86ab196509c60fd838b04e2116c2ab82cf071a16a42528e6705ca1ae6749806c859f2ff42d7427188b6198c36b87010f7a0b6440f813904e107ee2ab82cf0d72198c25482930a7a3f3c18181fa8d730a4c33186b883f70e2c1c681fa859f155c16785ad0bfa17bc149838b15860c0c88c8e67095620a2167c667059e1fc4101838b052607f440284ed1d0a430c16282bf071a38e47338169008a07b40c886950d2614e439c42cf8716199c85c863d0afa13b4167870f0fe2199c0fe880521860114379409592ae1e943578017012a1bea182ca4b0609202640281908e2f0e3473343058c8a1e643cd830513ea28044b58c410a3e2652182c991060a1c5a3dec6630dae129c16c46e994e604b45f18a7c8aaf07f425986e90f7a17f42ff845b052620242d685570a5e2dac2ce86f1023a3d42404c45b103e0e2c41480cf1d26399a3dec6e909661b3e1c581fd05261ef4367811d1ea2200c01446cf88b61b3c24842cf8716198c0fe881502720e347a882cf0b611ef622d8125009e1bc477586950d261ce2380c6d71ebd0b3e33182cd059e07ee2d481fa84e30e3422d81fd21723d4413880cf0de21a5434986bd051614d439c46f1a212123a138c0bf04e2185435e86f10ecd1ba647f84cd8b7213344fe46bd8d2a1a4c30946b98a7a12bc75b456f8ac2124a295c42b04c5127e08e802885a3198c229864105ba04a424f42718cc609bc13882d088cb17bc561441382020b621ffc543097e3c82182c2ff0a550bce23290a0856b148c293898484d7262c1808a4482bb0bec18a8c490a82057417987ba84af066c209423585f609aa0cec3011ac9066e0cd87c50ec208d446482b504ae067426b88ea833b0c141488653037e30342b18f030d4a1ae42d987bb033a1ef2182c1bb13110ad63b08b3b1f9e095c3cc87970e4e241c682898702ba06ec5644235916e08d212bca970376259a11ac7c5063642120cdc8c904ae08d40cd82b511d6135c1828b9f0f2e15044838ac8856b0ffc15a45538a8215ba1ffc4b30a6e2eec37442b58522))) (q (q (ReplayFast.packedGroup 6 0x18c40fe8277041203240658a4304a20412208ccaf166a1642136c5230a4a27d2104c26d019a082477c426d83fa104430a86c504d910467098f6305b90ffe895861087d30824709904c87ab178c0fe8599103632ba1e5c4c909ae2282136c7a51e860b72015c579041200aa088cd9d14710416064902121b503463338031058e08e40fe82770bc6331c6d18663161a15d41a3836906ae0ecc71481eb08d21aec082838509ce05141e58ba308a6044402a869301a217bc13640d18bc6034466341058cc6199c01882c7047207f413b85750bc6331c1b48b0d03d611a41ab8e2915c20ecc6d18ca7070a139c0a285750cc60f2c5d18105021a0444622817d110a2244443907511150ede25f8ab68707198c2ff82050b610d0e2648a4884db2cec79087991e3a2c6211cc3510af215dc31e8361089209b47ec81fd04ee178c71481f303de08e40468383078613c41f788051ca60d0c0b781128473104411c8e3f19c50e0e04e8f2717b10d0e25384e6867306ec4bf431f88f6190a18ec2a116150c462038614861f37ac4a3430583a201042cc4303913a16dc45442d986d62e1488642d18af2127a0e7c2d9039e0b5a166c44d088a033a0e7c1cf16250b2e0268762858f199c01882bb81121fc2159c13f05ad0a2e17e82ff12b109d651e82f9154509c626b84bf124909be264891a84d31774797403180620906120825b914e06fc4ef42418b66068e45481bf13c105d612d827105f60c0451141299eb210cc01e40dd88c60fa2042c595107216544f640638e8e271201ec45d0a5e05d408183f0806300f40188063010a0a4c0fe8125023a3d4433181c101b902160318293007a00c433180850382154422d84db02d90216031803d006218f404280e78922124c26d852f0aa102160188063010a03761c28550810b00f401883b116d5018e149803d0062198c0fe8063010a112422780dd024a0474091821900ca3d441da81290c0e180c30580d7063a190a06ec031010a018c149803d075e037422d80e7009e1e9412084950e7e1af42f781a2848300c41da808481cf00f4018808503fa0ebc06e845f08b6118431e8029100617bc1da873f034503761da8490810b00c401e806301ba039c331829303fa049408e8f510382048c1208e5301720212120ce9300c502161078065078611f432185fb010a06d2073c663052607f4092811d1ea207041aa835f0906127c828864304061a343458e930c3601941e440dd81ba00c401e80e700c508fe027897a81cf199c74980e7047e01941e140e78606039c0fe84b308f2256c3d280e388ca185206ec0e303fa00c401e829300c603743318367076205b4230847f1c12200c1c285ef1bfe062c0d1416d8c861a3c24740e3806200f403183030c7a039c1c180e281cf124424984b30d2a1a4c232861081c7018c149803d00620d9c0fe8e9301c618542ff87a712ae1aba071ced31f6a06bc35740dd88ba3d64304852f092606ac1af8e7d1f15018e149803d0cc6039c06e81c100c611f438e864280c7198c01e829301ba070401880630147394c05c40638cc600f414980dd038200c407384db0966018c0fe83830dee0044321847908f6256c05186150bde20340b640a38cc600f414981c114961bdc008864308c2193414090210f5a44643448e8d031239943d180a30dce038c55c827115c507ee0dd8161837223b2096c2ff12d9037601e803101ce136c25980630b5207f414980310cc6199c1c182dd01ba04b430a40e780c600c401e838503f60a4c33181fd01ce04940b084831c120f0c101871505b905860e08e830c860e0c52f40e78cc600f4149806300620e140fd81c10cce07f407383830dee0044321823f1c12080c40182dd0bde1eb40b680bd00ca0f0c23f827b02c108fe1b383c3007e430a0fdc293007a00c4331866703fa15f42d4823f07060b7434a869301ba186a0e0c68108ba190a031c03d0062018c26d84b3038204b62f783ff0259018e0fe8031038217fc03186030c0e111c2248293007a198c21286f7002207ec321831d007a00c41d7873f0fe107ee14986630c7a15f42bd85a7093e0b74248813706ce40f20e0c031076a00c401e812983fa198c094820500c6080c2fd829307020ebc2d4849f01b6125402790210d7904a60fe85b10c7a15f42bd849f025106d61e480d683470ffc4bc4161897e15a42b18dd91b56276a094c3b5075e1242071c3391f5e2b4206dce091855018e223844f019d017e13a83d4807b00c41c1805f0062199c15681fd00c60c440a284e702520b3415d82cb1a8215640d68d6100ea03ec06d8dc50576038c1658db9059a35040d182ad0702203486e8dcd084209a43868c4b028e00f469240db9b7235040d18d41076e0ebc6358c4b01b63702094c66706220514031805f0a7a154434080a38b5e114c159406380be0c4442182930cc60b1c16e405f80620e0c333831109ce017c0518205040616a4406866300620a4c2fd86150702018c2f386110d260a2c33381fd015601940148469078604140b08fa321863ea420a406383fa0a34031802903ea041415440ab80320c7a051c6670622051409485ef0b4a02ac0b6406383fa006400b806301460f0a0b6c03107020a4c32686631cce190c73287970eb20b44096c9db15860c244e441298cc60a4c02f83110c9a199c27381450062) (ReplayFast.packedGroup 6 0x22ba2abc557146e0be454d455785fa0bdc51442fb85f60bfc17b887e8aa7220418088b08a7725741808a1a85f7220417d88d68a5b3dd454e451d98362aca26cc4d9147e0be455244d985fa0bdc51744cd89b2133225cc4b912ea0c0451a44b985fa0bfc4aa43b7876e12e426888de89e313c454c82fb12e9145e28b8aa505f6260228bc2ff05ee25c2278c2ff05ee25a2094d0a51c7100f601e83e101962e2c09444e3869a0d2c55844cd898623c218fc31f1469122e0df90c088ff13ac6e540b381661d32237c6450ae22ef4237851688fb078c608447998361ebc1ab8b2e88c71a045f78463214111b60f182a1208a1632232c5210e2506863208699052a127c0d090e4884b00c441e42c78a6e0b1a194c527111908e61b281230f5e44040f9823885b317c438442978992135c46642758bd20b62120c88d0a5a243a09ac4db169d01661b28b0a8063016401880050cce07f421287f080c7127c861405980b2001433382e1026a139c031405980b2001433382d104820e140184063800a018c194415d84ea0bf417b8a2c82230ec4258405980b21fc42f180050062199c0fe8297168a43a40f58111004a05720b3c54102cd0a5e31f8295052e09ca02cc05904810b1e0918b4a85170a2c163897c888f1e1486880b8888b250c2ec894c84df135c13742af82460aba02cc00500b21fc4018866703fa109617083d582461d341c4c2a506af0d9c1aa90e484ef048c0a7405980b209dc018434387aa231a18bc5291501016602c8063062d0c4617c88b082170a8c155811f21c9041640282a880b3041401880590686199c188810b13860be441a4059820a1fc401880050cce07f402c8f0d161a0d5c0ae40599496016432983891571104620882fd05ee2862208ca6b05f2286a082c1050713042c4e1826b85f2267a085c2fd05ee2672082c00500623f642248311061e042c264838880b3041413582f900b10fa6292852712850e261f48389181d0dae1b58a3687d3382c3d186e70e12407c84943d591f222c405b88d687130e2450e85d7143d0e262ed85df15250dae54d80b715bd0c7e54c80b715a90c4613b8c0e861f0ff48148af08607084c4cf4063800a058a02cc059020a018c2ed819a85930a544af42b589ce0f0a13bc385026909ae00289b083371324607410b94aa294c2ed8b1c820b00144cd4063800a26da02cc005137d00c6031866704ee0b240188063061e19144a0810b13ce26841c48799102e0c0a018c00500c60c3c164819b0062016432782b5134225044f889ff0602041202cc2b5152201641358afd0ca6132455c42c980c60c3c164866704ed0c3e0028667010a0b4617087f8806314d42f2836b0e8a2c2c08e8030859316dc03182c913560c044a542c98592194c03182d0859316dc03182c884f3284c4de89ab139e09e44f042d18b6e284c4d58c2d12950b2600289bc84ef0224042419b80c60212085c0051369018e002866700c6042c570819a847307ac70441cf8a6e048c25b879d091e1184714410b8216001411c85e3157e073a124c5c31c1e158c7c3423980c609da104c35d052a127a031c20915c2018a10cc2490621018e2cd85b904721acc03184d304310826104810b0bc62afc00281cf839e0e3c2fe8e3f08561852163c3011475082626985b90472382c73182c682bb0b84351410b84122b841048667000a042c0e78f9a821708240ae86670112166c4a282c9000a27644db810b138d057610480050cce073c7cd80050412073c78683470cce02240ae868705920c3a0e7cb0d03d63c3402681fd0aea19840e7838d0636442c3218467174d057610485231e1a0d1c0ae864d167e254475e89a50bb6281a0aec209161a07ac786804d03fa15d40028661039e057423489b3136226e417842c986020bfc4cf415d83fa08243308b0d1e1a01341a38667011215d40f581cf08d235dc16489d1129a057450542c98ca60b241688ab90bb624e40ae89a685a30bec17c89388593267449e89cb0bb60c0428e42c79352283c05b806284f3084c3f942098b3608243594277800a199c0cd4239800a26ea104c0050cce066c26680630412086617b810a841300144da85b91375073e0fe838b21c906be2c7831e82d70d6c89241378aea0cd482b41058bb62ae206ac57705a103462f586b0805718c431f86370c7a09e4080813f019206bc0154059960e176c5224031957e07f42c8863d0c6e18c42b74009836a0042002c0310bc60b1c0028e5f0af20d9431e81fd157e127c88087f0800b034401882c70cce0f2c11c85e303fa04140f981ef03d60444012816b09ce1fc440286a3000a3144164818b026e1a3c3d6858f0e7602340c440058bc6044401285bd039e035402c8009000a1afa06ac08d0142030424540598012016406a41cf8bc604440128447072d03562a88009188a0fa48448d8319fa32046a88ddd01aa3c620b5c0310bc60b1c08281f303d60444012866701a208e40fe82770cca119c09c81cf0542044c3f885bd02d608241da8afa822307f4208410583fa00c42f182c70b320da487483570cce08e440d80d1020a06f42e68219022104163338031058e041432681fd0bc616641b490e9068e08e41e5826d02ea2ae45248deb12f1041601882c701a2199c0fe85e30b320da4874823907aa206c09c85550222178c2c985990aaa)) (q (ReplayFast.packedGroup 6 0x19342eb8bbd0e260d1c290864e81e7042c0a280f30ca602b4018818f0cd61e643cb87271c1e090412b8f0b1131095e4598fe50be20e1445f4241831e194c018866b0f321c9c0a280f3015a199c5288f0b076d063e08580f300623e3c3cc87270685051607980ad096600c408581450482095c15b818f01fa06842b3883c8343176c2ec88b4831f194c018866b0f320adc259864504de063c6208275034109be32980310cd61e643cd82b7096619141b28b83055e176c41e8519091a2d34083845f04de08dc71486d0855f12fc45c42578482051408580f30ca602b401888b11102154c2ed84b304ae03f43be88ec84af12cc26688eb06ca2e0c23288f28483051405684b3039d051608580f30ca602b42598031028a19ac3cc87710e4e095c22d82af0482298c1a38d030d31090615b86530062292c120883c856f0bfc17e887a855f12cc7364257815a042c0a282570062194c15b42418cd61e6c3cc864504822ef41a38b8304df09bc6208521121909be445851f1109095e056821b8966082633380b2828b042c44d40f38cce03cc0a282e1041105160a2810b01e602b4018866710da09bc2eb821b05fe149c41e421b899223ba0a2c667028a07bc5fb821b06ba0dc48728bb2828b042c0798653015a12cc01882af056e116c0a2825705fe0b6441e85d712090b6628c90430651095e2698882828b194c3c2814505b21e140a288850a4a095a15bd0a30bae0adc16cc2ff13ed0ade25f8888855f220447a85270bae095e32982fb0e2506de0f783650435068648584c311f9063e44484c3110505162eb85d9121d03ce08580f30ca600c433587990f02199c05684b3016621d40a2818f04de175c2b88bbd1c3e0d1c0f1859502620d3c292883d05ee23720c7cbf703de430c0c78bb28217135c05640f3815a00c408580f2831f047c35140f38cce12cc0598ac50fae23bc3298f8f0f321e040c780f311e9063e2eb8571177a387c1a7834703c61654476410b8cce02b425980b309762b142688031153630641c286ac816714dc15740ad821602b454681bf11a902b608588ab0216142c0df86530216199c17080ad09b2037456f8a3f0cce02cc2e582d9031d02ce578830f016503761198256815b042c33380ad05a22bc2056c10b0cce0b84056810b10b200c432986690f321c9c33382e10166177456a809b03422b7c2dc885908aa115c5738aed01ba15343628aa51966084488341a18246068485640b3806219a43cc87710166076456f40ad8062194c33487990ee21a1434380b315be10c466f8b6715aa02b456540b381664322085c10b112e0c7c08581b7056e00c4303899b0bb60c5a18fc031021606dc15b895d0a76286c2ed86ce856f06dc085866705c200c418f82b685b30b64044431f8cce1ffc4cd82fd0bb62d1c18f85a70112009c012857704e50c7e12b83038a4626da15bc10b136506de18182b7021606dc29643178d9e24ea181c10b056e06e44ae42b7837e042c33382e10062208c33782b70f322a243a88233079e3a9c2d38a83022a0d1c1ad831708ed0ade2b885d70cce0b8433790010f32078c3b8878121864324681811515060d1c37586bc84f3074468990c284671d3460d835d0b4d042e08587f084132fdc0f783cf1d4e0a8c10482328217042c33380890cce0b8408583d505a20adc49b80311b96363c273838504f20c0a16cc16b07da169a13cc2d904f10c0e18189c2856f178c33382e118510a3e090811b166908ce86182c904661e1a12bd0c902461d243a6410b8216199c17080310636217c6de410b8fe2199c0188653056e30440f18bb3063e41047058799051e430c08a82e1068e1d343a887710f2e175c1b585390bca2d0c08584251a1e11bc6038257176e20f422482f70b4228aa212c5d70aae159c212436b8ca6382c3cb85d706d6242423786b310790dae2eb855704da20f218fc6670062194c15b8c1103c60b8482083470e9a382c3d186e70f321e0439385e70d12401c3c584e30216095c6e5837f09cd0ade329866705c200c433482b70f321dc439387811dfe078c86486bf00623bfc0f190c91a060d1c33383e70a7217945a1836b0216343c12b8381063d0ade018866705c2194c23e85710bae19a43cc87710f023bfc68181e3068e2ecc2ca828f052a173404682b711da141c47742b78636194c33487970e3e0adc2458909062a2a6215bc2b70296319223ec47d21911b3e2938b468d7f276448489d68d7b165454046bb837e23022e5c0310a461364389431f863e179422483ef078a172c53a85f115e91ace17b82fd144d1ac651a82f915311a8e1bf90e48d3322f478588e28d13175c34441f197ee17ac2c9863f03e11a266088571208219860f183470b2907c65a290e881e703cc0f8464f97062342303c2ff05fa253a301c5db1c3914b6296895c843732d410d80e50c7e013a2ffc4c910210216042874a88b312fc22c425d803e097228ec51d150d0f5660d83d4839f306c0e745fd8afa200a2fdc1ab1d9d17a629b879c87bb14c41ee416b8aee05aa2dec0750e5d16e62918b3283b3148c0ec45b7852621aa0b2c0fb02c9097600c825c8b67099484145b18a623d5210dcbf70435169e351810a8b2b211c85a89628af7142c2eb856f8ade06ec7ce456f92fa06fc446452d837e21f2096cf75025a14b22acc2fd05ee) (q (ReplayFast.packedGroup 6 0xe4a338c5370fe1044e85787f10f5e0c7401981128c6b1aa415486350ced0cde14e804d03ce0cdc33a867318b2273219bc337002a048462c86710efd19f629b895a822712f42728112863b344c046806d0cfa0aa405e853320bd03f600b80fc854f0a9c4ef43178d2619da157d0fb05fd044e18d87c51bbe37446b88be318e500ce8578032820b041415485930c6a416a019c033150e139434c4033863a039417086990cea06cc0f9829d0bc62df4762863d0aee2cd41be8033055e139418b814f20f6050c767811286fb403c3c9837c8d330b843548b6c8cfb02340c845bb8b762272072cb5d03de18fc07245bb837e27522a4c8eb0376220a127c0650e363a4c16a412f8d563b4c12740c9825e3a1408e80c90f510a3e1b2828f0b2113c686e802902d2389c15944958cca1252159c29b05650dbe2a490af0b210d6e1ad836f21b9138e08e84e28697198c1a5447d88fa22b2134c64704d108f62918a0283f7197c0fd84dd0cf907ee32f81fa825f0a4c11e8e85025e079c3d444d38a3627ea209c52313b10a9e4ec834d13a908f61498413047a0a9c0eb80c99b5a3a5c74a82d7019204fa209c2930f523a1408f811902be36b211ec261025f04bc58984131b5904be16b82d5025e1ff2000c0010dfa08f468f44c5913e0d3c450449585362c5a0d8cc51036203e2090c6991e2e0db4090849489231dcc1bb849081f314bc07c444383ba105a07cc45d01f10d8e33384d30a36418448187850b750d2e80e81011b590ace23386b680ff01fc03d824e83f70a4c00e80c318ae0aca0bfc0c9019618020b3c55102ce37220b9c539012e0d8a067c0cf088641a2098c66709ae04c2096c527085900f6303856f03f613c40fd80ad05260aa4357812502fe0d2c0ba82fb025a38343cc87810a2e179c1078417004e084401e8a75079a05ca0bfc1fb015a0a4c15486af024a0d2c342800502ea0bec09684c50f321e0428b85710bce083c20b8027042200f42e883cd02fd0d2e1a586af015a07ec14982a9024a116c332800502ea0bec28b84d70cde1e643b88d03068e3dec34a868f082e0774107c20f0d4d1abe0fd80ad000a0bec462896a869702b40fd800505f61d8428b84d706963b8223ac34f08e907ee35886af03f51ac63578975037e2212357c525015a1774356c0050859082608a8208816714bc05940f3803203ca0f0c57d03c107c60f781f08d33117c40346578e7a1d02312c2f70c49132e32b84ca86330bdc18c41098a5e0422282c6570a091a2629e87028d0712cc5c141bd804a04640de4661869e1632107c043041d194e0668e888533080c16e428f8c7a0a3c88042538a6e04840c841e1853207820d8c1b11eb103b60768252841f105c10780bf0455193e7ea81058c7e15dc2bc81048c0f1fc40568293168a0aa408c8fd503fa2cd22e6ccb51669172e59781af03c916e60eb80a18316064402280a08b4f267c2ed89e28b430cec2a6456780f617321a2c6930689154e0dc8952897f12fc45684c1141115367228824835f147411981cf150e0a740d7446398022e0c2318b6a8a7718fc3574225844a2ca4164452d809e0a8c0f3826e8a4307ac13944bf89ae12fc451450781e21142139cb3504e5138e09289ee896f064425b818a89ab3d4472d44cd859a1852261c64915b50e2626d845b07121242043c8770fea212440c8867010e21ca0a4c149000112ee37e8d18884b047409280290676109225bc0470141122e293887a88fb06fc47d81b9130511be2f2844906be40ca232c155029a3132231c355093d0fb669781471a95052e0a58d4286d70fb4449431f86d60c7c6234431977e43ec3084425824a40ba050c191014202f474644198d023aaa185c6b30d61076e0ed831506162a7220bd12104990fee8608309061a29c21f1c4f307c61a541578fff0e210fde0a68d3e87db06ec47d43d59ba231cc1d28dde856f0adc2a943cf8a8223ca19cc33911ed03e607c84f2876f18ec1d6c1d11a260aa2125cd8704950aae34786810d1a004488582aa8753118c6ff43a79a0e0aa21d0c7b31cc218421b5c1510296343217fc36b05fe0eb41d083a718ed0e8e1d18c3083a71a4c0e9439b997a345400042f387ee0bcc014436b85fe0dac1d1839b18fd0dae63d83a91bcd003600683ad18650d764598a57099e230a07ec02506f103de07b80fc8687135426988ac802b0cdc1b980150eb6048c2f489f3091d00ae2ba802a85ff0bfc1a1839d073e320a1a1cc7d074a37da19bc5370a720dca18fc14718a509be872826e862f14d420b430f9906052c6a942ff9bda378c1d58c7885b3012c1bc425f84be099c63142af87f63fe2155c4190ded049e012801b024d0a5e3dc8e4904c5095e12b829707560e74633429798da0e7c6e142759a260744155426f893e0a9212bcdc718d20e946df40b388ba02cc19b83f084831a0c58a9031078a41b202dcb6b00b6053a10dd0d1081d08263b887510b0a189c23a418f80fe01ec128414588b6298a085c571177a198477f40fd896e1de41b890ca81e7079c0de40b388ba1cc47ac40ad81e602b408580b309922472059c0f3015a12cc33380b30a1503ce05680f3052e03cc08588c7015a12cc0188145031e03f446585d9043621f417f878c831f03cc08580ad097e233a0a2c0f30216231c05684b30062234c104887d05fe) (ReplayFast.packedGroup 6 0x23ca21ac597093d104e20986c31ed5104e449898d099e265a1ffc63716c90fde7f0859287db28c41848a4081d303a430b43b38bc63b141a083fe870318f42c784928057397c0158e848597331c1658efa836715cc2f881b285230ec478641b38bb6084c14881b2839b07341d98b0a86071a2439a906a839b0e1401f8065039a0e02146c43b1575036636b85508117036436a808a84db04ac4ae423d84da0a3415680ad047909b613685e50fde41bc269428d86063a641f64253982a1794044816b04a611241a881730af20a3440290ec87db08f41fb84130612157c1f64433855a02b21fbc523138d0cae7c783090f321e8c39386e7144a0cac14081570d9232ca1f6c0051e050f8e31d862f05be0c8c12782e487c3197c80d4339882a0ce21b8c63706e106d600881b51dda0b921dfcabd1d1d0eb629b812312b50e9e57b81bf12690dc60f78fd486d3146c256428f851e02221a2c659062a259219bc6b518910cbe28d85c90dba3eda14fc0ad154d000600084ba853301dc3c740679886019a146cb352249044e018859e81df006c089803b00d203040778e9d055508c60f7860683f30b7c01941b3862a08c20a9c0311f79050632d86a9006619e2068c6410c660a62040c5e31fba0f7c2f18fdd0282020421a86148103178c7ee808107c207bc71f40b38a861102040c5e301023f542cc80b306e21732059c5e31faa3f741f085790c7e1664059850d1da20e9c060859906d2187c51c86a71c7d02ce05985e31fba18f483e834507c502ce05985e31fba10d2059c5e31fba3b140a080810c220f8434980cd018210cc05984f316ee11ac068828c8283178c7fc8429182d038e4f2830913a500d60718035066e0f046ed8005028207e201ac035066e05040a980ef00ca3ba401f81b282a7038c0a98dd7029a351438a84af20c5038e19b8141053e038c2b48dde81c705041d6843d03f212cc14080e2806b0cdc0a083bf006a0a7c2264035866e05041f68035053f00140fcc1bf13c900d61df83ad066e0ab4197808d1ae633b414f81c5006a09640fc429f853e35f21f6c2a1065d0eb61d683b300810eb61d6833702820fb47c081cd036711941fb844d000a160c0d98a1082a7375c0a98d2887ef37440a98d2687db0eb46d381531a423ba407785691b490eb61dc84031a2601b40358d21017a005c0a390151a790cde197814105c10cbe1978f490d420ee4036806b017a005c80a432f9b72054c6918ee901de0cba0a0c33702820eb46dc81531a46344c845871482833d2419b86a1172605021d6c3f71b710cde19b83ad07ae0ee40e843ad85be0fb40a0843f08c20eb41df84b70b060cdc83c856f07720c7225bcd43028e349a21fcf4907db0f5c19b43ad866e166c0468ced1ae610fc6d483ad1afa0a7c1dc8f391a26129c1f6429f9bbe0a7c0a682c51a9510fe7c083ed1a5e054c6ef82df02810eb60e2803522390cde04687eb066e0f0416f8141063a137c1d6843f1dd23e045ec443f83120aa40c88533175606b421f81bf15c50eb619b87eb078219d404681cd0542156c0c8431d83a20c7219bc2df0fd602341d6833712c20622232cd7102a63472230cd1d028e34e2226cddf02a634ba20ac1b912fd05060a084df00da01ac05e801702790eb67748f81070302fc06080ef21b50cde19b8147029a34aa19bcd0902a6351a14fcddf02aa054c0a68c751a5e43546a54295837628ea142c031015a098e33180a884bb14dc5b590a70e7e118425b40a9824602a429b85810cce430c12e80a183ae0794050425d8cce048c05690c303c60a4c60d81e70cfa013c7048347214e12cc1df82830c8615b414240a98cce0974340845d18022cdc056826318560e04054425d84ba098e31e86370c7e2cdc60d854716ae098a142c5890cdd098e2c08757165d0976333825d04c6112414280a918362cdc61580ac81530d641c580a8850b112459b844d00d20a0a131c25d166e1794131825d050a02b2131c68b0506395c30d425d8bca14dc22d845f04ba412403d80ad1c12080c72980b920ad01ee03d80810829097622d86410c721124295425386c20222106c4b50a86148c22a869d21521eec3a881471805081e1b28a86835f0c6c00841518d5242020a0c1410286005c05e8064820b31140a981550d81011e2328a20806700cc18d83d3002100ce17080330cb608343f88ad9008e06bc2ba825d040e0412023c20d05c21fc456c803302a2011c56c865b053a094c026833703ea057c0ea829e84a7440431e825c808f2cbc3d78cb5052a0cd4014804704a5097614e865b053e3a6c066826282a313940a842078cb606cc09b825d040e033452c42af8a560bfa14fc643067e415a106c1fd05420a7c17080330cb605442728cb5024a13520a8c2e107ae00ce019863b075a044e18d8011078a0f62019c1fd05c200cc354811305420544846820d09f214dc7c281d7029e0282106c4e502260b840a8908d00660dcc0e882af0b750546089829d05c20544339820c887f35240a38d2c82a342bc08982a102a23a2c1c9415182260a840e884bd055e1f1418d8c731a5605442a441139e720b8408986730c6a1aa434c839308621a5421f4699853e0832089d0fb022642bc17f43cd917622d41e688c08c6b044c17080330c6a423418e837309ca0aba31ac69905c2139431a4699824e))))) (q (q (q (ReplayFast.packedGroup 6 0xc62090c0b70ee200c40848eff03c615c42c28347015219140908667115e1ebc45888330631042605b80a90cce191408487cf117a05040b9823d0b8a15644584141816e02a408486450243122c15b85c48213042405b86450462243c29285c50242238a084c0b70c8a08c4084888d06523f6c47141098462238c11880b70062191408485c502430bdc47a410984621a1c07fc32b11e902de32680311fad02a60568645016e180c116819d0f2e383c05480e51d8e2202054c19d0c8a176c05b82f90b8a1e5c7078525047a14643c08727045a02a460a845d048203fc22e86810bb6199c0b9892f121e165c09088f509660a7207fc0310246042205bc6450c061e042ed822d0c9a00c433380ad033a1e5c70787d310fe02a405b81d90b8a237422e824102e6239413188e28153176c01880ff0c8a02a4470851b0b8a02de17e88d681531c9c2ed86670c8a0be405b85c5047a0d8c28d8b9d0fba23442f8892b02e6198c054892881ff19343228541117623842ed82f903b2246407f87990b8a0d8c18c83ce81ff1934322819d0cd223441b18bd281cb150432282b701fe222c45d80e511c2149c2ed87990b86067439280b711a103fe32680311fae150c29e80310cce1e0407f8141056e193438989f7047a1494245887f111e18244428213078a106c53a83288283175c0d085db0a620f7445c88bd117e3f6420d84ed069103fe32680310ae617c47c7879f0d96168a072c88b0c0622ea052c6810e461c7201fc0ff11360394456803f114e02b40ce87971c1e1e6400287f1014a22641958ec7112a157c6b240ff81ca22b4052803f114e191c44f85dd0a4a09a43cc819d112e226c1248e0a81cb03943f880a5007e229c323862f0cba197c84688a3112e227c2ee852509962262072c0ff113e149407240ff8d521fc4052803f114e191c2f28419113222ac45285d7068a3a6444b40e591361fc4052803f114e191c44f80e50bba09a445487bb1d32225c32c830d1c563e1c7f2904f12ca0a0429e85ef1146229430a838b1ff2438a072c03f114e227c2ee80a50c8e10742e485bb0db2423c5958e7b114622842628180814b226c17b8898807f00fc35485e3014a331c07f80e5114608542c88577074102961a381410aea22a445585f10c7e029401f80ff096608f4450819908ee1d3c74c8e0f112e3f9444d4199807e045474c8b5d112e22640d98894828300fc07f80e51146197435485e30966029411e88a10b2605042388f2308a62294340820a82831f6c36c80a51142192411e81f11132225417c85c90bb622aa07fc0a5047a228401f85e320321aa4451867708aa12d431887690b221d445c440a5807e029407388a2814b00fc32b8497014a196c2f1836e814b00fc0728e7a807f1f2c01f80a5097e0d0c2dd80590c5902964568b3b0f3200fc45686450f9608c40b98879112a180c455403f915a00fc1e5823d115a227c05282311129029645685e1181e0be444c403f814a0aec01f83610892228c0e683c2814b22b41e58b3b0f3e1b2c32684ed1fb222a401883510ada408c455403f915a125c25f87c90f8e0e64052823d007e0f9c7ec88a90062194433487a10dbe414c2a181990bf217dc07f856a807f22b40528651092e12fc01f8347167e050201fc8ad0c0e227c24b80a509ce194425f80310cd21e643a881411e1a3b142bb873b011a00fc67f806507ea113c6fb40a5814a0d945c1803108b222920a0c8a1047a11547be41379e1a0ec40a040e58bc6125c354854301ca3c34586865b0aea01341488da3157e106c23d8141060a04dc11d880d0c210a4607284970d520a441f0814081cb3a64072423ba0f629e41e886431c8a0a6c86e8e4901761142072c0e509c208ec3f840e58bc612cc354823d0ed21d441df8b971d7a04541a380e506fa10f40b18504877f27640df88a08703116c722842486d71a041df41218a6e04821aec52908e906f600e81bc81e7007c079432f8d02172a176c39906b90a7617e82f10612084c3fd853d204a055c17683f283670be40d9428f8d52143c27c803301b908ee28e823305be0a8401990910d2613f211cc29d094906760028f8e830312cc75e41738bc60a3a017cd331b5e320c67f8ddf030200ba073c4dd203102ce87d8256814b138426d802b124e1fa405280b30a6e08e40918931029e19f4323892d1186177c19782f911d102ce01584e106d5016608e81250a420162052c4e100560dac27084db0056249c2a183651262191c1af89150bba149424484850316055c474862511f500ae01880b3040e02cc02c8e5f0c7a0d946d184b3015a19bc26d82fb03e607bc0158937088e0a840528381029e039c28c9089087636845a38d0104760f32059c0b309b6248c259866f0f2e383c47a82b911c502ce0568173087e02e41e284b309b60674285866f0f321e043b88eff0bae29d40f182fb04221b3c10b8889110221fc14080b2833b19bc3cb8e0f0f320adc0ce85d70d9e222444082b910fd067644888c10a4e06720b9c43f08920d7c2f2858102e63b3402dc35f0a6a136c27084790246057c0eb805b1e5225cc78d8dff031510fe259866f0f321dc421f828508f219340f18eff122639d4499443f8cde1e643b8803d03c63bfc48988910bba307c47c443b8876237c47886c7124110ee3cb8e0f0f321d7c70088e10572) (ReplayFast.packedGroup 6 0x3a641d3800500fe3a140248293012241cc04b8e99074e046c015815f019211bc04e8b751d260b6a015d0730c5e18cc08e8693091a1054015411d8bce2dfc61f848704e2059a08dd0731d320e9c149835506be03242968855037e1f82064c07b15a606fc488409785260322048c01d004a14b40eb407f920211fa02dc0910bbe08b4333807f023600140ce87990ee2047429b85810246430c0f181910b1a025c1a3877700b6266208ec11b033a1e643b88005012201fc29b85df045a16043338123052602d4861832f0b71046e03f8091045a199c17080dc80ff02b42ef864d000a08b40ba871300fe24fc056819d0f2e383c03f85df127a0c642ae8ec6812302b404882f901ab0bf44e14091800a08f42ef842c80ff02b42ef8301000a04b203dc07b015a00142ee864d0a4a05d4389407b8cce01ec14a895880f717841f38993051619142e28799129201ec03f819b13f901fe01e81e50c9619ac002805080f706ec5758aa1046a067442f40658072001c0284039824600e429b818a8073048c00380390a6e42441708961032200ec174803e80a302b423e404f9b0235fc1d28c5c807301441b384db000e116c01c81e708c601ec00e80bb0186019409e804f0186007409e82e1189602b43f4407b8072001c0f3805106aa127c1c4807b05c100e6028836706aa1e2c865878b0071013e32e8afa8073013c00382c70072136c3c2845b05c2197433b869102a9014600381351ef61a4c028807f05c201240f3837f03fa09ba03fc2a10cf50146028807b8cba2caa028c0071ef61a5409a818f05c2013e09286a3054500e600387850d021a3c7bd9051035d001e22d86650526035401c80070f0a136c027835500a218dc340816d07be00441c286651d2e09f40268665027207c4160824e80a300e414980d5000e013c332845b070a1682027c66508b63dec347838506fe1532003c007007203540ec82930cca116c028804f0b410146084829301aa00e400381d9009e362c2b681e30221013e04281d10505001e01c81ed009e01ec0038495054200e2003c293000e362c332803908b6014403d804f02720b7429a807f003a124c29d81ab1ec617b410c812e80ff046c5ab407b800e01442f68535052627bc03d879100fd0146027845b0526001c5d28665007203541bb8051092604742f38090822311f42b7857b02a5014622d8293000e2e9402780390cca1a54028811d0123158415080c300fe3b4c16a4051800e1994149852f0a6e116c5d280d506ee013c5a7805113de315c25382dc80a3199409c82b30bf60b72027c0070cca116c06a8293009e362a003c0070d1e1a0401c82ad08b6125c1c5838d1ca6399c0288493091a25dc75284a71e0e074477e82ef07b20b941e882e7057e108c07d8009064a0f241228f130666038479d405183fa116c01c868f207203541bb86811ca618dc149852d03ce01040da82a1013613c201cc039058e00e402884db0f0a0a4c22d8159091a1bc41aa87a90122362c0e381fb0afa159a048c6650d1a1a04107841720a208840088091058204420e3c78501aa0a4c332845b1b16179c0e64159807201443c2866508b61a54347815480a3136c22d90a70fe100e614982a90bce00e2027c7b91cf216bc2bf40398526013c028818f093e07e433282930072362c028820908b615f40ee870517021ecc128824d090e103c084911e81db37c46fc839f190d014614980390682362a01cc1f901da0824156849706260f1c177803900a20564013832d0d4e3da478382e71c8603ec3728515038a071c1928fbb0661056617286810d16082c10987f700220afc4bb828d07920562109c2e50d0219944328e5300223d5c15f83c90665082e17782e50d020ab424b859b1ca6004415f8ea5064a0f2417381c5066609645844209831e0a4c22d8489102a0cd421b844b03f61a044bb8e6683f7362c2a387f083f3063c06a81d90526199422d813903f2122402580ed03e20cec10f8377005207744238251080e0214225830283e31a0472981f083f304243f8415582aa083a0f8c2e51d7e004206ac29316ba0a4c1b88d8b0bd607bc0c780d480d30b94749806883b30764149909109ba116c378866507c60b7c19181fb0701076626e8665062d07362bf854d02ab006422140ed807603b4034414d861e05340aa41b388ce0a6c24a82e50b5d069e38d82e483430d6c2c7816882ab05546294199834e189c1ae409f813a085c04f417d87360e8c0be418181de399a0b9c979037209b20a0c4dd09c207e2090c11310f606ec4584113837e154a085c6470985042660d83ac815323a405488e681ff17743b88529069e082428940e5800a19aa054c0ff016e02a40188109115e039459e88b0821303fc08485d7046222340dd88f481ff04242eb86850062042c08981f101fe238a089c0b7015204242eb810b0a72199c3e788bd011205cc03e84490a8a22fc1e285f11162094c27d8112821717642eb81a10462243a084c0b702121dc4018812102823bfc0f1878b0ae216141a3810b075a08f2085c0b70f0204243b8864d006204840a0810b1dfe078c2b88585068e19142e287af030217fc46e82f711dd060646d82f711d905060188109016e1dc42b88585068e19140a0818105f617120c0c52710fd0506326864505f607642e289f7110e146c440888b0d06)) (q (ReplayFast.packedGroup 6 0xf5400280e2810302f405f80bb00e60b7c1498197059a00f423e400d81e203ac05f80bb03261ecc3b6807305be0a4c10185a9057e0b14179837b094a02040cb8737044a003466583d507da00140a6803e801b00341764081858a01fe0c982a100fb041401f407380fa01fc7b087b30eda064c172807318ae06cc14982030b5216bc014837b1c3216da03fcf610f661db40c982e500e6315c0d98293203a12ac37c8561054501f67b08257007601b40608391071e01f4749807385262d4c03982d480fb030474982aa80f30e5487d8bbf086203340608f4480ef07a42f18a4321fa0a24309407582823ac2039c4ab0b5d01c64de8a05025626b42a1862b093901260db82070092300411b8086809301641b2862d01ee07ac0f9872d1ce21a543498d8d076a0eca005c3470211000e0058003015a01fc053400b800601cc056804900ea01dc0ce87990e4e002a024c003015a01243c1879b033901260018073015a02743ef807500ee0124038819d015e1e62038c003015a15d45868383000600c403c80771db202046cc4049800602b404e87df0cce01c403a807900ee1794058856d0c42189c31480e50f321c9c3af80c900fa106c5868091009208f41fb816b0bde140461585cf0bb607fc00182311025032603980771c0a20fa058c003015a02743ef807900ee174c2f7809101621e640ce40b180e601d403b80af8e4e2d7c41f40918bca000c05686630cce01c42ba807d161a3c3402483f70bfa0d6c0d0905d08d202447ca8614813b01e403b8fc68123000c018807900ee394c6cc407f833a2b04593407380fe078c001885700e61e643c08b270c0e214203fc0910fda000c333807100f201dc42b803100fe21443038231011207ac0f9893704e635746cc816f1ca501ce03987d480ff3bfc3778b2680e7000c26b88170cde0014410400380fe024400180730fd902460dc87d480ff06ec0018073837e1f0a005cb5f1089000e001885b037e1f9a001c00b05be002c001807500f201cc67380af1abd002e001800b00ea01e403981af063601fc048880b103a0bf41868d6319d630140c3807900ee1aa45b2908d107e292c41888450ae214942e040918016000c03f831b035e01d403c807300ee2d7c18486e31ac636446758c050f82061c0488dd50d4a14243258a14812301d403b8b5f0dc60bdc2af85f30baa2df203fc07500f2203c416882105f20c547b3872b0dc61b743e084ff1cde14fc427853d21c62132001c00b00ea000c29e809100fe203c416882105f23d9c7d5849a80ff024418d807f00063b4429e807500f201cc03b880116be4334184872b0c46196465d86dd0a06091c8378826812301fc0018ed10cbe3c1c038807500e6245c08c82df05260c8c65c8e411c521a6a03fc0031da201d403b809700fe0b7c6aa407f905a01d403b831b10420c546ab4003816201dc048807f000601cc66d8183013a245c18d8821062a365204ec00b012201dc064807516be433439486e30caa1b3404e87de8123002c04880c9901e06fc3e64091812202c64168097837e00fa048c0910fbe025c03a807705f20bd439486cd0dc6027617c865b0d52029c04e823d09fa2cac1e940a790ae06fc3f1409d80f201dc2ed85d10c3a17ca04bc07f0006029c04b809d015f060c48b4091800602c40c18091014e245c04e4091800602c4048818300fe166c03b89170636158c0578d928163000c03f80910cba166c0398077012e33540d58f4b19a63d1c25880af89be2e0204bc0a7012e0272053c30d1fd5027641083091039025e039807705be334a048c59b21a101fe001800b1ede024428681531429000e0058003043a002c00184f5044e08a4066802703be2f2c2e390d0800701d403b8d5b0016181403a8077000615946ac400b823601fc08e85bd00e601e403b8cd7001633ac749854a801701e408e807300fe002c0648cf88017055408d809d00fe04742de812d00f201cc4d18ceb0016125c03c80730b7a06a46588cf5012e423c1c880251d1a41ec2b28cf0812f029c058807900e6166c2d685b3199d002e03f807300f204742de89a319d6046c04e81a9196204b467a822d012e12646798a5919de02bc0058b210bd6331a057c5bd00e601e45b48bbf22460ee40c29089029230e2005c07300f201dc66b800b015e166c2d68ccf19ee0ac42c1820119923d3c7ca871903ee33820aac079023a01cc03f8b692119032609680c8823701fc08e812d00e601e406685bd12ae33ac21c807900e6046a08ec09d00fe0474039807716c6423472a41538cba196c868411d813a3f7c0a986ab012204b403f807500e6330c08e8cc482a7027455e412d813a01fc09681ad0b7a289472a412d813a2f3208ec69f1975046e67c80c98d3e33d204ec6810a66448a04bc84d061220da03fc5e720de01fc78386a909f208f404d80970e9e0274430884f107621a417b86490b861764437409d8d5201d403c84ff0a821b743df809d105a212c24d845710a6208204ec07500f213fc3b286e300ee2d7c0df87d0812f01d403b8725012e213c5af883a812f1d7403a807909fd01fe0c3807f2245024655e8fe91d1901fe03c807300ee1a04783809116c601fc5b440919e0e3efc340809b01222de41158011019a1bda048cf0700f201dc5f0900d0dc22f9a03fcfe906d501267138f068057) (q (ReplayFast.packedGroup 6 0xb2c2028cc68047178c011840503a5008e2f185910aee2a3a010c6a90bc6184c74c801f0c360f0421786670b0200fc0108399077616642c8863102fe180433c814304aa0a8418f8a4f0b7e03843768719037e0a1a010ce990d1e139414787f0803f04dc1eb401b8bd62d5435485eb0aea01dc00f8bf703de193c54a801b17e5007e35480770c6e17ac54a8b7f081a2fca00ec06f18c9006e20380e91471006649281bf15c9004e2f1807907420e1c0b5850719b100462b18de08007000c2dd400da1320aa2004c12100b615ba001c0110012000c02083351ec20a4c0098019001a315c5d3809500510036001833505263d840048011001a006c1c880190082004c16e82d70b520b7c1bd801d03fa043a00ec33507224454399400d80320cd402080131ec20a4c14b804d0019006619a804100263d84149801d002e006480490af20aa033406080cb0ca60b742d480db06f20dd45708fb10999006619a8f610526006400dc0cd0ca60e343ec4019866a010400990c7002e007414983910aea03f400380811969004e7b0829305ca029416e865307220e3c24b802e8023000c19a8f610526004c00c8139021a40241e986430ca6004200cc041003612ac0f88aee802718dc31e8003066a3d841498013201242bc00d86530b5e15d400b8101217e03f403f84908027129c00180090272004c19a83910aea3d8400c8e810aea18dc31e8007213207f403140199d0218dc14982d91772430a009c637066a3d8414980c700263922004c003066a3d841498019003e008c00486370afa2cd40ea839317020e443d9877f0eb62cbc06080070a6a179436940098046010419a8f610526002400d84ab03e2190a00dd009019604fa004c023003e006419a8f610526006c00483791c521ea416f84e90b3a129472980a500220f241998371151500260118335038211ec2448e530c860a9407980a5002200247648e9300ce3cf200dc03f00320cd47b0829318962e6408282df0c860a8424182c901120de2009cba7001b012c7954003801a009c012829300420cfc00d833d0006004410f834102d20e54060806d21f61ee432f84eb05fd000e0068341067e006c0128021004e0a4c035800300d205a410f80b28007000c19e832d004a0084013829305860afc16087b902ee0f1c17783251d920f247498b7905ce0ccc1988d9f01f607241508f5705d61dec01b83d10026051c0bd8164801b018435c804500e6018416082bf001a0a4c156865307220e3c2cd84970942128c041802f15de20a4027805f010e014c6a783a5189d014e02b83a500a60694076405784be31840e4861516123ed462a405380a60e940768dfb1b36109c30c87071e9e392c14c80570265021e00182ad1bd231dc6f28d4d04ce109c0d2803f00ae0faa041c04500c2194c1c784a1072201cc00682df0526020c41486150f4a001c2764083878e0e7414140619ec20a4c03083d31e720044157806100e601fe16f84ea80c33d841498045094e128416e8061071a399c03f406197020e4400880cd03290116006807305be09e417f400d80e63d84149842b0eda1ecc0c98497005e0114030807f001a03141029119095604e42cb8829005209fc0558a1480ff0a4c25384a50b524462006c00d085603d4039876d0f6610ac0c98497005e011414980c30276446410185a90b5e431c2ce82f3095201fc1498197108101860fe860d008a01cc21587b303261db424b802f001a0a4c0308a610c1608143079119095e129c16f8451028a38940414061808a01cc21587b303261db424b802f0526018457790c7095603440558028810722dc6fe800508f901863d9876d08560a4c2d4911902761b12022c0730f661db416f8c57057e0b0402287a50c161e24003812921710116006842b18ae01cc3d981930eda125c0178293008a018404181ab010e024404080230afa16746ff40918bce04ba043c42b001a020c2a58c5700c201cc3d982df03c200a408190c2810701cc006804518ae1ecc3b68083010e0a8440281e10d5629ec29c907a810f0acc37d408380c201cc2158c5705821ecc0c9876d092e00bc1498083054214ec252808681070184039842b18ae0b043d981930eda125c01782930106129429d84e30121020e006842b18ae01cc02282cf05821ecc0c9876d092e00bc149808709c6098401f82230106044a048c2df09d9021e160807c80c301cc006804500c21fc408f818880c3005c00c8c57035637fc0b885331011011614980610356021c00b8045032e05c2043c76d00c206ac71a842b18ae1ecc0c98497005e0b7c14987670812430c0f183a90046119c8638081174615b404d811081030bcc2ba81f480c310ac62b82c10f66064c3b68497005e0a4c0308081010e010c150880505e6017c04f408785260b7c0c9842b0f661db424b802f058201840408c57056600a402290c2810317f43d940618f661db42d284a500c21d9c20584091de50186021807c805f166c15683d9014a399c030832505820ccc1778259005e0b9c5848f57038607245348330805f268c7ab400d832610ac07580f1001a035c733400d8f661db4149800d005e04e47499118805f02ec3d9876d052600bc014821f09563a4c068402f801a03c407580bd03261ecc3b6807305be0a4c04082a11d26446415e86f3169e05c40be8413005e) (ReplayFast.packedGroup 6 0xd1c29a835907f20db401590e500060084186805f03c6162c3b78e0f1f0e312429e801e80bf2cbc016401b8016368c15d400b801607f400d804307760054016401b80360212005c6a920b2002c3f88123011d002e02f800b0345017e009825a80bb025c4d9401f8012007a02dc39f0b7501661d585ba80af0e742dd4053874a16ea027c4c70b7501261f88048809714cc024403d8a5e012201cc681009100560e78014806f10ac3d8403182de0122015c097005500160028052805f0014017401b800a006a016c00508f900ae0028af8805300144e94027800a27e2012c00513c9008600289c0801716d42dd400988ba0122002c005001208c402781750042010c02783e9006210b401f81b9088900260048005800a096a004c23d046200244e3899d0992002c60785db13a1002e004823101aa2672004c23100120bdc13540098c9a08f401887130462025c2d34005815a00140ce87990ee20094004803d03c63bfc3cd80270056117402480290c8a145c3da40098012078c0164009805202b40ce802700121e643b880050bba002c2c6402d80561dd4013402b815a00a42ee8027004a00242c08005033a001c3cc877100420a4c01b803d03c6161c5cd856d00723a140158663005a0d2a01cc02700521774002819d0f321dc40108037004a00f40f185870ada2e6c149846d0d1e190c3318338806f14dc23c846d20e500b60d38642805300b40138025001200a429b8039050a00c4567804b08b20122014c025005200b60188f8f0f2e383c3cc8771004a009c333800900ca00b458882b9156900b66818eff068e078c084803c804f009c056402982c225d2013c005033a1e643b8802903c6009c02c8eff004a2b540df891280530024012803d0f1606743cc8751000a0a4c1548197037a045411e80290d02009c07f813108e6114c117823d033a1e643a88025026211cc31586230c4e090c29986670e4e00dc01681bf015100de0ce879f0d960014569902315a900b617885ab037e14f40ab8b8d1215009e012819d0f32276401682f7004d00b60df88dc80530a4c1548115009206743cc87510ee21e6c00280250c8a00a42ee81990a3e27641938fd0805306743cc87510262301c3aa89d8804f09a43aa4025815a06743cc87810ee2001400480210526010c0128353004e142c1a9902a804f175c2b88eff03c60aa42ca8126804b02b41498009000a06743cc8771004a3bfc0f182a90f02175c2b88d03068e16540108043059200dc2f686a7013200a4083808d0126199c2248027078a100453a8211042e0a247299103019e153c15a4027822a16c411e80490d5a25ac5c782fa804b008400480ad0cce00140ce87971c1e142c149819f0136016c3b58e5700ae0094423809b0bda1a9c7dd853914f61dac0bc8399055a0f9c13d84490bfa00b40138421083e17d2016ccfb18fe00b40694027804e00b4045402799da30ec668826501be009a012c76b013614e40bc839907ce0c4c13d8449199a35ec6ba802d0049016e04d853903ce296a01bc009033a1e643b880050bda063c0f18eff0fca06fc42c401f87ca0122004c01f0b02002200fc05d016e00dc322805b07fa007a02dc05b00ba02dc01b8645047a17142eb86ba80bb017414280ad000a02dc3b885811496016c02f8061068e09dc02440618b02292c056819d0f3600dc322879480bf340c532405d8086008201bc05d033a1e641498005004200dc34386850cce05d42ab80ff06160184268805f16ce05741a385e508920fbc1e28e1509b1017e01b85570cce0184268817500ba06743cc8293000a03fc18585390c9a1d443b8868700be0aa40cb8115023219b4239804908a61a04592822e80c302a42ac831080bf078c77f84d880bb10cc20840378d0a16040108043015a00140ce87990ee200dc23c8123016a14dc05040598bba198202bc68f0d1a1a9c7df818c80a7014c579401582461ddc2f490a704ba00541ab823e80a706fc498404f840e0082021c4f700861e14027855100ae0c6c0294057815a299a029c2e1053e36ea027c35f029e010c09180508087112402185ed06be1e1429a821b008614d41af81cb1ca6010c2f6853506be2d0c340814f08ba1bd421a404b88ba4344304843701b1010e051804f01720f6c1af814f08de010c60085350f0a016409182a10362057c02582d2809f028c237835f029e1e1423c8b751c6a03e2025c45d1cd2012c7ac910302e1013629880488097210c0d584f28093025c4ee40459ee61d4c02e4033800600ca020c34d0b7500de03d84b8805f0124001401b8006006c4f24027838a1eac41540258842022a011c1af01de3ecc7d24021800602b200fc23d0b89006e4e0830d074e0b444d7801b05fa012411e8a030c922f0450b401b811211f2009ce990042006c71f86a90bc6007c78685910c62336433b83b5003e00843548f0d0025007e010801b004640841908e3f2216007c2aa40238042006c81083211c7e442c011801f8d52007c1eb8b0d0aea08e461340238042006c3c9900e8043178c354861b0c2600845b983d7203219dc33f86310cbe16441508e9102fe050c03e40218bc61aa430d8e990042008c01283bb0066139411987f0804b1aa42f183ff0b21008e2f186a90042184c74c861b085e137c18d818116c900862f186a90c36008426f84dd0046)))) (q (q (ReplayFast.packedGroup 4 0x36025800c806710dc3388007072e1d0c22f848c801b448c0064031949a0032017c215001900b6288800c80570f5c00640299cf60032013c6770019009632e800c80431384006401f8d52003200ed08f0019000e00380028033003400384e1000700cc00140179d320032001c00d1d320034001908f003e007400b803f003213040384003801a3ac418d8017000231940018db300a636f2001c0170636000463285550005007600b859b003a000418d8c65004a42bc87d80211b65009600e800d000e054200ec00d211e003439080170636166c86883b1006e0ee46da8db3003a36da010c05b1b6d007e758800c802f003474c8162800736dc02c8dbc800309d4006803b00060c6c01981d1063a344c035806d076e100c003865d002e02fc05e81710552190412590f300022fa4609803510f5000600783fb060e217408b8000803719c485e9017091d004e009800d812e0092005c03100a900260278336800f039c03280e7000e0b8406e8050800f001c004865700050026017800780060b1c22d80070cca0024092802d07c61d5c19140098cca001c22d829300062d2c09a868f00190016002800b0cb601d473d4005875e006c0fe801f000a009c2ee8525004a191c0018021061a10a401482f7068a13bc004803d02ae012200fc025000a) (ReplayFast.packedGroup 3 0x9c0048633000a1232008c0210ce2007c1de90b3004d002e5fa882e801300446ef4001806e068c04b80230bde017486c802b0032276411e831b003e196401885d50d2a17942f3800b13b600bc00080090fe1002e3238543008a0c2c796400980820dcc004803518de002c83d813d029600fa018c02b003208f418d84b3003e184c308843d02b614141b482e313b600bc1c68507009a00c2011c02b003208f42f784b3003e017432c885f012e23d4550810b15e212045e989db147600bc2f380230c221a5c21e856f06d2012a01bc0970be2278a01ac035006e015c02d8c74806f31c40298dda806b373c63780591ba5)) (q (ReplayFast.packedGroup 2 0xc25984bd004a00a2003c039001900164cf89e317a6270a001c01700060014010801f005a00ca002c00300420c6c0028009000e150c0ed40098006008418d80070012006c00590630022011a005c00700060084004801b0086076c2608d51037e05cc00580148013000c18d800f004200168318671003e) (q (ReplayFast.packedGroup 1 0xe04b801702c6002400180130016192400b89df001a278c4d989c3066e00042eb80050f6e001c49f4003800608f2006c003054d002e00189d88013) (ReplayFast.packedGroup 0 0x97000600fc00e800b13b6004c00b80010419)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32563 : (runProg 6 (evenMask 217) (s32563,get4 s32563 0) p32563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h112 h116 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R (R Z5153 u20 20) u84 84) u117 117),Z943,Z943⟩,⟨Z1959,(R Z6568 u28 28),Z1959,Z1959⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4738 u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5432 u96 96),Z1182,Z1182⟩,⟨Z2169,Z6878,Z2169,Z2169⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z415 65),(R Z4840 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),Z5670,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),(R Z7034 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3498⟩,⟨⟨(R u16 Z663 16),(R (R Z4987 u96 96) u117 117),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u99 Z1794 99),Z6148,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2560,(R Z7625 u116 116),Z2560,Z2560⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4319 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1050,Z5220,Z1050,Z1050⟩,⟨(R u7 Z1987 7),Z6680,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z296,(R (R (R Z4758 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨(R u90 Z1328 90),(R (R Z5515 u93 93) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u99 Z2217 99),Z6898,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z484,(R Z4868 u76 76),Z484,Z484⟩,⟨(R (R Z1604 u96 96) u127 127),Z5790,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2358 62),Z7119,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3575⟩,⟨⟨(R u7 Z720 7),(R (R Z5061 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,Z6240,Z1832,Z1832⟩,⟨Z2631,(R Z7685 u116 116),Z2631,Z2631⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4400 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5245 u96 96),Z1103,Z1103⟩,⟨(R Z2053 u56 56),Z6737,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4780 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,(R (R Z5573 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u48 Z2249 48),Z6928,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3351⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4909 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5980,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7253 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3668⟩,⟨⟨(R u16 Z779 16),(R (R Z5100 u20 20) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1862,Z6380,Z1862,Z1862⟩,⟨Z2722,(R Z7744 u28 28),Z2722,Z2722⟩,Z3886⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4523,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5299 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4818 u76 76) u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5615 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2282,Z6986,Z2282,Z2282⟩,Z3390⟩,⟨⟨Z618,Z4958,Z618,Z618⟩,⟨Z1750,Z6052,Z1750,Z1750⟩,⟨(R u48 Z2459 48),(R Z7358 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3737⟩,⟨⟨Z859,(R (R (R Z5122 u20 20) u84 84) u96 96),Z859,Z859⟩,⟨(R Z1920 u117 117),Z6472,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2792 62),(R Z7794 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5163 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1965,Z6584,Z1965,Z1965⟩,(R u120 Z2913 120)⟩,⟨⟨Z268,(R Z4742 u76 76),Z268,Z268⟩,⟨(R u120 Z1212 120),(R Z5437 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2177,Z6884,Z2177,Z2177⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4849 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R Z5703 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2334,Z7044,Z2334,Z2334⟩,Z3505⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4996,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 Z1803 99),Z6180,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2584,(R Z7641 u116 116),Z2584,Z2584⟩,Z3823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4340,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5225 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R Z6704 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5522 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),Z6903,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z493,(R Z4877 u76 76),Z493,Z493⟩,⟨(R u16 Z1614 16),Z5878,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 Z2365 62),Z7140,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3594⟩,⟨⟨(R u71 Z742 71),(R (R Z5067 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R Z6256 u28 28),Z1836,Z1836⟩,⟨(R u99 Z2655 99),(R Z7703 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4416 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨(R u120 Z2068 120),Z6753,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z330 71),(R Z4801 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,(R Z5590 u96 96),Z1377,Z1377⟩,⟨(R u48 Z2254 48),Z6953,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3357⟩,⟨⟨Z548,(R (R Z4915 u20 20) u84 84),Z548,Z548⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u63 Z2417 63),Z7262,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3691⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,Z6408,Z1874,Z1874⟩,⟨Z2738,(R Z7763 u28 28),Z2738,Z2738⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4559,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6843 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4824 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1458,(R Z5623 u96 96),Z1458,Z1458⟩,⟨(R Z2292 u76 76),(R Z6997 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3427⟩,⟨⟨Z625,(R Z4968 u93 93),Z625,Z625⟩,⟨Z1754,Z6080,Z1754,Z1754⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z7510 u116 116),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3759⟩,⟨⟨Z897,(R (R Z5128 u20 20) u84 84),Z897,Z897⟩,⟨Z1925,(R Z6488 u116 116),Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z7811,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4216,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5181 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1972,(R Z6596 u116 116),Z1972,Z1972⟩,(R u120 (R Z2925 u116 116) 120)⟩,⟨⟨Z288,(R (R Z4747 u76 76) u117 117),Z288,Z288⟩,⟨(R u57 Z1248 57),Z5449,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),Z6889,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z431 65),(R Z4854 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1563 63),(R Z5721 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2344,Z7056,Z2344,Z2344⟩,Z3522⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5004,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6196 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7654,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4379 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,(R Z5233 u93 93),Z1078,Z1078⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6715,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z310 7),(R (R Z4771 u76 76) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1358,(R Z5532 u93 93),Z1358,Z1358⟩,⟨Z2238,Z6911,Z2238,Z2238⟩,Z3321⟩,⟨⟨Z517,(R Z4892 u76 76),Z517,Z517⟩,⟨(R u1 Z1677 1),Z5910,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2382 126),Z7158,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3610⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1846 99),Z6276,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2661 u116 116),Z7729,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),Z5268,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2078 u112 112),Z6760,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3021 57)⟩,⟨⟨Z334,(R Z4805 u76 76),Z334,Z334⟩,⟨Z1386,(R Z5600 u96 96),Z1386,Z1386⟩,⟨Z2258,(R Z6969 u116 116),Z2258,Z2258⟩,Z3376⟩,⟨⟨(R u16 Z557 16),(R Z4923 u93 93),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1735,Z6016,Z1735,Z1735⟩,⟨(R (R Z2448 u112 112) u127 127),Z7287,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z6432,Z1888,Z1888⟩,⟨(R Z2744 u61 61),Z7772,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4636 u117 117),Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5421 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,Z6851,Z2157,Z2157⟩,Z3104⟩,⟨⟨(R u71 Z370 71),(R (R Z4829 u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u61 61),(R (R Z5639 u96 96) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2297,Z7022,Z2297,Z2297⟩,Z3445⟩,⟨⟨(R Z646 u93 93),(R (R Z4975 u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1758,Z6100,Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z7535,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z909,(R (R (R Z5134 u20 20) u84 84) u117 117),Z909,Z909⟩,⟨Z1933,Z6512,Z1933,Z1933⟩,⟨(R u63 Z2836 63),(R Z7815 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5208 u93 93),Z1044,Z1044⟩,⟨Z1976,Z6656,Z1976,Z1976⟩,(R u120 (R Z2929 u116 116) 120)⟩,⟨⟨Z292,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R Z5510 u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,(R u63 Z3228 63)⟩,⟨⟨(R u90 Z472 90),(R Z4860 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5753,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2348,Z7083,Z2348,Z2348⟩,Z3547⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5032 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1818,Z6220,Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7676 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4388 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5239 u96 96),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6725,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z317 7),(R Z4775 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1368,(R Z5551 u93 93),Z1368,Z1368⟩,⟨Z2245,(R Z6922 u28 28),Z2245,Z2245⟩,Z3333⟩,⟨⟨Z535,(R (R Z4904 u20 20) u84 84),Z535,Z535⟩,⟨(R u65 Z1694 65),Z5960,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),Z7206,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3619⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R (R Z5094 u20 20) u84 84),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R u99 Z1853 99),Z6352,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2680,(R Z7737 u28 28),Z2680,Z2680⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4456 u96 96) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),Z5277,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z4814 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,(R Z5608 u96 96),Z1391,Z1391⟩,⟨Z2262,Z6978,Z2262,Z2262⟩,Z3384⟩,⟨⟨Z603,Z4931,Z603,Z603⟩,⟨Z1743,Z6029,Z1743,Z1743⟩,⟨(R (R Z2452 u112 112) u127 127),Z7338,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6448,Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z7788,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5426 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2163,Z6859,Z2163,Z2163⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1509 62),(R (R Z5648 u96 96) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2313,Z7026,Z2313,Z2313⟩,Z3471⟩,⟨⟨Z652,(R Z4982 u96 96),Z652,Z652⟩,⟨Z1762,Z6124,Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z7563,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3795⟩,⟨⟨(R Z938 u20 20),(R (R Z5146 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,Z6532,Z1951,Z1951⟩,⟨(R u63 Z2843 63),(R Z7846 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R Z5155 u20 20) u84 84),Z958,Z958⟩,⟨Z1960,Z6572,Z1960,Z1960⟩,(R u120 Z2907 120)⟩,⟨⟨Z247,(R Z4739 u76 76),Z247,Z247⟩,⟨(R Z1203 u20 20),(R Z5433 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R Z6879 u116 116),Z2171,Z2171⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z418 65),(R Z4841 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5672,Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z7037,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨Z683,(R Z4989 u96 96),Z683,Z683⟩,⟨(R u99 Z1797 99),Z6160,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2576,Z7627,Z2576,Z2576⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4320 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),(R (R Z5222 u93 93) u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),Z6688,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z297,(R (R (R Z4759 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5516 u93 93) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u99 Z2220 99),(R Z6899 u116 116),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z485 90),(R Z4870 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5791,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7128 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3579⟩,⟨⟨(R u7 Z722 7),(R (R Z5063 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,Z6244,Z1833,Z1833⟩,⟨(R Z2634 u35 35),(R Z7693 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4405 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z2057,(R Z6738 u28 28),Z2057,Z2057⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z324 71),(R Z4782 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1374,(R Z5579 u93 93),Z1374,Z1374⟩,⟨Z2250,Z6929,Z2250,Z2250⟩,Z3352⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4910 u20 20) u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),Z5984,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7257,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3675⟩,⟨⟨Z811,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z811,Z811⟩,⟨(R Z1870 u116 116),Z6392,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2729,(R (R Z7746 u28 28) u116 116),Z2729,Z2729⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨Z180,Z4524,Z180,Z180⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z6828,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4820 u76 76) u93 93),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1449,(R Z5617 u96 96),Z1449,Z1449⟩,⟨(R Z2289 u112 112),Z6988,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3422⟩,⟨⟨Z620,(R Z4962 u117 117),Z620,Z620⟩,⟨Z1751,Z6056,Z1751,Z1751⟩,⟨(R u48 (R u16 Z2461 16) 48),Z7364,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3739⟩,⟨⟨Z864,(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),Z864,Z864⟩,⟨(R Z1921 u117 117),Z6476,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7808,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4199 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1966,Z6585,Z1966,Z1966⟩,(R u120 Z2914 120)⟩,⟨⟨Z269,(R Z4743 u76 76),Z269,Z269⟩,⟨(R u120 Z1224 120),(R Z5438 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,Z6885,Z2180,Z2180⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z427 65),(R Z4850 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,Z5709,Z1558,Z1558⟩,⟨Z2336,Z7049,Z2336,Z2336⟩,Z3506⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4997,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u99 Z1805 99),Z6184,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2585,(R Z7646 u28 28),Z2585,Z2585⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R Z4356 u117 117),Z35,Z35⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5227 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6708,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5523 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u99 Z2230 99),Z6905,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3318⟩,⟨⟨Z503,(R Z4878 u76 76),Z503,Z503⟩,⟨(R (R Z1628 u28 28) u64 64),Z5886,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z7141,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3595⟩,⟨⟨(R u71 Z745 71),(R (R Z5068 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R u99 Z2656 99),Z7724,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4431 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),Z5262,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2069,(R Z6754 u28 28),Z2069,Z2069⟩,Z3018⟩,⟨⟨(R u71 Z331 71),(R Z4802 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R (R Z5594 u96 96) u117 117),Z1378,Z1378⟩,⟨(R u48 Z2255 48),Z6955,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3372⟩,⟨⟨(R u16 Z551 16),(R (R Z4916 u20 20) u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1724,Z6000,Z1724,Z1724⟩,⟨(R u63 Z2418 63),(R Z7263 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3694⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,Z6416,Z1876,Z1876⟩,⟨(R Z2740 u61 61),(R (R Z7764 u28 28) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4560,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5418 u93 93) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4826 u76 76) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1459,(R Z5626 u96 96),Z1459,Z1459⟩,⟨(R (R Z2293 u76 76) u112 112),Z7003,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3428⟩,⟨⟨Z626,(R Z4969 u93 93),Z626,Z626⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R (R u48 Z2475 48) u64 64),Z7513,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3762⟩,⟨⟨(R u90 Z899 90),(R (R Z5129 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1926,Z6492,Z1926,Z1926⟩,⟨(R u126 Z2816 126),Z7812,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4223,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨Z1973,Z6600,Z1973,Z1973⟩,(R u120 (R Z2926 u116 116) 120)⟩,⟨⟨Z289,(R Z4749 u76 76),Z289,Z289⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5495 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2187 u122 122),Z6890,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨Z436,(R (R Z4855 u76 76) u117 117),Z436,Z436⟩,⟨Z1564,Z5730,Z1564,Z1564⟩,⟨Z2345,Z7059,Z2345,Z2345⟩,Z3524⟩,⟨⟨Z705,Z5006,Z705,Z705⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6200,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7656,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4380 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5235 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6717,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z314 7),(R Z4772 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1359,(R Z5534 u93 93),Z1359,Z1359⟩,⟨Z2242,Z6912,Z2242,Z2242⟩,Z3322⟩,⟨⟨Z518,(R (R Z4894 u76 76) u117 117),Z518,Z518⟩,⟨(R u1 Z1678 1),Z5918,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2384 126),(R Z7168 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1848 99),Z6280,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2668,(R Z7733 u28 28),Z2668,Z2668⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z5271,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6762 u116 116),Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),(R Z4807 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5603 u96 96),Z1388,Z1388⟩,⟨(R u48 Z2259 48),(R Z6972 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3378⟩,⟨⟨(R u16 Z559 16),(R Z4924 u96 96),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1739,Z6020,Z1739,Z1739⟩,⟨(R Z2449 u112 112),(R Z7288 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6436,Z1893,Z1893⟩,⟨(R Z2745 u61 61),(R Z7774 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4644,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5422 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z6852,Z2159,Z2159⟩,Z3107⟩,⟨⟨(R Z386 u80 80),(R (R Z4830 u76 76) u96 96),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1470 u61 61),(R Z5641 u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2304,Z7023,Z2304,Z2304⟩,Z3446⟩,⟨⟨(R Z649 u93 93),(R Z4979 u96 96),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1759,Z6104,Z1759,Z1759⟩,⟨(R u57 Z2518 57),(R Z7537 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R u90 Z910 90),(R (R Z5136 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1934,Z6516,Z1934,Z1934⟩,⟨Z2837,Z7837,Z2837,Z2837⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4313 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5209 u96 96),Z1046,Z1046⟩,⟨Z1977,Z6664,Z1977,Z1977⟩,(R u120 (R Z2930 u116 116) 120)⟩,⟨⟨Z293,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z293,Z293⟩,⟨(R u121 Z1277 121),(R (R Z5511 u93 93) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u35 35),Z6895,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u63 Z3229 63)⟩,⟨⟨Z473,(R Z4862 u76 76),Z473,Z473⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5759,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7084,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3548⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5058 u20 20) u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1829,Z6224,Z1829,Z1829⟩,⟨Z2613,(R Z7680 u116 116),Z2613,Z2613⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4391 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R Z5241 u96 96),Z1086,Z1086⟩,⟨(R u71 Z2023 71),(R Z6729 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z318 71),(R Z4776 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5557 u93 93),Z1369,Z1369⟩,⟨Z2246,Z6923,Z2246,Z2246⟩,Z3337⟩,⟨⟨Z538,(R (R Z4906 u20 20) u84 84),Z538,Z538⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2396 u112 112),Z7227,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3620⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R (R Z5096 u20 20) u84 84),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1855,Z6356,Z1855,Z1855⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7738 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3882⟩⟩,⟨⟨⟨Z163,(R Z4463 u96 96),Z163,Z163⟩,⟨(R u7 Z1137 7),Z5283,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R Z6804 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4815 u76 76) u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1392,(R Z5611 u96 96),Z1392,Z1392⟩,⟨Z2270,Z6979,Z2270,Z2270⟩,Z3385⟩,⟨⟨Z606,(R Z4952 u93 93),Z606,Z606⟩,⟨Z1744,Z6032,Z1744,Z1744⟩,⟨(R Z2453 u127 127),Z7340,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3722⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6452,Z1899,Z1899⟩,⟨(R u62 Z2781 62),(R Z7789 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R Z6861 u116 116),Z2164,Z2164⟩,(R Z3120 u122 122)⟩,⟨⟨(R u1 Z398 1),(R (R Z4836 u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),Z5663,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2316 u61 61),(R Z7029 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3472⟩,⟨⟨(R u16 Z653 16),(R Z4983 u96 96),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1763,Z6128,Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R Z7566 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3799⟩,⟨⟨(R Z940 u20 20),(R (R Z5149 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1952,(R Z6548 u28 28),Z1952,Z1952⟩,⟨(R Z2848 u56 56),(R Z7848 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,(R (R Z5160 u20 20) u84 84),Z961,Z961⟩,⟨Z1961,Z6577,Z1961,Z1961⟩,(R u120 Z2908 120)⟩,⟨⟨Z259,(R Z4740 u76 76),Z259,Z259⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5434 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2173,Z6880,Z2173,Z2173⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z421 65),(R Z4843 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,Z5678,Z1554,Z1554⟩,⟨Z2325,Z7042,Z2325,Z2325⟩,Z3501⟩,⟨⟨Z685,Z4992,Z685,Z685⟩,⟨(R u99 Z1799 99),Z6168,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2581,Z7634,Z2581,Z2581⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z5223 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z6692,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z298,(R (R (R Z4760 u20 20) u76 76) u84 84),Z298,Z298⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5517 u93 93) u96 96) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u99 Z2223 99),Z6900,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z486 90),(R Z4871 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1608,Z5794,Z1608,Z1608⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z7133 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R (R Z5064 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,Z6248,Z1834,Z1834⟩,⟨(R u99 Z2651 99),Z7700,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4407 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨(R u120 Z2059 120),Z6744,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z325 71),(R (R Z4799 u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R Z5588 u96 96),Z1375,Z1375⟩,⟨Z2252,Z6931,Z2252,Z2252⟩,Z3353⟩,⟨⟨(R Z545 u67 67),(R (R Z4911 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u65 Z1704 65),Z5988,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7260,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3689⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6400,Z1871,Z1871⟩,⟨Z2731,(R Z7759 u28 28),Z2731,Z2731⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4540 u117 117),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5303 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z6839 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4821 u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1450,(R Z5620 u96 96),Z1450,Z1450⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6990 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3424⟩,⟨⟨Z621,(R (R Z4966 u93 93) u96 96),Z621,Z621⟩,⟨Z1752,Z6060,Z1752,Z1752⟩,⟨(R u48 (R u16 Z2463 16) 48),Z7503,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3741⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5125 u20 20) u84 84) u96 96),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1923 u117 117),Z6480,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7809,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4200 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5178 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1968,Z6588,Z1968,Z1968⟩,(R u120 Z2920 120)⟩,⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5439 u96 96) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2183 u122 122),Z6887,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z428 65),(R Z4851 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),(R Z5713 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2339,(R Z7051 u116 116),Z2339,Z2339⟩,Z3519⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5000,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 Z1808 99),Z6188,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2586,(R Z7648 u28 28),Z2586,Z2586⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4371 u93 93) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5230 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z6712 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5524 u93 93),Z1341,Z1341⟩,⟨(R u99 Z2232 99),Z6906,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3319⟩,⟨⟨Z514,(R Z4881 u76 76),Z514,Z514⟩,⟨Z1659,Z5898,Z1659,Z1659⟩,⟨(R u62 Z2368 62),Z7142,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,Z6264,Z1838,Z1838⟩,⟨(R u99 Z2658 99),Z7727,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4435 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R Z5264 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 Z2072 120),Z6755,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z332 71),(R Z4803 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R Z5596 u96 96),Z1381,Z1381⟩,⟨Z2256,(R Z6957 u116 116),Z2256,Z2256⟩,Z3373⟩,⟨⟨(R u16 Z553 16),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1726,Z6008,Z1726,Z1726⟩,⟨Z2438,Z7267,Z2438,Z2438⟩,Z3696⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z6420,Z1879,Z1879⟩,⟨(R Z2741 u61 61),(R Z7765 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4584,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5419 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R (R Z6846 u28 28) u116 116),Z2131,Z2131⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4827 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R Z5628 u96 96) u117 117),Z1461,Z1461⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7007 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3441⟩,⟨⟨Z629,(R Z4970 u93 93),Z629,Z629⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u90 Z907 90),(R (R Z5132 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,(R Z6496 u28 28),Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z7813 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5185 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1974,Z6620,Z1974,Z1974⟩,(R u120 (R Z2927 u116 116) 120)⟩,⟨⟨Z290,(R (R (R Z4751 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5504 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2188 u122 122),(R Z6891 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨Z440,(R Z4857 u76 76),Z440,Z440⟩,⟨(R u63 Z1566 63),(R Z5739 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2346,Z7060,Z2346,Z2346⟩,Z3545⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5013,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6212,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7657,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4384 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1080,(R Z5236 u96 96),Z1080,Z1080⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),(R Z4773 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R (R Z5538 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2243 48),Z6919,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3323⟩,⟨⟨Z519,(R Z4896 u76 76),Z519,Z519⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5942,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2391 126),Z7203,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R Z754 u80 80),(R (R Z5090 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1849 99),Z6284,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2669,(R Z7735 u28 28),Z2669,Z2669⟩,Z3879⟩⟩,⟨⟨⟨Z141,(R Z4452 u96 96),Z141,Z141⟩,⟨Z1129,(R Z5273 u117 117),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4809 u76 76) u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1389,(R (R Z5604 u96 96) u117 117),Z1389,Z1389⟩,⟨(R u48 Z2260 48),Z6973,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3380⟩,⟨⟨(R u16 Z564 16),Z4926,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1740,(R Z6024 u116 116),Z1740,Z1740⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7333 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6440,Z1894,Z1894⟩,⟨Z2772,Z7784,Z2772,Z2772⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4688,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5423 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,(R Z6854 u116 116),Z2161,Z2161⟩,Z3116⟩,⟨⟨Z387,(R (R Z4832 u76 76) u96 96),Z387,Z387⟩,⟨(R Z1471 u61 61),(R (R Z5643 u96 96) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2306,Z7024,Z2306,Z2306⟩,Z3469⟩,⟨⟨(R Z650 u93 93),(R Z4980 u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1760,Z6108,Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R Z7559 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩,⟨⟨(R Z913 u84 84),(R (R Z5138 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z6520,Z1937,Z1937⟩,⟨(R u63 Z2839 63),Z7843,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4315 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5216,Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z6668 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z294,(R (R (R Z4756 u20 20) u76 76) u84 84),Z294,Z294⟩,⟨(R u90 Z1316 90),(R (R Z5512 u93 93) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2212,Z6896,Z2212,Z2212⟩,(R u63 Z3230 63)⟩,⟨⟨(R u90 Z476 90),(R (R Z4864 u76 76) u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5775 u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2354 62),Z7086,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,(R Z6228 u116 116),Z1830,Z1830⟩,⟨Z2620,Z7681,Z2620,Z2620⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4392 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5242 u96 96),Z1088,Z1088⟩,⟨Z2030,Z6731,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z320 71),(R Z4778 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1370,(R (R Z5562 u93 93) u117 117),Z1370,Z1370⟩,⟨(R u48 Z2247 48),Z6924,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3339⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5968,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2401,Z7239,Z2401,Z2401⟩,Z3633⟩,⟨⟨(R u16 Z775 16),(R (R Z5097 u20 20) u84 84),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1857,Z6360,Z1857,Z1857⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7739 u28 28) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4464 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),Z5286,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6813,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4816 u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5612 u96 96),Z1393,Z1393⟩,⟨Z2271,(R Z6980 u116 116),Z2271,Z2271⟩,Z3386⟩,⟨⟨Z609,(R Z4953 u96 96),Z609,Z609⟩,⟨Z1746,Z6036,Z1746,Z1746⟩,⟨(R u48 Z2455 48),(R Z7341 u116 116),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3733⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z6456 u28 28),Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z7791,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4736 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5429 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z6874,Z2166,Z2166⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u1 Z404 1),(R Z4838 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1515 62),Z5667,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2318 u61 61),Z7031,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3488⟩,⟨⟨(R u16 Z654 16),(R Z4985 u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1764,(R Z6132 u28 28),Z1764,Z1764⟩,⟨(R u121 Z2548 121),(R Z7603 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3800⟩,⟨⟨(R Z941 u20 20),(R (R Z5151 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1954,(R Z6556 u28 28),Z1954,Z1954⟩,⟨(R u120 Z2857 120),(R Z7849 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4148 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1963,Z6580,Z1963,Z1963⟩,(R u120 Z2912 120)⟩,⟨⟨Z267,(R Z4741 u76 76),Z267,Z267⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5435 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2175,(R Z6881 u116 116),Z2175,Z2175⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z422 65),(R Z4847 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1555,(R Z5698 u117 117),Z1555,Z1555⟩,⟨Z2332,(R Z7043 u28 28),Z2332,Z2332⟩,Z3503⟩,⟨⟨Z687,Z4994,Z687,Z687⟩,⟨(R u99 Z1802 99),Z6172,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2582,Z7639,Z2582,Z2582⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5224 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5519 u93 93) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u99 Z2224 99),Z6901,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z488 u76 76),(R Z4874 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u16 Z1609 16),Z5874,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7137,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3591⟩,⟨⟨(R u7 Z725 7),(R (R Z5065 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1835,Z6252,Z1835,Z1835⟩,⟨Z2652,Z7701,Z2652,Z2652⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5256,Z1112,Z1112⟩,⟨(R u120 Z2062 120),(R Z6746 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z4800 u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5589 u96 96),Z1376,Z1376⟩,⟨(R u48 Z2253 48),Z6950,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3355⟩,⟨⟨(R u16 Z547 16),(R (R Z4912 u20 20) u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1712,(R Z5992 u28 28),Z1712,Z1712⟩,⟨(R u63 Z2413 63),Z7261,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3690⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,Z6404,Z1873,Z1873⟩,⟨Z2735,(R (R Z7761 u28 28) u116 116),Z2735,Z2735⟩,(R (R (R Z3977 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4548,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1148 7),Z5305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z6840 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3071⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1455,(R (R Z5621 u96 96) u117 117),Z1455,Z1455⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6995 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3425⟩,⟨⟨Z623,(R Z4967 u93 93),Z623,Z623⟩,⟨Z1753,Z6068,Z1753,Z1753⟩,⟨(R u48 (R u16 Z2467 16) 48),Z7508,(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3756⟩,⟨⟨(R u90 Z895 90),(R (R Z5127 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,Z6484,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7810 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4203 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1971,Z6592,Z1971,Z1971⟩,(R u120 Z2924 120)⟩,⟨⟨Z287,(R Z4746 u76 76),Z287,Z287⟩,⟨Z1235,(R Z5441 u96 96),Z1235,Z1235⟩,⟨(R Z2185 u122 122),Z6888,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z430 65),(R Z4853 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1562 63),Z5715,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2342,Z7055,Z2342,Z2342⟩,Z3521⟩,⟨⟨(R Z703 u94 94),Z5002,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6192,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2596,(R (R Z7650 u28 28) u116 116),Z2596,Z2596⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4372 u93 93) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5231 u93 93) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6713,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4770 u76 76) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1352,(R Z5530 u93 93),Z1352,Z1352⟩,⟨(R u99 Z2233 99),Z6909,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3320⟩,⟨⟨Z515,(R Z4889 u76 76),Z515,Z515⟩,⟨(R u1 Z1666 1),Z5906,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),(R Z7143 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3609⟩,⟨⟨(R u71 Z748 71),(R (R Z5071 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1845 99),Z6272,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2659 99),(R Z7728 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4439 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),Z5266,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2075 120),Z6759,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4804 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1384,(R Z5599 u96 96),Z1384,Z1384⟩,⟨Z2257,Z6965,Z2257,Z2257⟩,Z3375⟩,⟨⟨Z555,Z4922,Z555,Z555⟩,⟨Z1729,Z6012,Z1729,Z1729⟩,⟨Z2440,(R Z7285 u116 116),Z2440,Z2440⟩,Z3707⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨(R Z2743 u61 61),Z7771,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4635 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z5420 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,Z6848,Z2141,Z2141⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z4828 u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1464,(R Z5630 u96 96),Z1464,Z1464⟩,⟨Z2295,Z7010,Z2295,Z2295⟩,Z3443⟩,⟨⟨Z632,(R Z4971 u93 93),Z632,Z632⟩,⟨Z1757,(R Z6096 u116 116),Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z7520 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R u90 Z908 90),(R (R Z5133 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,Z6500,Z1931,Z1931⟩,⟨Z2825,Z7814,Z2825,Z2825⟩,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4240 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1041,Z1041⟩,⟨Z1975,Z6628,Z1975,Z1975⟩,(R u120 Z2928 120)⟩,⟨⟨Z291,(R (R (R Z4753 u20 20) u76 76) u84 84),Z291,Z291⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5509 u93 93) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z453,(R Z4859 u76 76),Z453,Z453⟩,⟨Z1574,(R Z5748 u117 117),Z1574,Z1574⟩,⟨Z2347,Z7064,Z2347,Z2347⟩,Z3546⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5019,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6216,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2611 u122 122),Z7661,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4387 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,(R Z5237 u96 96),Z1081,Z1081⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6720,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z316 7),(R Z4774 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),(R Z5542 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,Z6920,Z2244,Z2244⟩,Z3326⟩,⟨⟨Z531,(R (R Z4899 u76 76) u117 117),Z531,Z531⟩,⟨(R u65 Z1692 65),Z5956,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),Z7204,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3615⟩,⟨⟨(R u16 Z770 16),(R (R Z5092 u20 20) u84 84),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u99 Z1851 99),Z6292,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2674,(R Z7736 u28 28),Z2674,Z2674⟩,Z3880⟩⟩,⟨⟨⟨Z159,(R (R Z4455 u96 96) u117 117),Z159,Z159⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6794,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R Z5606 u96 96),Z1390,Z1390⟩,⟨(R u48 Z2261 48),Z6976,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3382⟩,⟨⟨Z599,Z4929,Z599,Z599⟩,⟨Z1741,Z6028,Z1741,Z1741⟩,⟨(R (R Z2451 u112 112) u127 127),Z7334,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z6444 u116 116),Z1895,Z1895⟩,⟨(R u62 Z2777 62),Z7787,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5425 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,Z6858,Z2162,Z2162⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u1 Z389 1),(R (R Z4833 u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1504 62),(R Z5645 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,(R Z7025 u116 116),Z2310,Z2310⟩,Z3470⟩,⟨⟨(R Z651 u93 93),(R Z4981 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,Z6120,Z1761,Z1761⟩,⟨(R u121 Z2541 121),Z7561,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789⟩,⟨⟨Z917,(R (R Z5142 u20 20) u84 84),Z917,Z917⟩,⟨Z1945,Z6524,Z1945,Z1945⟩,⟨(R u63 Z2842 63),(R Z7844 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4316 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5218 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z6672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z295,(R (R (R Z4757 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨(R u90 Z1317 90),(R (R Z5513 u93 93) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2213 u35 35),Z6897,(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u90 Z483 90),(R Z4866 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5784 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z7107,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3572⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z6232,Z1831,Z1831⟩,⟨Z2626,Z7682,Z2626,Z2626⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4399 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,(R (R Z5243 u96 96) u117 117),Z1089,Z1089⟩,⟨(R u48 Z2041 48),Z6732,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z321 71),(R Z4779 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,(R Z5564 u93 93),Z1372,Z1372⟩,⟨(R u48 Z2248 48),Z6926,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3341⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z4908 u20 20) u84 84) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5976,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u48 Z2402 48),(R Z7248 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3663⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1859,Z6368,Z1859,Z1859⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7743 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4516,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4817 u76 76) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),(R (R Z5613 u96 96) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2276,Z6983,Z2276,Z2276⟩,Z3388⟩,⟨⟨Z615,Z4955,Z615,Z615⟩,⟨Z1749,Z6040,Z1749,Z1749⟩,⟨(R u48 (R u16 Z2458 16) 48),(R Z7356 u28 28),(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3735⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6460,Z1919,Z1919⟩,⟨(R u62 Z2790 62),(R Z7792 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4737 u76 76) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R Z5431 u96 96),Z1177,Z1177⟩,⟨Z2167,(R Z6876 u116 116),Z2167,Z2167⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u1 Z405 1),(R Z4839 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1516 62),(R Z5668 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2319 u61 61),(R Z7032 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3489⟩,⟨⟨(R u16 Z656 16),(R Z4986 u96 96),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u99 Z1793 99),Z6136,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2556 u117 117),Z7607,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨(R Z942 u20 20),(R (R Z5152 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R Z6560 u28 28),Z1957,Z1957⟩,⟨(R u120 Z2858 120),(R Z7851 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32563 ok32563)
