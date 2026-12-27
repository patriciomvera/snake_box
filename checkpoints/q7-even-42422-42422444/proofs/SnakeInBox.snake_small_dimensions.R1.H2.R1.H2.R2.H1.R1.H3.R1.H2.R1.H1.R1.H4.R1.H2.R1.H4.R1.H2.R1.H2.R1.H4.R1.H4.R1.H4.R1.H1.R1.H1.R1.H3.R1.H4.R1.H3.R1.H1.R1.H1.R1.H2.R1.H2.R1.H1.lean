import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7305631310497920057364) (lf 155653)) (node (lf 35736342732825) (lf 126452897726554) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 138004279689228) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731907717) (lf 3473785) (lf 7010483408616565243930) (lf 9731907717)) (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8412616117599299239990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897071) (lf 1130500274633703462) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450129) (lf 7113768971) (lf 15570599972) (lf 1450129)) (node (lf 103915460010125) (lf 94565113888796) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843407) (lf 131948912394298) (lf 1843407) (lf 1843407)) (node (lf 206716307161176) (lf 6493884492663606050824) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84122774184073) (lf 117656804573242) (lf 108864402407486) (lf 84122774184073)) (node (lf 12282388643) (lf 1026943867054456860) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 8412724221582542372950) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 127552476348424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3260747) (lf 7453376399873705295892) (lf 1335431)) (node (lf 123708011454609) (lf 1080987063388209163) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231151776) (lf 864790090541957172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 135805324288199) (lf 1130500273559961622) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 774702707851493400) (lf 111061009776666) (lf 1155085)) (node (lf 11879637157) (lf 8265006119719660945432) (lf 11879637157) (lf 11879637157)) (node (lf 1477229061188665412) (lf 1080963973643976758) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 24696987758) (lf 138000118513706) (lf 24696987758) (lf 24696987758))) (node (node (lf 7748434236364146507923) (lf 94567328858156) (lf 11140792358) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 864791188308672540) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1026926274868363328) (lf 1728595) (lf 1728595)) (node (lf 7986864191) (lf 675614716802023432) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738707987) (lf 900825487650652224) (lf 122059347443786) (lf 50031738707987)) (node (lf 1499191) (lf 7379508371979579588652) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 1080989262411497562) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7453178237092054122508) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 7453223278585886048278) (lf 4630618117)) (node (lf 12013838499) (lf 810731499300290584) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 8855401024664405458996) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 1130507970409906202) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 1035911486239457304) (lf 7453250305681208459296) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 8486466127796380549144) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1026926274868150330) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 16846143582) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 98965375369268) (lf 7453277332776530870314) (lf 47830836387863)) (node (lf 62126769446957) (lf 126450682773532) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7305649318299359805448) (lf 3252619) (lf 3252619))) (node (node (lf 2214830101) (lf 1116998269764829248) (lf 127556100227134) (lf 2214830101)) (node (lf 1107989974220161174) (lf 94564040261676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609909481630) (lf 1117019159479009382) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440941) (lf 104463000387596) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3309935) (lf 10067050518) (lf 73735)) (node (lf 11611185315) (lf 8412490000317058220056) (lf 11611185315) (lf 11611185315)) (node (lf 15369576645) (lf 1035927976698921014) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098538) (lf 1130514567882424352) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 105557411463179) (lf 7453376406470775062560) (lf 1187857)) (node (lf 26941055131661) (lf 1026904285038542872) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 117654858416186) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 138001997561926) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 963870384875814966) (lf 127554758049834) (lf 1253401)) (node (lf 132503030833297) (lf 1026930672914726940) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 1008916274808094792) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293449) (lf 122054918258696) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 1117002667811340360) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 8855401020266358947884) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 137997836812296) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 1044943974596919308) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 91269397528596) (lf 155659)) (node (lf 35736342700049) (lf 9060565082) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028256) (lf 8412535051706494795828) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 1130491477332590612) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 13490069641) (lf 3219847) (lf 1044923084815204378) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 8486322012608304431128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 9150485880549023481910) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076833871) (lf 1130512369261789222) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570207763) (lf 136348502523932) (lf 7453367401470543560740) (lf 5570207763)) (node (lf 8707709976289488486540) (lf 98959939239964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16175079631) (lf 900825484630753344) (lf 16175079631) (lf 16175079631)) (node (lf 140754200477928) (lf 5682263782215928414216) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 720660063086346376) (lf 6040272907) (lf 15570812990) (lf 720660063086346376)) (node (lf 169328347856932) (lf 1117015860944044060) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087627) (lf 9150593984532266614870) (lf 6376087627) (lf 6376087627)) (node (lf 3293463) (lf 5682272791614206427148) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3359063) (lf 8781559987581718446100) (lf 1597579)) (node (lf 1008911880453079184) (lf 125351439925259) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 1130512368188047382) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887652990688889487364) (lf 900803493189844999) (lf 130852219371546) (lf 9887652990688889487364)) (node (lf 15637815463) (lf 8855301930079440338968) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147973) (lf 1008906379203444790) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192074417) (lf 16845766704) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004465171) (lf 94567328989228) (lf 7453340380972290916390) (lf 29139004465171)) (node (lf 12819243183) (lf 1008906378532012060) (lf 12819243183) (lf 12819243183)) (node (lf 12470404365078690807826) (lf 1116998268757950528) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 210014640521278) (lf 6125012661583527231496) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590957989897410068490) (lf 105562445135936) (lf 1900632) (lf 85232590957989897410068490)) (node (lf 65424633159703) (lf 8855247897879028072492) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 1117019159478976602) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 7453205258689818394636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 7305658333195195957270) (lf 9463472261)) (node (lf 15235080355) (lf 900803493189877784) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 98963160776756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915977) (lf 137999044771866) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 1080947482513244184) (lf 108862389141536) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 1008889885857890328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1116998268757737530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 1130512370872401982) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 1035926879402246196) (lf 108863060230186) (lf 84023517546404981246148614)) (node (lf 11216124835161333678124) (lf 900825483422728220) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48934106488855) (lf 8486466154184659615816) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 7453232278088559411208) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 963880280748900424) (lf 909834882774548548) (lf 1302559)) (node (lf 34638576050203) (lf 94565114003500) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1130484879457419272) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 122055186694156) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3457393) (lf 7305766419586253045782) (lf 1122439)) (node (lf 125905692565667) (lf 6715425574329711493144) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 7379562420672666271798) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 1130534359092019232) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 117657073008668) (lf 1044946174962384928) (lf 2214731785)) (node (lf 1351104630041640972) (lf 1080947480969691160) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 7114276922) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 138002265997386) (lf 974935) (lf 974935))) (node (node (lf 18143619768329) (lf 1008906381418037302) (lf 11811881008) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 117653784674332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108003719927611542) (lf 8855464086054305038408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 855758701897170952) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1008923973335646294) (lf 12819095707) (lf 12819095707)) (node (lf 4362592303) (lf 1080958476085837868) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 1130485979237498892) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 5682272796012252938260) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 104463537258516) (lf 548899)) (node (lf 87046200935750735069642768) (lf 136348502523994) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421857) (lf 963869282075623476) (lf 106115691421857) (lf 106115691421857)) (node (lf 65427854647335) (lf 1130500273425743892) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 106507) (lf 3408255) (lf 747682206444732442) (lf 106507)) (node (lf 88859811120685952352403462) (lf 900803493190123544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8486466144289054965814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110620845065368920025317422) (lf 138004279902246) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 819749693805658119) (lf 7453250308979743342630) (lf 10403094675)) (node (lf 3288719403) (lf 98962086723612) (lf 3288719403) (lf 3288719403)) (node (lf 1974497) (lf 900825485704495168) (lf 1974497) (lf 1974497)) (node (lf 17181909224) (lf 7453151213295266594824) (lf 17181909224) (lf 17181909224))) (node (node (lf 87971199090824) (lf 126452897726522) (lf 15570862148) (lf 87971199090824)) (node (lf 103915996995733) (lf 1117018059967332380) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 8855473100950141190230) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 82472767504396) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7453178242589612261398) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 8412616116499787612212) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 138004279771158) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 774698310208405636) (lf 963853892201398296) (lf 8781505947684724785178) (lf 774698310208405636)) (node (lf 15637717129) (lf 8412616101106624823320) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147913) (lf 8855464076158700388406) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177905) (lf 1130514568956166192) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147925139) (lf 819754091852234763) (lf 1044943976341749798) (lf 12147925139)) (node (lf 16040452267) (lf 1080963973643681820) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 8855446067257749012544) (lf 14430134467) (lf 14430134467)) (node (lf 17248952545) (lf 7453178234893030866952) (lf 17248952545) (lf 17248952545))) (node (node (lf 86871821664394) (lf 1026926274868150283) (lf 15973810286) (lf 86871821664394)) (node (lf 105015642841255) (lf 7896026213243641315372) (lf 105015642841255) (lf 105015642841255)) (node (lf 105784551419033653416149022) (lf 8486529217773582450784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7453232280287582666764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 96767089967126) (lf 10000375941)) (node (lf 1351717) (lf 1026904284635299864) (lf 1351717) (lf 1351717)) (node (lf 1459221259681833026) (lf 8855473082258443518004) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16712016101) (lf 1130493677161185312) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695883) (lf 94567328481308) (lf 15570567200) (lf 1695883)) (node (lf 96218878664867) (lf 1080947480969560088) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663117) (lf 1026930672914726970) (lf 1663117) (lf 1663117)) (node (lf 2056403) (lf 138004280098878) (lf 2056403) (lf 2056403))) (node (node (lf 118209782161559) (lf 100059450884103) (lf 130853293113386) (lf 118209782161559)) (node (lf 11879702701) (lf 1026926274868150300) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 1008916274136957000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 96766150443016) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 1026930675263766600) (lf 127556637098054) (lf 6375612447)) (node (lf 1414162721943142426) (lf 7896107278036934131756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821409) (lf 1130493675550572552) (lf 17248821409) (lf 17248821409)) (node (lf 3391797) (lf 7453340366678639755276) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1044939577221431318) (lf 1122313)) (node (lf 15369347237) (lf 810731501850624024) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 8412580088802280210486) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676909) (lf 16845668388) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 9328869404) (lf 7453232293481722200100) (lf 10805715085)) (node (lf 97318390292621) (lf 94561892663324) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 123152416636986) (lf 1958095) (lf 1958095)) (node (lf 7986667575) (lf 138003608223832) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 100062672109579) (lf 8781505959779352690736) (lf 48930482233365)) (node (lf 3557187619) (lf 117654858416156) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 1080973869248757832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 1044942874816839688) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 1035945571368353878) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 8855446056262632734764) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848542244) (lf 1130494775330652172) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244351) (lf 8191029990041315360788) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 15570468884) (lf 1204357)) (node (lf 106113677910169) (lf 1035951068658057312) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 1080962874132086836) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012120989734) (lf 1130491477466808342) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1155211) (lf 83571943604235) (lf 7453277323980437848090) (lf 1155211)) (node (lf 15503581351) (lf 83569997725720) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 1008906378532306998) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436039342) (lf 1130507971483648042) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013723795) (lf 94567328596012) (lf 104464745218086) (lf 12013723795)) (node (lf 3154468903) (lf 98963160465436) (lf 3154468903) (lf 3154468903)) (node (lf 15101141137) (lf 8486466149786613104704) (lf 15101141137) (lf 15101141137)) (node (lf 2105581) (lf 6493929528659879837704) (lf 2105581) (lf 2105581))) (node (node (lf 32437539397651) (lf 9329000506) (lf 122059079008326) (lf 32437539397651)) (node (lf 103366241173652) (lf 131948912394268) (lf 103366241173652) (lf 103366241173652)) (node (lf 794653) (lf 123152416637018) (lf 794653) (lf 794653)) (node (lf 3293467) (lf 6125012663782550487052) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 720658409657204758) (lf 2483101701)) (node (lf 6644097059) (lf 136348770959466) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 963869282344288308) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1130494776270176282) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 1008889888475185176) (lf 127553684307994) (lf 385041)) (node (lf 1044931881714614408) (lf 9150485864056349065240) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012041) (lf 900825483422728250) (lf 15638012041) (lf 15638012041)) (node (lf 9445818464107210014896) (lf 16845881406) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147925125) (lf 900818886352863239) (lf 999890383050309670) (lf 12147925125)) (node (lf 8781505959783715651750) (lf 117653516009500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1720468) (lf 9150611986836148224064) (lf 1720468) (lf 1720468)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 105562445267008) (lf 1044943977952362558) (lf 15944730714125)) (node (lf 135802505322647) (lf 819749697295401004) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926440472734) (lf 1035953265735155812) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260715) (lf 7305703363693911605260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 104463671476246) (lf 13221666949)) (node (lf 55528357404677) (lf 1116976278524887064) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369543875) (lf 963870381587251254) (lf 15369543875) (lf 15369543875)) (node (lf 16712016073) (lf 16845635616) (lf 16712016073) (lf 16712016073))) (node (node (lf 1433759) (lf 100064886702108) (lf 1044939577892519968) (lf 1433759)) (node (lf 94569476931722) (lf 1008889886529028120) (lf 94569476931722) (lf 94569476931722)) (node (lf 1941645) (lf 117653784674362) (lf 1941645) (lf 1941645)) (node (lf 1728691) (lf 138001863344196) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 864791193341919286) (lf 8781505956480817807402) (lf 7895918115861830975622)) (node (lf 16174686383) (lf 1116998268757737500) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 1080973869248626760) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 107761266884616) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 109960223342664) (lf 127556905533514) (lf 4228112407)) (node (lf 12685058221) (lf 8486403088396713525292) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 16845438984) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8781505939988143390732) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 8781559988681230073878) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 8855247886883911794712) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 9150449851752004452406) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584211051) (lf 1130514568150859812) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456905) (lf 125353654517788) (lf 792723700276658212) (lf 11879456905)) (node (lf 103915728511141) (lf 94564040146972) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1080989262411497530) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 1130534363252768862) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573011789929414664) (lf 1116992772206690358) (lf 1044943977012838448) (lf 10330573011789929414664)) (node (lf 3691405331) (lf 126450683035676) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882073) (lf 1035945568885227606) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 1044943974328483848) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749213) (lf 1117010364661170262) (lf 35736342749213) (lf 35736342749213)) (node (lf 105565935550622) (lf 8855473077860397006892) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474179749) (lf 1130507969470382092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 693635712381304852) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7453205263087864905748) (lf 286725)) (node (lf 53328528777241) (lf 126450683035659) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 7896026217641687826484) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070777794724) (lf 1130534357749841932) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10268778629) (lf 3506553) (lf 7305631313796454940698) (lf 10268778629)) (node (lf 30239724199971) (lf 819738701105381400) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 8486403093894271664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 16845684774) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 9329000476) (lf 130852890460196) (lf 1204243)) (node (lf 6936768500368374268044) (lf 1080958476085461020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974479) (lf 136347495776314) (lf 1974479) (lf 1974479)) (node (lf 25233924214) (lf 76974940848136) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954929289) (lf 117657073008698) (lf 111063425695806) (lf 88520954929289)) (node (lf 12282388627) (lf 1035951066443415580) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438467608) (lf 8486511197877514797142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3293515) (lf 891794095985967124) (lf 1597575)) (node (lf 864779649745617040) (lf 1080987065200279648) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933595480224) (lf 8265006135112823734324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 16845553686) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740152582149) (lf 810731504870522904) (lf 10335485978) (lf 24740152582149)) (node (lf 11208532105) (lf 8412580072309605793816) (lf 11208532105) (lf 11208532105)) (node (lf 1477220814650114056) (lf 1116992771199811638) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317723713584) (lf 1130525563669954602) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 122056931524646) (lf 1220629)) (node (lf 7449600047) (lf 900819985864507420) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1035933474257322048) (lf 6107619411) (lf 6107619411)) (node (lf 7449862207) (lf 8191029983444245594120) (lf 7449862207) (lf 7449862207))) (node (node (lf 85231410240267290920763402) (lf 963875882433953856) (lf 15570911306) (lf 85231410240267290920763402)) (node (lf 30239992635415) (lf 7896017206044386557996) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338139) (lf 1117018059967332442) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 693631314334793740) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 738672808166719510) (lf 2483200005)) (node (lf 15235063971) (lf 819738698689249304) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1008905279020679220) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803303) (lf 1130511268944838682) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187979) (lf 83569997447175) (lf 7453277327278972731424) (lf 1187979)) (node (lf 58827026571307) (lf 963853890255241240) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175256455500754599946) (lf 1035933474257109050) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 2056424) (lf 679987) (lf 679987))) (node (node (lf 47832447000599) (lf 1008905281637974068) (lf 792726998811541546) (lf 47832447000599)) (node (lf 62125695672337) (lf 7114014748) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721043) (lf 963880277460566088) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260675) (lf 7453223270889304653832) (lf 3260675) (lf 3260675))) (node (node (lf 2214830093) (lf 963880277192015879) (lf 1071961172301512766) (lf 2214830093)) (node (lf 1107986125593821334) (lf 1008900880973905964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 9150666050922397696102) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 108861046964236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3375473) (lf 122055857782806) (lf 188423)) (node (lf 12148056227) (lf 8486276976612030644248) (lf 12148056227) (lf 12148056227)) (node (lf 13490495621) (lf 100062672142390) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545428901930) (lf 137999447425056) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 105562444922908) (lf 891800693055733792) (lf 1140957193)) (node (lf 24741897609229) (lf 8855464059666025971736) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 123151745499194) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 1130525565549002822) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 963870381587218443) (lf 107763951239216) (lf 18143619768341)) (node (lf 12953460881) (lf 109958276907036) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951430) (lf 9150593976835685220424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326217) (lf 15570370568) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 1117002668079775816) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 1008900880974168108) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 8191264172823892541452) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7453232284685629177876) (lf 286731)) (node (lf 53330676293657) (lf 7114276875) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 8486322028001467220020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 56631493189671) (lf 1130493676355878932) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13490135177) (lf 3416479) (lf 91269800181786) (lf 13490135177)) (node (lf 10847144907794593103878) (lf 819738702179123224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 963870381855916086) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833839) (lf 1130514568285077542) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 136347495137291) (lf 7453376408669798318116) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 864790088797028380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843401) (lf 8265042170506912530496) (lf 1843401) (lf 1843401)) (node (lf 140754200477928) (lf 5903624711100845686792) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 87971199107220) (lf 9328869434) (lf 130854635290686) (lf 87971199107220)) (node (lf 169328347856916) (lf 1035953265466703900) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087579) (lf 8486529212276024311894) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 6051207673089068548108) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3424599) (lf 999880487445659668) (lf 1335443)) (node (lf 8265006124671624741008) (lf 1080989262411497483) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4765294659) (lf 7896107282434980642868) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1130514567211335702) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652997286160605194) (lf 900803497418096664) (lf 7453340374375221149722) (lf 9887652997286160605194)) (node (lf 15637733513) (lf 7896107267041817853976) (lf 15637733513) (lf 15637733513)) (node (lf 110514274869385) (lf 8855446061760190873654) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248952559) (lf 1130507971886301232) (lf 17248952559) (lf 17248952559))) (node (node (lf 29139004497941) (lf 1080958476085461003) (lf 1044939578295173158) (lf 29139004497941)) (node (lf 16040468655) (lf 1026920777309929500) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 8412724209487914467392) (lf 1761491) (lf 1761491)) (node (lf 17249018097) (lf 6272586614173472079880) (lf 17249018097) (lf 17249018097))) (node (node (lf 86871821664394) (lf 1008911878707740736) (lf 15972810840) (lf 86871821664394)) (node (lf 11437512784544503578662) (lf 819749694074175532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087631) (lf 131948912394330) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 7453223273088327909388) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 7453232285785140805654) (lf 10000343173)) (node (lf 12013887651) (lf 963853888912588824) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1080962874132348980) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 1130525562596212762) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 111061412429856) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 1026904284635807768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263322349706) (lf 963880277192015930) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 1080962874132037639) (lf 111062083518506) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 963875879145439260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 963880278534307912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 109960491647048) (lf 999906875724726340) (lf 2214846491)) (node (lf 1414164371814629418) (lf 1080958476085575724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457315872) (lf 1130485978969063432) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244337) (lf 15570403340) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7453340372176197894166) (lf 1237127)) (node (lf 125906229436579) (lf 7084360455804573614104) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543813) (lf 7896071254737473241142) (lf 15369543813) (lf 15369543813)) (node (lf 1974509) (lf 1130494776941264932) (lf 1974509) (lf 1974509))) (node (node (lf 3288473609) (lf 6040027143) (lf 127554086961184) (lf 3288473609)) (node (lf 1351106279510409228) (lf 1116976278525526040) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695947) (lf 131948912263226) (lf 1695947) (lf 1695947)) (node (lf 974903) (lf 1130525565817438282) (lf 974903) (lf 974903))) (node (node (lf 48930482233367) (lf 1026920779659116598) (lf 15570698288) (lf 48930482233367)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 9150611991234194735176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260685) (lf 8191210127429340741640) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 1008923973604081750) (lf 14966579355) (lf 14966579355)) (node (lf 4362592287) (lf 1116987273641672748) (lf 4362592287) (lf 4362592287)) (node (lf 1035953273856082082) (lf 1130488178260787212) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 82473304375316) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 108861583835156) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 136347495645195) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 98962086772788) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219142) (lf 1130507970007253012) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 221195) (lf 3441023) (lf 93468823470106) (lf 221195)) (node (lf 12282290339) (lf 963853888912834584) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489772093574) (lf 963870382929657910) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192058031) (lf 1130534359494672422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 819749693805658123) (lf 96768163708966) (lf 12013707411)) (node (lf 3288719399) (lf 1008905279020367900) (lf 3288719399) (lf 3288719399)) (node (lf 1843345) (lf 963875879414054976) (lf 1843345) (lf 1843345)) (node (lf 2105595) (lf 666607517547266056) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 126453166161978) (lf 130855037943876) (lf 1269787)) (node (lf 99517816152213) (lf 126450951569436) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 1117010363385987158) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 7305586270103599759372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3490139) (lf 693636811892932630) (lf 1089541)) (node (lf 2885984291) (lf 131948912394247) (lf 2885984291) (lf 2885984291)) (node (lf 5570650179) (lf 8486403092794760036404) (lf 5570650179) (lf 5570650179)) (node (lf 8781695141208057757862) (lf 1130534358420930582) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 139275) (lf 963853892469833752) (lf 7453376403172240179226) (lf 139275)) (node (lf 15637815433) (lf 8486403077401597247512) (lf 15637815433) (lf 15637815433)) (node (lf 15638012101) (lf 1035927976967716918) (lf 15638012101) (lf 15638012101)) (node (lf 17248952553) (lf 1130525564072607792) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516071190661) (lf 819754097556504628) (lf 8781541983078813581350) (lf 99516071190661)) (node (lf 12819226791) (lf 1116992771199516700) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8486529200181396406336) (lf 14430134419) (lf 14430134419)) (node (lf 17248952513) (lf 87970057289736) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236565) (lf 1035933476472012864) (lf 8191237178713918963774) (lf 18143888236565)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 8855464099248444571744) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162411) (lf 93467883945996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 7305703369191469744150) (lf 11074117765)) (node (lf 55528357404707) (lf 1035911484024258584) (lf 55528357404707) (lf 55528357404707)) (node (lf 1459205866317692932) (lf 9150666023434607001652) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638241481) (lf 1130494776672829472) (lf 15638241481) (lf 15638241481))) (node (node (lf 1302663) (lf 98959536390155) (lf 7453340377673756033056) (lf 1302663)) (node (lf 783720904639398026) (lf 1116976278525394968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624713357) (lf 1035937872303685690) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 1130534361105285182) (lf 2056371) (lf 2056371))) (node (node (lf 118209782145171) (lf 100064886734902) (lf 7453340383171314171946) (lf 118209782145171)) (node (lf 106114751783085) (lf 1035933474257109020) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 1026930672914874440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 7453277314084833198088) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1026930675532202056) (lf 1071965570348023878) (lf 2080595991)) (node (lf 11584834533905444192282) (lf 900814489514475564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140752589668512) (lf 1130494775062216712) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424565) (lf 855760900920426508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 882787996242837526) (lf 40133852209157)) (node (lf 12148056197) (lf 8264952076524132401176) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 8486367065097252634678) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941677) (lf 1130507971080994852) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 123151744991243) (lf 93469494558756) (lf 11879456909)) (node (lf 103915460059301) (lf 864785690750451740) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1080987063388209210) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 16846225496) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 100064887128118) (lf 7305793455477668479024) (lf 48929945329673)) (node (lf 3557187603) (lf 1117010363385823260) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 1117002666804592712) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 7453376393276635529224) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 117657073172566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 8486529189186280128556) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603336999258325028) (lf 1130496974353940492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 6272586620770541846548) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 7453340371076686266388) (lf 1335429)) (node (lf 123705863954585) (lf 123154362876000) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 1116991671687921716) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643271) (lf 1130493676490096662) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 117656804573195) (lf 1044931880908357658) (lf 1269899)) (node (lf 15503646887) (lf 7379562404179991855128) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1026920777310224438) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 1130511270018580522) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161207443) (lf 864785690750451723) (lf 107763280150566) (lf 14161207443)) (node (lf 4228243499) (lf 1080962874132037660) (lf 4228243499) (lf 4228243499)) (node (lf 16174882961) (lf 963875880487796800) (lf 16174882961) (lf 16174882961)) (node (lf 2105533) (lf 82472499068936) (lf 2105533) (lf 2105533))) (node (node (lf 50029725442067) (lf 131948912001035) (lf 15570878534) (lf 50029725442067)) (node (lf 99517749035156) (lf 136347495776284) (lf 99517749035156) (lf 99517749035156)) (node (lf 191321466421276) (lf 1080987063388209242) (lf 191321466421276) (lf 191321466421276)) (node (lf 3391773) (lf 6272586616372495335436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 6272631657866327261206) (lf 4630585349)) (node (lf 6644129827) (lf 1117024658043895920) (lf 6644129827) (lf 6644129827)) (node (lf 14161584323) (lf 8265105214304626065460) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 1130496975293464602) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 647185) (lf 1008889888743620632) (lf 7453223284083444187168) (lf 647185)) (node (lf 127554490237064) (lf 963853889181499416) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044945627757707400) (lf 963875879145439290) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974947) (lf 16845946950) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 900818890580885556) (lf 127554489614374) (lf 810731505810817156)) (node (lf 1450033) (lf 6040272924) (lf 1450033) (lf 1450033)) (node (lf 14094467220) (lf 1035933474525855808) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139))) (node (node (lf 1946378261) (lf 1080969472745799744) (lf 909831584239665214) (lf 1946378261)) (node (lf 135801968320663) (lf 8855256905078282829868) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269340830) (lf 8855473108646722584676) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309867) (lf 7453277316283856453644) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3539307) (lf 107762206408726) (lf 13221798021)) (node (lf 55528894275589) (lf 6715389545532692463640) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543875) (lf 100061598400566) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579048063176) (lf 1130507970812559392) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1695903) (lf 3892543495) (lf 8781505950983259668512) (lf 1695903)) (node (lf 95668988559498) (lf 8855446045267516456984) (lf 95668988559498) (lf 95668988559498)) (node (lf 129755929673868) (lf 1008923970718318650) (lf 129755929673868) (lf 129755929673868)) (node (lf 1126035161941164210) (lf 1130525565414785092) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7896026202252887867526) (lf 900819985864507399) (lf 882798991359115306) (lf 7896026202252887867526)) (node (lf 12953460909) (lf 963880277192015900) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 1117002666804461640) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 108860778528776) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 109960491778120) (lf 127558247759960) (lf 6375596055)) (node (lf 105565801316524) (lf 900814490588217388) (lf 105565801316524) (lf 105565801316524)) (node (lf 6778806339) (lf 1130507969201946632) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 7453367388276404027404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 999881586957287446) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 819738698957897752) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 7896107283534492270646) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929871) (lf 1130525563267301412) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187977) (lf 126450682527755) (lf 108862657576996) (lf 1187977)) (node (lf 97318390243469) (lf 1008900880973791260) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1117018059967332410) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 138004683096174) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638421454856) (lf 105557411708939) (lf 8191264192615101841456) (lf 10330573015638421454856)) (node (lf 12282405043) (lf 7114276892) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 117654858448982) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 8191264170624869285896) (lf 3195157) (lf 3195157))) (node (node (lf 53328528793629) (lf 123151745499147) (lf 53328528793629) (lf 53328528793629)) (node (lf 105565935485086) (lf 9150620983040286703660) (lf 105565935485086) (lf 105565935485086)) (node (lf 130307497435301) (lf 1130512367516958732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440961) (lf 8191048004439824875540) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 720657310145576980) (lf 548869)) (node (lf 35736342732817) (lf 126453166162010) (lf 35736342732817) (lf 35736342732817)) (node (lf 1441187619047604256) (lf 819754094268170292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 1130485979774369812) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3539321) (lf 7453205266386399789082) (lf 13490004101)) (node (lf 56628540137507) (lf 8264961083723387158552) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007083520195) (lf 900819988146356278) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584210991) (lf 1130507971215212582) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 131948911755275) (lf 7453340379872779288612) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 1116987273641295900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101190345) (lf 1117024657037197370) (lf 15101190345) (lf 15101190345)) (node (lf 206716307161176) (lf 7453115184498247565320) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954912905) (lf 6040272903) (lf 12751405118) (lf 88520954912905)) (node (lf 819754100241744018) (lf 123152416636956) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12691900403601495359512) (lf 1008923971389489238) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8191246162823429537812) (lf 1204363)) (node (lf 1008894837821472912) (lf 1117015861950873696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027620231053472) (lf 8412580087702768582708) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407143526567) (lf 1130507970141470742) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 819738704125280280) (lf 122056126218266) (lf 80999653353768227677749252)) (node (lf 15637733541) (lf 8486367048604578218008) (lf 15637733541) (lf 15637733541)) (node (lf 1477229061188648968) (lf 8412724203990356328502) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 24696987696) (lf 138004279935018) (lf 24696987696) (lf 24696987696))) (node (node (lf 15944596496403) (lf 1035922481624170540) (lf 15570616358) (lf 15944596496403)) (node (lf 11879702699) (lf 963870381587218460) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 105560230543424) (lf 5839151171) (lf 5839151171)) (node (lf 210014640652382) (lf 1044917586049024008) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590831888008332066826) (lf 963875879145439243) (lf 130855440597066) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 810742496966901804) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 126450951569498) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 6272613637970259607564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 1044925283570057238) (lf 4630683653)) (node (lf 11476983971) (lf 83566776254488) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1026919677798596660) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404873) (lf 1130512368456482842) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187975) (lf 83569997447179) (lf 1044931881311010848) (lf 1187975)) (node (lf 58827831877675) (lf 8855401009271242670104) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 105560230330426) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1666396739890462770) (lf 16846274670) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84022336846697872777953286) (lf 1026919680147488820) (lf 104465013653546) (lf 84022336846697872777953286)) (node (lf 62126769446929) (lf 131948912001052) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775721031) (lf 8265105225299742343240) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 8781388844198808289288) (lf 3293443) (lf 3293443))) (node (node (lf 1946329101) (lf 963880280480464968) (lf 8781650082664010203198) (lf 1946329101)) (node (lf 1107989974220062870) (lf 1026915279751823404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338137) (lf 1117024657037197418) (lf 6510338137) (lf 6510338137)) (node (lf 3522861) (lf 111060070252556) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3408241) (lf 15570485270) (lf 319495)) (node (lf 15369281699) (lf 774702705905336344) (lf 15369281699) (lf 15369281699)) (node (lf 1876165) (lf 1080963973643714614) (lf 1876165) (lf 1876165)) (node (lf 1630361895557480490) (lf 1130525562998865952) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 117656804573212) (lf 909815091565248544) (lf 2214731789)) (node (lf 26941055082509) (lf 1035911484293300248) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 125351037190202) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 138004280164422) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 100064886997046) (lf 108863462883376) (lf 13745439023113)) (node (lf 16174817457) (lf 1080973869248479260) (lf 16174817457) (lf 16174817457)) (node (lf 999917328870719638) (lf 8486529204579442917448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178765) (lf 130851011411976) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 117656804606038) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 1035922479141044268) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 138004279656456) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 8781559983183671934988) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 93468420816916) (lf 286739)) (node (lf 53330676293649) (lf 9329000538) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 8855256909476329340980) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780391) (lf 1130494775867523092) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7305658335394219212826) (lf 7379382255801213173892)) (node (lf 10847144912192639614982) (lf 8855256894083166552088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7896134315035445444742) (lf 8265105215404137693238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960527) (lf 137999850078246) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570256915) (lf 136348770959388) (lf 93469628776486) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 900818886352863260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974473) (lf 8412616123096857378880) (lf 1974473) (lf 1974473)) (node (lf 17181909238) (lf 81372987424776) (lf 17181909238) (lf 17181909238))) (node (node (lf 84122707067016) (lf 123154631229498) (lf 108864805060676) (lf 84122707067016)) (node (lf 1387137825643986964) (lf 125351439925276) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586635) (lf 8855464093750886432854) (lf 6107586635) (lf 6107586635)) (node (lf 3408153) (lf 6272568601973985820684) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3178841) (lf 84672461881366) (lf 1597587)) (node (lf 1008911880453030032) (lf 1117018060974129252) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033730115) (lf 900818887560986676) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 137998776336406) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611021453) (lf 900803493189845003) (lf 855768597501820954) (lf 11611021453)) (node (lf 11879620745) (lf 900803494398197784) (lf 11879620745) (lf 11879620745)) (node (lf 15638012103) (lf 8486529194683838267446) (lf 15638012103) (lf 15638012103)) (node (lf 16175194289) (lf 1130511270421233712) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182728842672787832836) (lf 1080958477897957420) (lf 882796792335859750) (lf 10182728842672787832836)) (node (lf 11745452199) (lf 1035927976698888220) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 8486511185782886891584) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 84671522357256) (lf 17249018081) (lf 17249018081))) (node (node (lf 10604470410) (lf 1008911878976176192) (lf 15571075166) (lf 10604470410)) (node (lf 11437512784544503578646) (lf 7084369473998944649260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087583) (lf 136347495776346) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 738667310608580620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 6494019608349008805910) (lf 11074084997)) (node (lf 15235113123) (lf 83568923738136) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 1116991671688183860) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638257865) (lf 138004279803930) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302667) (lf 1116976279800709144) (lf 10738139168) (lf 1302667)) (node (lf 90068884532267570048622602) (lf 1035911484024766488) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663173) (lf 109957203165242) (lf 1663173) (lf 1663173)) (node (lf 2023603) (lf 138001460691006) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1080962874132037643) (lf 11409227818) (lf 84023517546408279781031942)) (node (lf 91882494649641645491191824) (lf 105559156588572) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 8855401035659521736776) (lf 52232641372183) (lf 52232641372183)) (node (lf 3416479) (lf 93467615510536) (lf 3416479) (lf 3416479))) (node (node (lf 2214846487) (lf 1008916276754251848) (lf 1044946177512521798) (lf 2214846487)) (node (lf 1414164371814629402) (lf 7379562415175108132908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821471) (lf 1130488177992351752) (lf 17248821471) (lf 17248821471)) (node (lf 3309873) (lf 130851279847436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3539313) (lf 855766398478565398) (lf 1368199)) (node (lf 12148121765) (lf 7379508360984463310872) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 864791190053584950) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 1130496975964553252) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 9060433948) (lf 91270471270436) (lf 3288604689)) (node (lf 97318390292645) (lf 9150666008041444212760) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695943) (lf 136347495645242) (lf 1695943) (lf 1695943)) (node (lf 7986798679) (lf 138004280197194) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 1026920777309929483) (lf 130853695766576) (lf 48929945346057)) (node (lf 3691421747) (lf 1026938369496236060) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1035937872572366920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 1044939576281907208) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1035945568885194759) (lf 12819095703) (lf 12819095703)) (node (lf 4228341815) (lf 8412724198492798189612) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 1130491476795719692) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7305586274501646270484) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 111060607123476) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 136348770959450) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 1008905279020417076) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219110) (lf 1130534358286712852) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 352267) (lf 3473791) (lf 7010528444612839030810) (lf 352267)) (node (lf 15503515811) (lf 83568923983896) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436235982) (lf 1130500274902138922) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161191059) (lf 819749699509993516) (lf 7305703377987562766374) (lf 14161191059)) (node (lf 4228259887) (lf 1026919677798285340) (lf 4228259887) (lf 4228259887)) (node (lf 1974417) (lf 8265105220901695832128) (lf 1974417) (lf 1974417)) (node (lf 2056429) (lf 8191020976244990836744) (lf 2056429) (lf 2056429))) (node (node (lf 32437673631771) (lf 9060565050) (lf 111063962566726) (lf 32437673631771)) (node (lf 103915996881045) (lf 1080990361923141660) (lf 103915996881045) (lf 103915996881045)) (node (lf 794715) (lf 1026943867054456922) (lf 794715) (lf 794715)) (node (lf 3244315) (lf 7453160222693544607756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3178845) (lf 87970996813846) (lf 872488965)) (node (lf 2886000675) (lf 131948912394251) (lf 2886000675) (lf 2886000675)) (node (lf 6644392003) (lf 8855337974269622157364) (lf 6644392003) (lf 6644392003)) (node (lf 9076843046387410583718) (lf 1130491477735243802) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 139271) (lf 83571944144920) (lf 8781559990880253329434) (lf 139271)) (node (lf 96768164659336) (lf 900803495471939608) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490495625) (lf 8855473083357955145782) (lf 13490495625) (lf 13490495625)) (node (lf 16175145137) (lf 138004279984176) (lf 16175145137) (lf 16175145137))) (node (node (lf 10268876933) (lf 98959939239947) (lf 909818390100131878) (lf 10268876933)) (node (lf 16040452263) (lf 105557411708956) (lf 16040452263) (lf 16040452263)) (node (lf 14161584277) (lf 1026926275271098432) (lf 14161584277) (lf 14161584277)) (node (lf 17248821441) (lf 7453205256490795139080) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236557) (lf 105560230330375) (lf 891817185730150462) (lf 18143888236557)) (node (lf 105015642742935) (lf 8412535047308448284716) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 8855473106447699329120) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 7453277321781414592534) (lf 13221601413)) (node (lf 55528894275619) (lf 83569997479960) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 864791188308705334) (lf 13490495683) (lf 13490495683)) (node (lf 16712081641) (lf 1130496975696117792) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433735) (lf 98965375057948) (lf 855771896036704288) (lf 1433735)) (node (lf 783720904639398026) (lf 8412724187497681911832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1941701) (lf 109958276907066) (lf 1941701) (lf 1941701)) (node (lf 1859795) (lf 1130512371275055172) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 864791193073483830) (lf 855777393594843178) (lf 118209782210711)) (node (lf 132503030849709) (lf 105560230330396) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038389123694614) (lf 1035937872303833160) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 792708307113869320) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1035937874518523976) (lf 8781650087062056714310) (lf 4228112411)) (node (lf 12953559221) (lf 8265042159511796252716) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 1130496974085505032) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 8191210129628363997196) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133852274697) (lf 3539315) (lf 891795195497594902) (lf 40133852274697)) (node (lf 15369412773) (lf 8412526029114077249560) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 864791191127326774) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1130511269615927332) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 123154631229468) (lf 765702102512386084) (lf 1187981)) (node (lf 95119232770189) (lf 900814488306286620) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1035953265466703930) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 138004682096728) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233353) (lf 1080963973643681803) (lf 882802289893998640) (lf 48930482233353)) (node (lf 3959873587) (lf 123151745499164) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1008923970718351446) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 891787498916200456) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 1080981567373705302) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 1026915280154820652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848296484) (lf 1130500272888872972) (lf 195719848296484) (lf 195719848296484)) (node (lf 3350935) (lf 7305604288900155785236) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 855765298966937620) (lf 1597573)) (node (lf 123708011454623) (lf 123154631311456) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305052832) (lf 7379562419573154644020) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407277777095) (lf 1130494776001740822) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 83571943637016) (lf 104463939911706) (lf 1400971)) (node (lf 127005875298467) (lf 7896071238244798824472) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1035927976699183158) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 1130512369530224682) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013756563) (lf 900814488306286599) (lf 108862791794726) (lf 12013756563)) (node (lf 7449468971) (lf 1116991671687872540) (lf 7449468971) (lf 7449468971)) (node (lf 16175079569) (lf 8855401031261475225664) (lf 16175079569) (lf 16175079569)) (node (lf 1941693) (lf 7305586267904576503816) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 131950724382778) (lf 130855172161606) (lf 50031738724379)) (node (lf 846776247694688404) (lf 1117024657037197340) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 1117015860944044122) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 6493992586751244533782) (lf 1409392645)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 8412679166894570913844) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 1130500273828397082) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 1026904286984699928) (lf 91270202834976) (lf 647199)) (node (lf 127555161342088) (lf 8265105198911463276568) (lf 127555161342088) (lf 127555161342088)) (node (lf 1663051) (lf 105559156588602) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 16845979722) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 963869285364187188) (lf 1071947978161979430) (lf 1237015)) (node (lf 62126769446959) (lf 123151745237020) (lf 62126769446959) (lf 62126769446959)) (node (lf 14094467220) (lf 8855473088855513284672) (lf 14094467220) (lf 14094467220)) (node (lf 3219847) (lf 6493992579054663139336) (lf 3219847) (lf 3219847))) (node (node (lf 1946378253) (lf 1080969471201902603) (lf 1044946176975650878) (lf 1946378253)) (node (lf 855784546461073558) (lf 864785690750566444) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269275294) (lf 1080989262411546724) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375405) (lf 792710506137124876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 108861718052886) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 7379472332187444281368) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646789) (lf 1008906378532044854) (lf 1646789) (lf 1646789)) (node (lf 61030076604459) (lf 1130511269347491872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 3892543499) (lf 7453367399271520305184) (lf 1695919)) (node (lf 1417261) (lf 9150593950447406153752) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1026938369496236090) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 900819990092513334) (lf 8781541985277836836906) (lf 7896026205551489900678)) (node (lf 16174686381) (lf 109957203165212) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 8412724213885960978504) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 111059801817096) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1080973870792310856) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8412679162496524402732) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130512367248523272) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 882782498684698636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 127553415872534) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 7084369463003828371480) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 900819987072614454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1130534359360454692) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 126453166161948) (lf 111061680865316) (lf 11879587985)) (node (lf 103915728511117) (lf 1026915279751708700) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 126450951569466) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 6051162634893771505672) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573015638421438472) (lf 105562444922938) (lf 127555160703024) (lf 10330573015638421438472)) (node (lf 12148170915) (lf 131948912263196) (lf 12148170915) (lf 12148170915)) (node (lf 53332287234073) (lf 1080981565830021206) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 8781559980984648679432) (lf 3227925) (lf 3227925))) (node (node (lf 35736342749209) (lf 123154631229530) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144030826654) (lf 1080958476085968940) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070778040516) (lf 1130514566540247052) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473729) (lf 6272613642368306118676) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286727) (lf 3227973) (lf 1044923084412551188) (lf 286727)) (node (lf 53330676293661) (lf 7114276871) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 8264961099116549947444) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 1130488178797658132) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268844169) (lf 3187075) (lf 720660608680460314) (lf 10268844169)) (node (lf 56628540203047) (lf 8412535036313332006936) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 8855337975369133785142) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960551) (lf 1130511269750145062) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812111379) (lf 131950724382748) (lf 8781505953182282924068) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 819754091852234780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174932169) (lf 7896107289032050409536) (lf 16174932169) (lf 16174932169)) (node (lf 25233924184) (lf 5534689829625983565832) (lf 25233924184) (lf 25233924184))) (node (node (lf 720660063086346376) (lf 9060433978) (lf 122058542137406) (lf 720660063086346376)) (node (lf 1482805) (lf 1080987063388209180) (lf 1482805) (lf 1482805)) (node (lf 6376087635) (lf 8855446079352376918102) (lf 6376087635) (lf 6376087635)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3277139) (lf 1044943975133790228) (lf 1335435)) (node (lf 1008911880453079192) (lf 1117015862219309152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620096835744) (lf 8486367063997741006900) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 127008828350631) (lf 1130511268676403222) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887580933094851559428) (lf 83572212318232) (lf 15570518042) (lf 9887580933094851559428)) (node (lf 11879637129) (lf 864774698452910104) (lf 11879637129) (lf 11879637129)) (node (lf 13490512069) (lf 8486511180285328752694) (lf 13490512069) (lf 13490512069)) (node (lf 16175194345) (lf 1130534359763107882) (lf 16175194345) (lf 16175194345))) (node (node (lf 29138736029715) (lf 94565113888779) (lf 130853024677926) (lf 29138736029715)) (node (lf 11879702695) (lf 100061598367772) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1080969471202115648) (lf 5839151123) (lf 5839151123)) (node (lf 210014640652350) (lf 6051225685288554807304) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590957989897477251082) (lf 105559156588555) (lf 14898937944) (lf 85232590957989897477251082)) (node (lf 65425170161703) (lf 8486313016404165951532) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510338127) (lf 1080990361923141722) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 7305631306099873546252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 91269531746326) (lf 4630814725)) (node (lf 12013854883) (lf 864774695634042904) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1035926877187555380) (lf 15235375299) (lf 15235375299)) (node (lf 16175145191) (lf 1130514567479771162) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302673) (lf 83572212711448) (lf 104464342564896) (lf 1302673)) (node (lf 58827831861283) (lf 9150548914451132366872) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175328519692063694858) (lf 1080969471201902650) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056439) (lf 1130511271360757822) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 1026919677798285323) (lf 107763548586026) (lf 84023517438318590189256710)) (node (lf 11215908654132681342992) (lf 136347495383068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 8412679177889687191624) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 91268592222216) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 963880277192015883) (lf 1071984267414585406) (lf 10477894764999764770828)) (node (lf 9076653868811560468630) (lf 1035922479140782124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 1130480481410842632) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 9395961868) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3441009) (lf 130851950936086) (lf 581639)) (node (lf 99517413499043) (lf 8855211858086892765208) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613957) (lf 1116992771199549494) (lf 1613957) (lf 1613957)) (node (lf 13355938164155175485482) (lf 138004279853088) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473613) (lf 117653515763723) (lf 8191264183819008819232) (lf 3288473613)) (node (lf 1351106279510458380) (lf 8855473066865280729112) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 126450683035706) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 1130534361642156102) (lf 974951) (lf 974951))) (node (node (lf 48929945346069) (lf 1008906381149601846) (lf 111062486171696) (lf 48929945346069)) (node (lf 16174686353) (lf 1117002666804314140) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553951382) (lf 1026930673317609544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 7453340364479616499720) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 117657073041494) (lf 10671579287) (lf 10671579287)) (node (lf 4362592311) (lf 94565114265644) (lf 4362592311) (lf 4362592311)) (node (lf 15504007363) (lf 1130534357481406472) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 999876089399148556) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7453250299084138692628) (lf 548883)) (node (lf 87045020344130017658339344) (lf 131950724382810) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691421873) (lf 900818886352912436) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 1130496974890811412) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 3383707) (lf 7453232287984164061210) (lf 1138699)) (node (lf 10847144912193109417990) (lf 864774695634288664) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 8412679167994082541622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 1130525563401519142) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 810742494416699403) (lf 7305676356389798494246) (lf 10134659219)) (node (lf 1433647) (lf 963869282075574300) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 8486403099391829803072) (lf 1646737) (lf 1646737)) (node (lf 16712122600) (lf 7305577260705321746440) (lf 16712122600) (lf 16712122600))) (node (node (lf 87971199107208) (lf 125351036928011) (lf 13154058308) (lf 87971199107208)) (node (lf 169328347742228) (lf 1080989262411497500) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107521051) (lf 1035945569153761366) (lf 6107521051) (lf 6107521051)) (node (lf 3490073) (lf 6493929530858903093260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3227993) (lf 7010456384819777716246) (lf 1597603)) (node (lf 1335331) (lf 126450951569415) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 8265042163909842763828) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 1130525562327777302) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11610988677) (lf 900803497686532120) (lf 8191210137324945391642) (lf 11610988677)) (node (lf 15637815461) (lf 8265042148516679974936) (lf 15637815461) (lf 15637815461)) (node (lf 13490512009) (lf 1026920777712959542) (lf 13490512009) (lf 13490512009)) (node (lf 16175177961) (lf 1130512369932877872) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268876947) (lf 1116987274916986924) (lf 7453376409769309945894) (lf 10268876947)) (node (lf 12819226795) (lf 100062672109596) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 1008911876761583680) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 7305604282303086018568) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403070090) (lf 1026926277217255488) (lf 130856782774366) (lf 10403070090)) (node (lf 11437512780695877238806) (lf 7379517379178834346028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054863) (lf 1117024657037197402) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 91268860657676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 7453250300183650320406) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 1008889885857382424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715013) (lf 8412724202890844700724) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175145189) (lf 1130534358689366042) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433739) (lf 94560953008139) (lf 122056528871456) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 83569997987864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1941707) (lf 1008916274136809530) (lf 1941707) (lf 1941707)) (node (lf 2056419) (lf 1130525565012131902) (lf 2056419) (lf 2056419))) (node (node (lf 100615582834835) (lf 1116991672695062580) (lf 15570649130) (lf 100615582834835)) (node (lf 11216124835161333678096) (lf 1008911876090232860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151174) (lf 9150548940839411433544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 7453250292487068925960) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 1008916277022687304) (lf 999907975236354118) (lf 4228128799)) (node (lf 1414164371814563866) (lf 864785693569187884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321377) (lf 1130491476527284232) (lf 15101321377) (lf 15101321377)) (node (lf 3375413) (lf 7305766414088694906892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3359091) (lf 8191210135125922136086) (lf 1630343)) (node (lf 11611185285) (lf 7896017195049270280216) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 8265006136212335362102) (lf 47833655337027) (lf 47833655337027)) (node (lf 1941733) (lf 1130500274499485732) (lf 1941733) (lf 1941733))) (node (node (lf 9731940489) (lf 6040027147) (lf 7305658340891777351716) (lf 9731940489)) (node (lf 103915728511147) (lf 819749693805658140) (lf 103915728511147) (lf 103915728511147)) (node (lf 1827023) (lf 1026943867054456890) (lf 1827023) (lf 1827023)) (node (lf 7986798647) (lf 1130534361910591562) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 1035927978913873974) (lf 7453340386469849055280) (lf 18143619751945)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 8855473093253559795784) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1035945571099918422) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 8486511174787770613804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542276) (lf 1130493675819008012) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211583) (lf 675621313871790100) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 9932832788) (lf 1138821)) (node (lf 87046201075363972785569808) (lf 1026943869403299936) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744801) (lf 1026919677798334516) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400238163494748198) (lf 1130488178931875862) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 614411) (lf 3539327) (lf 7453250302382673575962) (lf 614411)) (node (lf 12282355879) (lf 1026904284635545624) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 9150548930943806783542) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 16845717546) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403111059) (lf 94561892663307) (lf 7453277330577507614758) (lf 10403111059)) (node (lf 7449485359) (lf 1035926877187244060) (lf 7449485359) (lf 7449485359)) (node (lf 16175079625) (lf 8412679173491640680512) (lf 16175079625) (lf 16175079625)) (node (lf 2056381) (lf 5903633718300100444168) (lf 2056381) (lf 2056381))) (node (node (lf 50029859676187) (lf 7114014731) (lf 13288276038) (lf 50029859676187)) (node (lf 103366241173668) (lf 1117019159478976540) (lf 103366241173668) (lf 103366241173668)) (node (lf 745501) (lf 1035951066443415642) (lf 745501) (lf 745501)) (node (lf 3277083) (lf 675616915825278988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 7453205264187376533526) (lf 1409359877)) (node (lf 3422871587) (lf 131950724382826) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 9150485879449511854132) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 1130493676758532122) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253969) (lf 83572212580376) (lf 999883785980543002) (lf 253969)) (node (lf 127555161342116) (lf 8855337958876459368472) (lf 127555161342116) (lf 127555161342116)) (node (lf 128106595131529) (lf 1080963973644107830) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952497) (lf 1130534360165761072) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147957909) (lf 864790088797028363) (lf 8191264187117543702566) (lf 12147957909)) (node (lf 16040583343) (lf 109955995090972) (lf 16040583343) (lf 16040583343)) (node (lf 1720516) (lf 8855464081656258527296) (lf 1720516) (lf 1720516)) (node (lf 3162371) (lf 720650713075810312) (lf 3162371) (lf 3162371))) (node (node (lf 2214830107) (lf 105562176831552) (lf 8191246185913173721150) (lf 2214830107)) (node (lf 135802505322663) (lf 8486322023603420708908) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269340878) (lf 1080987063388291168) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244331) (lf 765688908372852748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 792716003695263766) (lf 11074183301)) (node (lf 55528894341157) (lf 1080947480969052184) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 900819985864540214) (lf 1614019) (lf 1614019)) (node (lf 16175145161) (lf 1130500274231050272) (lf 16175145161) (lf 16175145161))) (node (node (lf 1695879) (lf 100064618266652) (lf 8191210140623480274976) (lf 1695879)) (node (lf 95669055742090) (lf 8486511163792654336024) (lf 95669055742090) (lf 95669055742090)) (node (lf 1613965) (lf 1080973869248479290) (lf 1613965) (lf 1613965)) (node (lf 1859763) (lf 1130514570298343492) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 864791188308672523) (lf 1044939578563608618) (lf 6715326495144419672198)) (node (lf 12953460911) (lf 1080969471201902620) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 109958277054536) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 104462731952136) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1035937874786959432) (lf 1071984267951456326) (lf 6375596059)) (node (lf 12953559213) (lf 8412616112101741101100) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 1044939576550342668) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 8191264178321450680342) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 8486313005409049673752) (lf 15369281669) (lf 15369281669)) (node (lf 56630151012419) (lf 8855301946572114755638) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856929895) (lf 1130512369127571492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 125351036682251) (lf 7305703376888051138596) (lf 10805715081)) (node (lf 103915460059277) (lf 963864884028997660) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 125351439925306) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 138004280361054) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421454868) (lf 1080963975456096310) (lf 7453376415266868084784) (lf 10330573015638421454868)) (node (lf 3691405347) (lf 125351037190172) (lf 3691405347) (lf 3691405347)) (node (lf 48934106505241) (lf 1026938369496268886) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 8191246156226359771144) (lf 3293455) (lf 3293455))) (node (node (lf 18144022470681) (lf 1117010364392734806) (lf 18144022470681) (lf 18144022470681)) (node (lf 105565935550638) (lf 1035922479409578028) (lf 105565935550638) (lf 105565935550638)) (node (lf 130307766132901) (lf 16845471756) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 7453178241490100633620) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 7305793440084505690132) (lf 1204359)) (node (lf 123708011454617) (lf 1080987064931844192) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151792) (lf 7896071253637961613364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777063) (lf 1130496975025029142) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 83572212072472) (lf 108861986488346) (lf 1663115)) (node (lf 8486322024707295297670) (lf 864774697379168280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 100062672404534) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 1130514568553513002) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 900814492534374444) (lf 111061815083046) (lf 14161240211)) (node (lf 4228243495) (lf 100059450884124) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069697294480) (lf 1008911876090445888) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140754267504828) (lf 7453160220494521352200) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 50031738740763) (lf 136348770959418) (lf 13556711498) (lf 50031738740763)) (node (lf 103366241058964) (lf 6715425585324827770924) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332690034775) (lf 125351439925338) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 7305604284502109274124) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 90170020102166) (lf 2483134469)) (node (lf 11476967587) (lf 774702701744455704) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 8486466143189543338036) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659657) (lf 16845586458) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647215) (lf 1026904287253135384) (lf 7453232291282698944544) (lf 647215)) (node (lf 127555161325704) (lf 8412679151501408124952) (lf 127555161325704) (lf 127555161325704)) (node (lf 58829979639883) (lf 1008911876090232890) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 2056280) (lf 811091) (lf 811091))) (node (node (lf 47830433718291) (lf 98965106933812) (lf 96768432144426) (lf 47830433718291)) (node (lf 35737416605713) (lf 125351036928028) (lf 35737416605713) (lf 35737416605713)) (node (lf 1605780) (lf 1080969471202246720) (lf 1605780) (lf 1605780)) (node (lf 3227907) (lf 90169080578056) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1080969473014235200) (lf 999903577189843006) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 900814488306401324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008928926440472734) (lf 1080990361923174502) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391789) (lf 1044931879968833548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3285391) (lf 111060741341206) (lf 1105927)) (node (lf 10773348923200854310916) (lf 7895981166252251250712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369576645) (lf 1026920777309962294) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098570) (lf 1130512368859136032) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 9328607260) (lf 882793493800976416) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 8486529178191163850776) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1035945568885194810) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 1130514570432561222) (lf 991351) (lf 991351))) (node (node (lf 7896026205551422750854) (lf 900819985864507403) (lf 909820589123387434) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 1008916274136809500) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 8486511190180933402696) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 9127526408) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1080973871060746312) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 8486466138791496826924) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 1130514566271811592) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 7453376395475658784780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 6272613645666841002010) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 7379517368183718068248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8265042165009354391606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897103) (lf 1130496976098770982) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1319057) (lf 7113768967) (lf 11006574628) (lf 1319057)) (node (lf 130304007577741) (lf 1035922479140667420) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695945) (lf 1080990361923141690) (lf 1695945) (lf 1695945)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 109960223064122) (lf 107764890763326) (lf 88520954929301)) (node (lf 12148170899) (lf 136347495645212) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 1117010363385856086) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277077) (lf 999873890375893000) (lf 3277077) (lf 3277077))) (node (node (lf 18143888220177) (lf 125353654517850) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015575691422) (lf 7084369478396991160372) (lf 105015575691422) (lf 105015575691422)) (node (lf 1062977070778040484) (lf 1130525561656688652) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522881) (lf 87970862596116) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p38728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a99ec43f1dc54cee22492f3257e3a5a99cc78502894cde722843f1c8d4cd603b800102890d361a680c0a663197475e53098ece4c1e44487c8889311241998099260e3b1438b8713261207240f881ed03d2078c21383f707420a8c71193311d514cce99580c0a6634c84989530fa61e0302997c8770f094cb669f86871a794cae3c2932590ee1dca989cdd900c60c5c0758e591c7e4c4c0b4810b261f1dd49168144a6130ccc984844901324c1c0368ec50e2e1c4c1fd83ff01be100421383b525c24c3c16e9324869b1ddc1a687cd8e8e1f32992d32524124ca69948e4b03b6385a994c1d303ae38ba992d3251d514c9e002847ea64b4c8426e800701d60a8c991c2a51bc9001e18b834725721f1c003806300ce1ce470f8e290f6610fc165865d1c554c8604980951c754c3e11e80530e2e1c5436986d10d9e4c7c1cc812104fe48a4152930d88b217f2224c33301324c1c0368ec50e2e1c5436986d1060a4c3498783fb07fe10041da930901be4b8498f812126423a5c7118ea91c7e0c740e9809309ba1b443678063257203ac6ec804909d613b491484d708914c86754931da63a39c298fc099255d4c7616f8e96a63720742625319910e1e02987d30f1ce1382e04c81b301620144705530fa61e3aa296ec06325b94c5e031803901d205a498ac077256703049598758a61f3b141998099260e3a5c11981e303d207b40f881c90e2e1c5418282df261d4c4e7118ec100c613a4060530f9c46018c98784d11d794c4642f8796a61f0c7404a84e30cba2f9c16587b50e7a1dc406080ed1c6a1644732530d8e2e0ccc389829326170fdc1ff81e3084d4c2638b8713018e03c49534e759cea374424d8e76a60f091416d53058c0a120a981c32906b60fea980c56302b14bfe189806501824ae43b984010e820fdc3d683a105114bf620083a107ed4bee0e98144a5f30ccc1e152f7910e1ea297ac8890f254bce38b871506120c3404e832f25dd4bc618692ef847e0b6a976c88710154bae4448770a5d3078c973c32908260fea410c79710be2082972c79d04214b6e085806325b54b8e10780c125661e72970c09b03594ac695881b50132380a954c6d30d8e01ac03683c325514b7e39c875900ed4b7608580c125b71dbc3b887730e721cf43a0879d0f261e1410881a50b3e051a96cc1e9253d4b5e0878156a5ab0a24969c78710be1eba968c14500ee4b3e3c088870eb14b36444877aa5970aa477d52c9911e21ba95fc09d257d4b1e2688e02a44f027c91352c58e8e1ec2961c89110ab222c42a52c18f6203043a38776a57f0cbc16b52bb81364aea95ec23505114aee08b81b0a5730d1c95bc0c1256b1f1c959c8870edd4ac60d981b51c2a380c957c05101614ab627284e125573b9c21f8eeea553034c06a83fe90d3031c06483fe8ea31d4443452a7884e0fea944c6df25121c9a952c4650bf94a8e36786c7053618c2950c27524914a7e04d81b0a3df1b7c8f743f98dbe1c0a1fbc3f901b20fda94ec3370d3a4a6e06d83faa4d31c5438983f106ca1ae43f0c4f10d391d563aa87e0849349a43f14247848e092436d46498c921c2294cd27125134a24446529782a20f0a94ac6e10e014a4e36f8728a4c349843f1529186de4a3e382928d87164a2e43d87d191161f423a7c87d0e9e1fec20352898eae21e438252878dda11d42a7528586f60e62941c45d0a6d4a06091838aa4ff048c29c527d8dee21ca93dc72b24f31954385525f8e56497a93bc6df0e0949d632c870ea4e7090401847f78eae1fda938c6eb0e5149be3ab87f7081149b620483ad0fee1f6e44787da8fa71f4c204874f0ff549ae4469269911e1f3a933c36d071549960a183aca4c7166457e48738e5e1c323c7c8730d891d4e3a9878ea4c3223c43c525f8c861c2292ec74f0fbe0eb2414c88f1051496e92b86daa4b321fc3e95257805600b42f552558de215cc929c1430aa10b4e19782d2a4a30d14104840ca49f0cb416a524d8e5a1c22925c4530026200c443873689e71c94350888d111e218a21fc09f09e610fc265524987aa0e5a923c17f248b043c09d52438e5a1c42920c34b247f1ea491ec8870f8d48ee06380cb0b7948e627c81ef0abe16e291bc3d70e3d48d606580db044948ce037848f0df21232918c06901ee0614046522f902248b642f8786a457123c310c61b0c421b6a914c0d101ae00c2120c24104861b6a913c4f50995489607b81e10306088a911c4fd01bd487e277921ea44340ac7f885492049487e0f285b8a43b1cbc388521b8de61c3a90cc0f703c2060c112422da4124832113c22d018e089a90bc5cf242b13bc28f5213883203f41b4456b86561a6a2b2c56b0d961592908c5d10e3d483e2e6871ea41b377c2c88de2a417159c2b286f90b7713b403784a7086e123a2dbc5bb01b616da904c1e50b9e13bc2de520780d213b4257848ea40b01a407d84b50119480e27684af0919480613e826b006147fe19882d6a3fb1c0c2f891fb90f647e64458842a3ef1b448fac6730e3d47ce36c86cb05360f0a8f8c6d90d96079c0f483c08a33141428c80dea3df1c0c39391ed90f247ae447888ca3d31b8c2bc870483571cb4386411f823e06aa8f3c6e50e094796296852f0061478e1a086a4a3c30dd41ef83caa3bf0914196829ea3bb47742b885751a154776683857b1a29) (ReplayFast.packedGroup 6 0x10043a083f70f5a0e841474bd980d6038407680eb01ce39546ea8bd91be54a9e0f685ad1d4616440eb809700ca0b7495380c101c203ac0738dd526da37ca953c09700ca1dc43b9873d0e8220743d6828b2483004426144b1813a0cbc16b82db26be098415b84b11daf4bcc0f6806b0e2e1c54389804901de0ac4046830503060cbc953477983da02d42d692bb1d8a3aa418b84490ef23b5c32e93251c7249047475325812a019411a934d26370b2c989c7ab260322243da52419d8a112475480b503da1de476b865d09c60b0404a83170e2e1c5436786c703ae16445038da517ce18c418282b1248203043b987411d061eb49a6524181d6376276bc09503da16b421f92bb00d6391c7458eeb03ae08d427492ff01c203b407580e71cc2377c6fe8bd98306012442ec4af01191de604a85ad087e4aec18b82dd05be0b843bc834310ba391c7458eeb03ae01949a684e925812bfe99287ac90bb138c32e885d17b2019457f8a0697b3138c32e885d012a4d8c04c8bd90e821eb49a68a2f945e39aa5fdc05301612f6604c87730182075c71b8a2f80a607ea42ec0951bfe3a3c032934d09ae1eac76d873d085a4c6a3bcc5ad25760c5c3bc84e30cba1a4442e87410f5a28bc7478a3380ca4d32517c7150e2628cc35c8647145e2f646d24a33946636ac5ecd34d15ff164471c477985c20b7c16e843f1bfa39e402982c68b5b13e499f42c7813207ee07a80b0816b07b495d8ec51d520c5c22487150e261b3c3638639016a4d940fd82c705be16b43bc86b909a22bfc32e82c51dbe39e466982b11bbe135c24d8ed695ff4d2c9a88da50d2221743a087ad269a38e42c78e8a8b5b02549a883170e2e1c4c9aa834106860b1469d8da50d06134457f80c1033e16b47258bc7a412109a57fc09526a21dc43b9873d0e8220743d6934d1d124c4c7454779a68e36fa163c1fb26ca0254224935103da4aec7628ea9062e0b1c71c8235269a1eac39e87b5059619742688e46858f4d9416381fb012a11249a886c70d9e18e47628ea9062e134457f8bc71d1608d49a687ab0e7a1ed416586790ef12bfe38b871505820c1418b87130d3e1ae41588aff178f19742c78da495ff3a2c6ef934d01d64902163c1fb26ca112436386cf0c7207b495d8ec517ca2f1c5fb865d09a2391c0ce8afe83f74d9404a844926a21b1c367863903da4aec7628ea9062e4bcc5ec930126ce0b840738be5178e2fdc57f82c7033a2fec71c8e3517de07ec97f5367812a37c46f58ded269a03b40e592c0a603137427484e71bf63b8c17085bd17f714449b44bd9816a07b47548ec517f62f6427484e724123b8a5fdc06b0da21b1c07080eb01ce371c9048183011a00649804bd9a5e64d9405a84490d8e1b3c31c8ea91d8a4d440f692bb062e1c4c36886c724124d8c1708be517b21c342b18bfb17be16a42ba8ef0a6c702546f88deb1bfe4d8c9a6536588924d447628ea9062e4dac9af8e7f1d3a375427380eb26ca37cc9b39373893a3a829b8c1cb036a0304053936f8ede221c3b25365a6d611249af8dd51d3a4d9424d84d71d354d7e04e832f05ae4d7c979536b816a07b403587170e264dac04e832f05ae0b6c1fd92f3003603bc0468183084d4dae22493510d8e1b3c31c81ed25763b1475483170e2e1c5438993211cfe38ec74e84e701f64dac3bc86b905620c14736823105161ea439c87c726da37cc07382e506954db604c804901614dae18b87170e2a3a9415883051cda08c414587ad0e821dcc9aa936b0cf22e4a9b5c195033a03041a18be4a6ab19e467e47799b4e33fc0ce8b94816b11249a88ec51d520c5c24b877925e64afc05a8df31cfe3a7407384e726ce4d546ea5367806a4c9c03d828b0eb2004439c880b08fd02d63bc92f3092e112436386cf0c723b147548317016a4d54286936705c24da65fb867917f14d9e9a88df11bf6371c9a684e7264d02d607680eb01ce37b46e3920901691de624b84490d8e1b3c31c81ed25763aa4762935526be4c849b284d1062e4d2c3bc80ed01d6373c6e68ddf045a19746d2534b89c6139c76f4779a6a21de47448e451dbe4d3432e87ad19fa36943a0819f26c11de63bc934d0f624c9c3a38ddf10264d2a3bcce391d1619742188cfd1b4a11fc0cf881501821d2c3bc53278f521ec439c87470eb2204c993536588924d7c9a88ec51d520c5c73f8e9d1baa139c07584d11d3e10c423f880b10261ce43a387590f6201ec001828aa6c71eb40eb874126c31dcc060535f81320cbc16b82f505694c9e993807aa6bb030423f877326b721dc407535985ea0b5a9abc4b70a6d4d5636884b50a6d4d4e3d8883b10254d4603280671d114d3e14580bb845e0b6a05acec1016a0c5c05d8e83269b08d414540bb817602d43d8874710263aec24b847f090210ac2a284b51db14d2e218847ea69319742c884c6a68f0b1467f53458e2e1c4c36986c70786109c1fb534388621534241534180560b6a99fc55f0b814cee27184e726533ac421f8eaea62710c42624449866611240e483fb07fe0ed43898717084e072490492e126511126762933b08924bcc95f833300da4c4c0f183fb07fe0ed414d8ea91bee1004170800709ba4cfc07f80dea67f24a43438924a6270ccc38b8713084e0fdc1fd83a1076a07c40f48ea9012a388c98982ab1d85001e04a82e101ce)) (q (ReplayFast.packedGroup 6 0x4f761f08406a7b722443f2c88b0fc94f6603080e9039a083c0a2932f0f414f5e42f87b8a7ab05bc70c53d3814a4f463dd883b0ed94f3e04c80f305f62fea9e6c87d0ff50cb6122832d05b54f2e3dd8013279320ec3a253c7a576036c0f586991c5e1c8c71953c5803206ba731ce631c3205d46e54e6382da05ac6e74e2d9c5a398c0b48de0a4df1ab434c47e3a4de1f8a43ec87f10f94f0e3bb80c0a783390495d8e24a77f058c1c553bd86de0e2a9dac2db1d314e461e0923d88024e449da47b38f6648f41a353bb97920f845e7531b846a4c6c95e53a5a72233129cfc065257a0a2405d8e3aa7230fb41f08c748fef101c3fb87e2a71f18c431a84fb0d3106b636986c7273e4e3c0d693931c7e4aec9d281e907f60f0c1b2829b1a0233f434b9390835b4e7c0d68e3ea76b0f9c63141ad8da61b1c95d83c118c606b49da8cc4835b266438b871303594ede2778ec0a71f4e7c9c793b71c7d4ee69458388a76f4aec38b86d30d8e1c4c20f83c1198a318c9dac3e71d714ece1a7869f0d294ec60f683c2a73f4e3c9cf53af8cfa36f29d6c6e90b4a1ca29cfd39f1d714eae1b78388a753182476553a79d96138c76953a181364e829d2d393274707a41ff53a185b20b5c01580d9253d4e7e71f83ed07ba0f8495d809b0e2e1b4c3638713078231d40d6c42103be06b29cec5d723f94e6e0ef92e0a577079c95d539981364e529cbc09b006e384c9cac111035d4e3e9c78e3ea7270cdc1948006a72319f4762538f83d24b829c6c37507da0f329c5c0f1263d4e2619b84f10d4e1a62446c88f111a4a4a985c36f079a1f8c44788790e0549a671d865d1c8d48369068dcc90bb0cec38b8713000e0cdc98592690676001c19b92a90e2e1b4c3638713078607b41fd8427271213ec34e861d057a0adc07b8183009a21729c4c4f1270f1b3c36393858d3a1a643238634a70713c406f529d86220c4c73f52698676001c19b87170e264a7421381e307fe0a6c34b86a724d14a761fb829b25394dee0318ea506221cf477b84e509c237749bd8ede8e7313942708738a70303bc9b652af818e0334957536386de4d8a946d28d1c2e072c70c4e07828a042c0828e06a6ff0b2c9bec0c125d61ed29b2c8870f65281e9b28a071be54dee21f86091c5200d49bcc16900ed4dde74f843f1d394dd6304936b806a029a9b4c065257a0a3c3078e9ca6cf21dc3d6536585ca0b8473653458f423b5e43b875c906f019441b48258cba3a2a3a3c4e309ce1ce6745843f1d1102d603180c126560532003c4491d8a3aa405a8ed70e8e3a2c21f8e8909ce387436986c707864d141fb81e30692100419788251cfe001c39c4747816a3b14754831708921b4c363806507864d141fb8349019e03741979365087e132c016842908724b649b38e291c4e387c273860f269a1ec43a3881308fe12647165367887e100474b8ebb1c7e139c0e9800709a237da9b2ced71d794d8e1c4824907994d7e44787e2a68f183c772533f82da3ba2996c49d1dd14c2604882e501514bfe06d83fe8c1310fc30452f381da03ac6e752c99a7619f499652b787124a9e9458702a51b07340e98e34a4631ed4983834a9daf02d47118449016a4d141a4832f0d8e078c76286d11d2e19749708e3f24123b042c88ebf0ace39262a38d7a940f0b7c6f74843809648c241bc03700ed20960e992e11c7112c6946870286931b4c36381e307860ffa05ac4491d8a02d41a484b11d76183c741460d9d16183c76f4349869218323b3d30901511d0644487668e7b4adc1a5473989a237c2306c4491d050d260f692bb016a0d243a093210c1a10fc75e460d9d8a183c11a80651d520c5c76f860d0e960b2c3d987b50e721cf43e387ab257a0e841fb8401068e039c304474b8d0e3b12306cec50c1e3aa4170860989a237ea303ce391c8e183c21f8e4486931d040f692bb264202d43028ea908923b14271865d0c0e38e4032860f1c9a39141a482df1c6e0ac46e680eb00d612b427685bb091e390c214803b1c92131424f882500f61d2c3b14349846a01941a446079d8a1d040f680b51d5211241ee860925764c8432e860d1d1e16b474486070cba163c38b87151086094416f830517cd18362718605062e1c5438986d103ae164433e8dab0d72195c3068e890ef316ec29b460d9aae281c21884750992207439e8771106e03042d880ed01d6170c72992191ba5182676287410cba07b495d9321016a3aa41ee86090c1a1de416f858f10851d5e3ab888d0e51210e38a87130cfa36ac35c86550c9e36b46cf85f12526205e8f588408ef308d4032865d06930c5c16587b30f6a1ce439e87c70f564af41d083f7080219f41a4474d8d8a4b24420460d816a3b1430786090c1a1d0432e84e303da4aec9908ea90e2a1c4c0eb85910cfa36ac35c86550c9e195c6d68d9f1aae1de4075874d17ce3b5c6ec474d8da20b7c2f888430e9a205c2518bd9889614da3bcc23525fe0b7c8fe474183da4aec99080b51d8a3aa418b84491cfe38ec032860f1d3a10fc2d68bd91d3e3a8c27181d70b2203043b787710ee61ce439e87410f8e20743d6877905120e841fb84010cfa0d3a3bcc60f1d3a10fc74f84e3248102d60f692bb1d8a3aa418b8449016a10fc2d68779096239fc7518e3b1d3e13a404b8bd900ca07b42d68ea303ae4a9c06092b90ee6) (q (ReplayFast.packedGroup 6 0xb0e0b480e9001607249fb82c31c7a4b7c71b93ed1cf238ea96fc16901d2002c0e480db01b2018411892d1266a0c8441d8e4f0f624f52161c1c927ee0b0c0b480e900c24f943c088870eb24b7c6fa803500ed4fde0b480e906264b4296fc06102d207249f2878710be1ebc3c088870eb203a406d80d925be4b4403b8321000600e499993d5851a4e5e302869ca67306d405253339d4e4fb473e52df82d207240748e7986324b42161c06102d2072416193e50f02221c3ac878710be1ebc0b480e90392036c06c806125a201dc18983190642000c01c9405051a5004302869d1d4d0b0e0b480e90016072406c92d106260c6471e94011c75002e06c80cd03d6002c1618e791d1d0b0e06d80d927e250a496f8e7505854b7e04a8091012e37cc709c4d11d3d0b0e9f882c327aa077c0f481c900c2384c74c8e5501d205a499980c10ee64b7c43b800126714cce9f880db01b20c8c18a8ea724de3a5296fd3d503be4fc472a816901d24b7a709d3d503be384c0b48e589c27384c16193d503d2072403093f700024e5c0a2831b26654fde70982c327aa0724066806127ed384e0ef807101d24bcc0718e131cad4c560309314a8570c6c1888eaaa5bf018496f4e09a7323822709c193035a077c06d80d901d237b42688e131cc150a60f58ec0858707ac1618ec0a843036c06c84df09c63b8c77c94138c561a729fcc65d1dd50b0e00580d9019a0b0c73cce79282639fa73cc00b1cf21ce49ea81df1ca605a40f48e8527f20724030809506364c5273cc03727323832161c0db01b20b0c73ac4e909ca4ab434e862b1c0a3b92161d3d503be07a40308e751016221c3ac82c3007239e4a108e5a9cf30b0c01c8e751016221c3ac93f127aa077c0308e791caa50860749378a6f70c8c7534e799cea203c43b877303be072404a94289c271974a1042c39cea203c43b877327e2077c0f481c91d2e0b0c04a94291ce50b0e0f493d527e23a5c73a881110be1e1c40788770ee6202c44387590742064c0d681df03d64aec0e480db01b2034c038823d053e0a841528e791d7a025c32e8ec50d3218ac34f94291cb6384c75580e905864deaa14c0610636396407480c0a847100c1a74e7981b60334265802d035d39d69ea9423285239d41528ec29ceb036c066806100e239e421f84cb1cee10a421c854d1cea11f2a14d3d500c207a41d09423260a4fc4a148e96a60b036c06c80d3019a3b2c21f84cb1d9200bc214854d260a0a7aa14c09527aa077c0e4831b262e3962a11d3f1032606b4a1194278cba3a5aa11c3a127aa0184a1194270c0a4d0c762862b1d75509e06d80d901a60a7c34e823d1cf9508e04b93f127aa077c0f481c901b60364a13869d012e4fc40308605268618ac7648e5f28463a72a13ced31cd23a9ca11c31b262d506e24d847ea7ab4aec71153959c62381606d80d90c3e1a72005c1df03d607a495d81c901b20184702800b1c32389471780e9063e505c9ca941b01821dcc43b87ad01b2033495e82890176387a9cad2bb03d2002c712831f03be38640748e050da61b1c14083c700c21c5c38984231c42100c4ab93c68017077c038800b272a03a49798e56a72b38140ef92bb03920334a11831f25a24f540b493951c11505606c80cd257a0a2405d8e54a5a3018499a883b0f620a24006800325a1002e70281df03d6072406c80cd00c2508c18f9415001639940b4933510761ec495e828901763a8a99ac0610ec21e2499a5415a8460c7c70281df0392036403080e901c637b49cc94011c1239540b28105257a4b4c0a2400ba8460c7c70281c901b60364030941510be1dd43d78289051e002c30280c10d3a509627492aca82b508c702941528492bfe57f828ea84b077c06d80d90e46508673494210d31508e70281e903be07240668061272e396c074816927ef01dc3ac88870f024fdaa10ce670d5239a2a0fc3e118b55076730843f1cbd50563c394148fe7217c3f9541583920334030816927ef4fdc0a24e05a82a077c0f492bb00c21c5c3898e191c4a03a418f8e050846504420193c707da25ea9e3d2bb03be38640f48e25080607ac717941703920364060876f110e1f1c1a7869f278d4b7e96f876e9c0b4aec0f58e2f282e07a4712831f03be386407481c900c20364a0d80c10ede221c3ac93991c0a00dc0b78076a83702540488e1f283350046f4541789c21394715843f1c5150560ef81e901b2033403083a5272e396c074816900ee1d64443876f0f02384c18c8e9928270b6c01581ae9c2707a40ef8e5b02d203a40f58ecf03920184a098e13020a051c2a68ec9087e3b2c04b84e10181504e0669394a8233aac1d28e20a81f0ca49d1540d8216074c04a83c9074a068c9f2940ba65e1e52a04d23d19894bae00980c125d61ceaa03c83b0f7550167378e95013a4bbaa01d4031c9d4fb611f93eca8070f24753480790ee201a40ac7f51029500604c82f105ad4ffe26e87471d260cac9fec6a90d314dbe9b780c0a7f71dc406053f981d24e6c7294e079c0e051404d93f7820606ba9fac1c925c24a329f9ce9507923aaa9f8c09d06594fbe9e6840c9bef06d49e78df6a7db027417682d8a7ab05949ea53eba68a083a716ce631c594e3e36786c7271d4fa603080e3014a01e49f3ced70ed14f960858144a7c70f2416453e186520fea9efc0950591) (ReplayFast.packedGroup 6 0x72406d80d901a6033403082db280200bc1178deb012200d406088030ede181430788871c8a0ea63ac83a8a5bf0b0c0f081ed25be1c8c72d52df89d239e40e48061012603043bb876f110e1d9416181ed0e46024c06c80cd1d320b5ca0082dd25be37e2713c7231d311dde2748e790392018404980c10ee621dc3d6880f0ee2222440e87930ede221c3b282c303c207b406d80cd0eee10fc265842908721344713941727fa37ec0da9374a82f024c7438df1007606d405353fd80c24ce6307934c9c4f01847298e5f1cba183ca0d4777812613a40e487770e463b2c2c8865d1c4d1dde3bb8e5aa58319746744e79858607840f683a30016036407480eb01c638d472d8e651cd2395c6f6940109a239543bbce61079219742c88ce885870e8c0f9800b0392036406680611c2e387471780930586505c3bb8e1f05b600bc73c8e3306424b0440180eb01c6506471052c181b6034c36386d10c0a183c7148567092939e60f9800b1c2e0e8c71780cd01b603643bb8e1f1c3a0b5ca0b82c301260724030869d0d321814726880306260d747104803a5820a2a3bbc1f3074638bca0b8e1d0586002c70b80930392036c06c80610632200c719869d0d32181414587b110761ddc0608e4d81d61ab4710480383e6387418c83a31c5e505c0058e170126072406c8061100638ac2c8865d0e4638941a48e1901d203043b888890f262074713c4c9001e06dc0d2480381b60334030843f099638a421484390c1e389c01d849b08fe202c443880308a5383606d80d927f90e8e0f981ef1c450b0e06c80cd045e08d416d8e1e83e71b4c363813d05863a0c1d18e7907ba0e941e38e4d26720f7409e800b03e63b0408583a5063e036c06c80cd00c238341e49431051e0a24302822f0d3a0b6ca1ac7231d4d50c60e487b110761e240a685a50b521dac10e8c98a73f138c273941ca6730e9499c8e4d863e002c06d80d9019a3afc9cf87a9110e1f1c3918e4f0d321a7c7268e3d01d60d3a726c0db01b21a6400586a91c9938367068c5a9cf339e475c542d8cba3a62a02c32100c203ac060876f0ee6221c43b87c70f5a0d3c145869f0cee181496452db8626036c06c869d0d32181434f828b247e0d3a73cc0d9027a0b0c1a48e5890270b6c72a44358cea001a1d1c2c3027a002c06c8e79080a0e8c72083491c6910160f281f11cb50e8e06c813d058639e4a1684011d06036c06692db286a0e8c1898319064250c4a0843a9891e125c03d43a3a86a0ea41d193b5021604f4030843505161ec441d8813280a3b2c2708404a80b036c066843f09963b24214854d09ca120a21ac0db01b2034c36386d10c0a1a74769860f1da23b2425685670925101604981c900c21ddc3a280c101d6501420280130ff210cc21a8871911621c43625435a76a0724030943505121ec441d878927ca05b4766543581b60364066831306320c8475594319d323b4ca1882d6a5b73a0c161813d01b603641a483f707424b6c18983190642395c72a8e69257e50c61ae8698a5b7018409e81c900e24b6aa16cecf0692399273cce83058604f400586d30d8e0f741e3923d1cf23afc99c83a5063e072406d80d900c250b441d87b1051e1814343869d1df150b6030878927ca05b47785339874a0c7c09e81c900c201c40f292db9c5a4f943c3885f0f5e505275fce4b03ca38d273cc3a5283e0f84706c59d027a1b1c36885a90ace31626fbc3e7283d1dae63683ed19790b0e73c8e0d1d061c4c16183a107ee1c5c0fa842703e205a4074800b0392018471f8ec102161dac73893350eb2221c3c081470a8e3afa3b5c00b1c7e024c0b480e9039201849f68df71d2e083c96d83190f46030442f84e109ca1dac9ba8ebca66b018499c4e0d9cf205a4074800b0392018499a8e0d27ee50b47208eab02164f949ec8781036a221ca148df90eb201e49e780391ce550b60e493351c1a05a4074831f25a1383699a81f5027a002c0f98e7902d203a40e480d900c238e4742810b27ca50b49ec87851be206cc43b8e0d0fe24abca188e7f063650ce1e483eea66b4cd4741543185ba0184a0082f51d0239ac18a8039068e01dca17ced70f9550b60058e39012639e40b480e9039203640668061036a083c9ea87a30792217c73f876b05ae0b7401a80a4a7ab042c04993d503454cd61d28eb89cf3100473c83a107ee4cd41d293b52852002c720810b012607d409e81f302d203a40e480db019a0184a0280790eb2221c39b87810026051c2148541099616dc76585c32859501601a803b280a37e2a16c00b1c82024c07481c900c201e43ac875d110e21dc39b87a100260844216942d1d8d4ed606c80cd045e08d49da5429892e50a4763849f1d9950a60058e410216024c0b480e903920184a1481470f02221c3b2942d09ae4dac6fc542d836a135c6fc542981b6034c2a08ecd0a923b2421b848ca80b135c76353ff80c201fa9eac7950f2621dc44487850f3e051c10885410b8616da99ac4011cf20e841fb83e71d0939e60b480e9027a002c0e48061058638e404993e50f021e1c443885f0eb21dd473c80c1266a39ac99cc03900ed4cd607480c7019a018403b8033006a37c49e780b11d020bd494e52df806a4ce273cc0db01b21b4c36786c70e8e1ce47498e8f0d3a07c41e38e85283e100c91e84bf1d023a2c9ff843f0c69)))) (q (q (ReplayFast.packedGroup 6 0x203c32e87769cbb138c739468383ca3b143918ec0847707cc9f884491c1a0b0c00593210392036c06680610d0608ec7278e69280607840f28e331df2042c95680c10ee21dcc44488770f26203c0d485911dde10fc2658ee7085210e42a6847d09363b7211dc061001607cc161844927e238343419321039208ec964865d1ce603043b98877101e1dde73980db019a018439186870eee0794730843f0996397c214843908fe126c72e477781b603340308eeb087e132c771842908721dda739d39f09d239ca96dc597034508ee99081ad04764b2672a81e50e431c8c751423b83920f2439087231bde08ec3da88890ee203049cf8e7389ce079499e4d03887e3baa11dc7130e2a0b3c166823b04660d0468086b90caa193c68191fd19ed37be2c78ce88d074fc499081c9080b101472d8e411da63a6476781e127fa3894060810b0ee2222440e934903924ff4060877310ee203c7659305087e0e84764854d01690b0e0f980db01b20b0c34c84491ce60b0c0f980db01b21a6422487130e2e07d42118def25924fc4706800b26420724030871525b61a0c7278ea728060ea465e8cc506124ae425f84d11ddd1a0e00581f327e24c840e480610d054b6e00581f327e24c840e480611da61a0e34192b8a5933ae41a080db01b21a640f993f100164b6c66293a528060a6c96452db81b6036434c86791d8937be389871703ea07cc06d80d905861a64224842327e2002c6f78e731a4e331c69f82c51d4e38ec74c8723034206741f68ea303de387c75ac16927b139ce2018eb89bdf07cc9f880db01b20b0c34c84491c1a1c4c38b81f50846002c0e480610e2a39cc2018def1c8202840da8309160539ce990834d198e34fc34694031da537be2018ed31bde138c27393a89bdf002c0f993f126420724030873c858707d40f993f10e2e1c4c38a82c31d6a112435c84231c1a37bc15283049c8705a49f24e0ba6963b9c26f8eee9bdf390c34f800b03e64fc499081c900c2382c96d8def03de00d473982e1266e39047129429036a4fa299bc40307524eec1a6868d1c9d39ce00581ef03e64fc40e480611c763a6470f81b50806042c9ea83ed27b1382e030803900ee1d7443b87cb0696508c16f8e989bdf07cc9f8800b0392031c03092db03de4cdc70d8e731c6e37bc7058e6d07924f5299bc2a503e54b6e1528e7aa56b1dbc0604e439c8607bc7604eb583e638147614e7589a23b2a721c1691c450ea620183c917790b0e0f980db01b239d434f800b03e64fc499081c900c21c4c38a82c308921ae470693f1054a0ea2161c00b03e64fc499081c900c20b0c70680c10ede221c3e394231d713836a1583151d310ea6060873d0ede221c3e394231d320b7c73943a3a56a0302161c1f303da07d49f887170e26109c1fb83a105860c4474b42c3801607cc9f8932103920184060877310ee1e149ca816927ca38fa0f9c00b0392036c06c806107460b0c0f681e107521a6434f8e4303e638e47298e851d1e1ce404980e901821dbc44387c71c1a508c7404e0d83e60ea47068e9083e703641d482c303c20e8c066806103e63ad473280e9276a3acc20192db045e08d416d8ea29d6b390c06d80d907521a7430282c303c2002c0e480cd00c23ad471a80e9266e4f0416d802f045e132c40180971c8d4f069908e3b046a200a99bc4e109ca4cda75ace4301b603641d4869d0c0a1a6416181e1039201840498eb510264f0440184e109ca50729e0c0eb0d5a395a409c0d9019a08bc11a88129d6b03a404981f31c86036c06c83a90d321a7c0e48061276a3ad49e094058182100c95ad2b5069d3ad606d80d90d3a033427084e51d6a100c96d822f046a0b6c9bb4eb59d6a187475753c181b603641d48699276a1a9c75a53b581b6036493741f39c86036c06c83a90d3a181416181e103da0e8c0f981c900c24f0472d93b51d9e024c074880327fb13842728ecb1cf310fc7644e4381b603641d48699058607b40668e79063e0c4c18c8e991c863aaa73cc0db01b20ea434c82c303da0334742831b062a39fc7408e4386ba0b5a1d4c2c303da0ea4303c60706420c8c74246079d260c7c76943a99cf20b0c0f081ed0746002c0e480d9019a01841d48e931c9e39a47698ef9255a024c060876f110e1d643038ea705b608fc73e933502ea3bd2303c00b1c9e024c0e48061255a03043b888890f6a1e4c06383c9046a0b2416e92b10346069c00085911dde4dc496343a99cf20b0c0f683a30016181c7478ecf1c960ea475183c91c86138c273933da67a3baa721c3a91d4608d40058e4b0126072406d80cd00c203043b88773111221dc3da880f059e1974775843f09963b8c21484390c1e1ddea0d8eda8753002c72580930392036c06c80d3019a018416d802f045e08fc2658e7b1dd600e4271880301821814307876f1dc6221c1d446079cf20b0c0f686070eee390c9fe87231d094ff69fe81ed0e464ed29fec4e90392018404980c10ede221c3e381ed10061c8c06c80cd1d323aac16b82dd0cfa0d2a96fc5911d61390e16181ed00161c8c72047778e261c5c16181ed03c2181c21184e90016072404a87771c72390471a8e3d046a100ca02460789d239e400581c901b6033403092df035a38e49fe93211c7649a4060865d087e132c3b986071c8a10a421c88771c86203ca0d53fd8016) (q (ReplayFast.packedGroup 6 0x38cc904923d02160e947348c63033a3ad29accea7013a0cb474983dd0c0e0754049800b00c203043b78773110e21dc3ac880f26b23b9c2d684f91c66514e2e0810b074a150405a535988624d64a28c49d1de94d6604e800b00c211f403d8541006a00e42e08e031cfa03749ac53338ee621dc3d6876f110e1d64753809d065a3a4c1ee860700160184999832504624cd416d828902c2008401583a1074a055c719534f89fa4d3c9f88335289f1a7430f8ea4a69f002c27e81d528864e5c9a794490b5a512c73f8ea11c3e05b4a26c3a525a15126a2281f31d39511623684df28894e5e18a831f1d014d3e005944309fa0754049806101821dcc43b880f0f5a5124a268e9d269e0cc49cb544d89fa17042a081d5012616b4a258e7f27e6387aa25c3311c254d3e0308e891d3a0274198934ea893002c27e85c10a820184a238431090611f4302849d0d3a0cc4750544788da51160f98e9ea88713f4a20c32b24dd4fce08583a501693b6e2c58ec093233b6c04981d50792264276dc0e327e5264677c831d087e3b8c273806101821dbc443876513223acc26894351bfd264621f8edb1df23b8c273831d00c203043b788870eb21dcc43b880f0f5a26441548ef693233be418e8ee309ce002c03086cf0d8e3a3c31c82350c1e0a444c8847f09020e841d280050a8238bc03c943f82c2057276dc43f1dc6126c2668edaa87b1ad477b543b9d1e3be436786c71dc618e4a1cc60f19f950061929400a86f0b3c00681a2a86b0b84a0c543187420ffa724c09f09d6040472484caa85319e433e9355283b06745c9468380c23b9c3418edca83300d405453f99dae1eda776c09f09ee132c0118eed0d314fa61a7923f25794f5607580e31be94e4600584f10d321ab4709939127aa037c036806f270d4f5675887170e2a4f52709c09d05b6008470953d5813237f418482e112314e467588e9f07ba1c5c389871501fe03d4730842324d337f41848ef185c20ea2776c09f1c69384e38b8715013a0b5c16d80df047e384a769c09f09961454724c02301bd38f627886cf0d8e0cdc9c483ff0d3a0ed431a4e358a2a037a709c0f506192a6604e833105b600bc27b84ca8477181440141f389e21b3c363809d065a0cc49c2400b81b2036c005823b01d6038c0f98e3d1bd613449378e3483e708ec07180eb03e6036c06c93d503c607947098609153239349348e491d9e3bac77c83c9258139269348a990476038c709860927aa078c7248ce91da61c8c7764ed39532392406c80db03e608ec0758e131c9a4f540f08e331de233642a38ef49c9349a406c80db03e608ec0758e131c9a2a64071860927aa07940f181e10d8e1b441e48e251da63b2c32e85671c923b32934c0d901b607cc11d80eb1c2639349ea81e503c64fc4a0b4ef1a7aa07940f086c70da2159a726c69928261ab47574a998476038c06d8e130c124f540f281e301d603649568e4d269639ec70993d503ca036406d81f3047603ac0718e4d26964fc493481e3255a0f240f093e90da61b1c2c8865d1de205b454c821927223312726d2df0d31384e9ea81e503c6078411d80e303e64fc436386d108da15b47268e13282e50641e48ce919b2506c32e93f92795506e77c854d1c65506636886c708da15b47678e251da637e42a684d11dda35eaa0bce991ceb50d47514e139c9a4f540f281e30476038c0758e7527f24f2c2c88e131d654fe6963872327e713446ff53cb9dde39ee3918eea9c2707cc9f8823b01c64f540f28e1303c639d41e481e127d2042c72680b900164c8421885911df219749e582a11cf539d67678df90b2239d29f4d37b09a237a2709cea31be616447094e4d8da24f540f286c703c211b42b681e3047603ac0f993f101b6036434c8e4d27d21ab49f98eb30a9a33629f4c23b01d6036c06c869927aa079407192df8d5a37d475984d125bd4f5611d80e91cb14f2e030803904664f2c16753c19c663b4c08583c903514eee72f8e0b036a18229dace251c560b0c26453a9a7e23a5a9d2c43f1d96131e32e84c6a72b1c8c9fc52b19cd23b4c95883c905ba06a400682c8a6f738bc2c88e2aa6973be42c892aaa69338cc2718e2aa66f4cdc18d831d1d92504c7695337a7e23a6474e94131bdd4c1643b873ea5934ddc2718ea69dcb37bc77252ad9d923b3c21f85911d9549a69bb85911d453bb632e8eca9dcb3a6418e8ed29d8703043b788870eb201ea739c06102d2051a11dc1f30476399e1548ec28eef01843bb4e5d8346165c0d44e3583e64fc40058e31835a49a47274e059bfa380c2c884c98cba13226f7c31b26f51dde060876f110e1d6403086838076126c03d462b836a2cda202c65d1bdd0b0e18d83c9001e00440d484c1059d08ee754800b03e64fc499081c901b60364066806104761a7434c8e050c0a18ac34f8405062a0b0c0f081e50d0603043b98877101e1ddc77b8e312686153477684830852132a3bbc00b03e64fc4990831503920184060877111121e4c7228ee31d3a38a41e4810b03521cf42c882e10c123b7a341cee509ca3bda161c23b03e638141618e66880b08ec0f98e050586399c11d81f31c0a078c768423b8586002c0f993f12642072403084491c1a101411d81f327e2112470682c300164c840e480610e2e1c4c7628e5d01821a0c3b98e351caa108c43b83c9198a) (ReplayFast.packedGroup 6 0xed42b4419788da50fc27a8edb0126002c03087671d8a139ca348e8d101e21dc3b980c10396065c9048e611cb60ca4724419788da50fc3b38ec509ce024c005946900c23b6c746880f10ee1dcc0608197033e072c40588870eca12f4774936b1d593a36273846d001617042a080611d1a10a421884cb0c1a4cb424044cb813e132aa34c30f063a0c843038e7f013a0404a33d2a901bd3a36273800b0b821504030847d090612743078e8ca6ab1a7c33e8cfea67f33fc33e8d0099ff4d5467f4def862e0c8474044f59db6002c36986c707ba13d407080e901d6038c75a8ead079248f404c933f09de4b1c30492091cc2397c729806f0b5a37bc1e38e191cd251761d293758cba318a99fcedb09ea03a4071923d013203ac75a8ead07920384005943f258e134477452c780da0c9c06f523da41237b2774c46d0d9e1b1c3b38639241239847348e530cba50e275ad2091cad3ab69048e55280237b24cacea72802380a3b3c6cf0d8e3ad227acedb00161d9c1e48995097a10fc27a85bd1dd23ab491e92db267e519434692aaa47b027c76d84f5099610fc00585bd00460b0438b8715247a37bc757860901420b8490483091cbe06d4578523d887e12f436786c7255618e49048511277650a45a24ead9dd23b6c00589950ece0f24273923d0c560cd4776462b813e13d426584390046002c2de83c905820f7438b87130e2a37bc26892090a22142c18484230c563b6466b8bbf068232e2315cead1bea395c24d862aa47b027c76d84f5099610e400585bd1dba4b1c24d92090a1618ac7344ee99db6002c4ca84f50b82150404f84cb087210a421f876706360754049806101821dbc3b9888710ee1d9440787851dd23b5401d923d28c24b6c757860905c202a296dc3271c9148f64ca809f1db613d42658439087e002c21485c10a821d9c18d809303aa0184060876f110e1dcc43b880f1dd23b5401d877111121cec3b282350026066c9ba4ee980c211f476cc49d09363b624cac7670792075476d80930016018496d84dd0b8216f42a085c300fe265476f806f0b5a38ac774810b02da051c3c08785110e21dc3ce8795034648f49048e61042a06d42018dfd1d6202641939458a8270cd4a09523d9c560c6ca268e8a932b3b6c3b392db00fe002c26e85bd0b860f2418d81d5012601c427184bf132a266491e933f1c16518c2d687810f0e48242888513110e217c7348e2d1a02037c3ce87b9064e085416683411d6d4cfe19a933ea47b26644ca800b09ba0f7436986c7247a37bc705945d1d2616b41d283c718c548f61ee800b0e2e1b4c363871328ca16b41e3923d198a4824211546587ba1c5c3898eaf2412397c21193918806331299fc5110d3137be36786c706561a6434e94591bdd01fe00584dd0b7a170c1e481d500c211b426f8e0b265a48249c88e611dd20cac0ba8eb1080601fc9a28214a5b71d9c18d81d51db6024c005806101821dcc43b878525b6163c76f85ad09f238ac2e0810b0a824cfc0a354638016516c2e0854100c25174085814702da3bd211dc0610475517677385ad1c654fce0ea809327e5516e27c84fd1dcd4b6e3b3831b0126075403080c10ee621dc407877111120f2476d800b0b1e50fc2e08541265a11f43c98093001e4b6aa1fc4ef1db54dce002807a9d6b0cac34c869d1bdf1aa431a476783aa3b6c0498eb5097a027c21f84f5099600bc21c8def1d0e2a6416d82d9064a0b749b992ab1d5e3b5401d86090ece516a9b9c43f09ce3b74963868300764f9c0544e87813e13d42658439001616f425e83dd0e2e1c4c9bb8e9b09ce126c75384d11dda48242858df30656395421181b51d2a100c5a44def801613d42e08541013e132c21c8429004600bc21f83dd00c237bc1968a9905b6181c19280c10ede1dcc44388770eb2203c3418e8728ba3a22743c06108fa120c24d860f1d0d37be00584f5013e132c21484bd00c24ddc9b9880f10ee1dcc060830f1dda37ba75ac1d51db6002c9a78eb5287e139c70584e3259201bc2d6809d065a4d249048747074a39849fb8eb1064a5162a1fceb50646075476d809300160184060877310ee203c3c2943f27e23a7ca318e9d0b5a13e470f85c1021615040a3816d1d41518e9f8843109de4dce00580610b8215049b9847ca8a74fc41548ea4a87f3ad4191809303aa0184060877310ee1e1476d800b28aa50fca30858f1dbe16b427c94531c55518600580611d1216b427c8e1d0b82042c2a0814702da3a32a2ec09d0ee621dc3d6876f110e1f1c3ac832300160184757945b05ba0b64015822f047e0a2473b83a1074a4cd4714816102ad516e19183470806482472f543f813a0c8c04981d500c203043b988770f5a203c3b788870eb2002c236945b1d161834145828f045e004400183a1074a0b6c24180771c5603542a0943ea8b7024c03080c10ee621dc407800b0862516ca2f80dd0b821504a2e847ca8bf02743b788870eb2018416d823f1cd600e403d945d893a3a32a2dc431013a0184060877310ee203c005860f090615042e080dd05b608bc401545989f2515e08080dea8ab0c8c04981d500c203043b98877101e002c74f8e7f28aa3a742d684f928a6387aa2ac00b00c210c430784830a824d6627785c09d6b3b6c9a783dd00161b4c3638ea71dde02741968e9326b2382c25f85ad078e))) (q (ReplayFast.packedGroup 6 0x1dc4444881d0f26065c75083c90eee06a43918edd001e13342618ebc9d431dc4444881d01760c9c9f881970126002c72487471d3d2f1e0608bc70ee139e65f28eca9cef0c9c9f8806d032e002c72f85c128c64b6c73b83c919d2262c32e94591dbd39de2a080611d3a157c70f8ea1021605b40a34e5f9dc63a8c77c843f07924b047754991832e024c77c8ea31322398c7754e439c52390c72f4e6388621322681cec9274a3b123a3c43109850d860ea81d71d9d02ee00586d30d8e02ec19483ff07861d1c1b083291d8a50942718e491c1616b4775474781760ca400592a9032e1d1c68181011c92510406f8e8b1d8a0274506865d1cfd340e05d81970e8e5104762832900164aa46818ebb087e040475e80df013a509c5064d038e8e02ec194800b2552065c36786c708da1d9c76286390c1e2814a2b474781764ba468184ef0e8d340e68184ed1d7537ee9748e589a0713c47628e83001602ec19483ff0742024c03083210c1e2bfe57f80c08e8f075c0e58e64898f0c6495e40bb832e002c05d8101098e1374a2093a706aa39e2263c0bb0202065c049800b00c2131c767936b09de072ca2085c10c0e0d542a080c11d921dcc2d688771c4a1e149b944c7817604040cb8093001601840eb87472882181c76280c10ee2222440e83551d9201bc21f8ecb17ca037c19284c697cb0274a168a0c86ab3b1474286cf0d8e11b43078639140228146d28ce701be19e41928da71d320d541628be48e8f02ec74281970d9e1b1c27684f11d9218e4762860f1b4a19e46d386b51da102ee0cb800b0da61b1c0ea80bb09ba340c2de94430b8637ec71e843f0b5a0f1c9a48df71cc61d1c1d2868d193d398e03894631dea48243c08e631cd2221c9c34e3d89ba002c2de81971c161334904850b1daa4eec770849f16b937ee26e800b0b7a065c0c9846d09ce382c72484cd0a160c9476c94031999340e1b094251df2139c2718d031da50d8626e9440817707540498061017613bca21860701821dcc43b880f0f0a0d847469461017613bc0ea809300c2002c0cb94430c0e03043b98877101e1e141b08e8d0ede221c3ce87590b7a170c2e0854100e21b4c36393f3241237ec2d683c71c3238b46fb82149bf7397c770817504224cd40da8e77279e37ea1b0c00b0b821504030946328a238f2161c35f05ad02ee05d94411db6075404980610176510430380c1032e0d84236843f05864cb41e4939519d14cb6037800b25631c8c751810126590b0e0ea809300c203043b88889103a1ed43c9819726660b0c95543618c0e065c00586cf0d8e18e476992b10c1e28046d28ce707921c8c33c8ea306c2369a958c77111121ed43c981d5032e024c9998101079208d40d381a905924ac408382dd1c2a06f49c58e02817713c430380bb09da3b4a05dc6cf0d8e11b431c8edb03aa024c03080c10ee621dc3d680dd01a2065ca35860f19ce0f241f687231d4602ec148546b83aa024c03080c10ee2222440e87b50f26065c99984eb1d7a0b0e16184c2a8d32034a1fc88910394cb604e832501bd0d861928360a6570184060876f110e1d6403d800310050d8604e82d706c2037a91ec0fd0449131e2638e989db73a3c3918e929da73b8c3918ee69d9b39fca008df09c7b11b423e8481085210c4265860d1ddd2f1e444881d098513d66fc94011d3110d60ea81970126003c21881a90792511a0cbc00b1db613d40cb80e101d203ac071936b1d6a48f4194809909de519a0cbcedb00161c5c38984351d9a065c1998bc707f5065e766843527e2065ca1f84f51d923aac21f94131c1a4e9c71e4ecd886a3b6c005943f00e20c9c9048ecd07fe0ed40808e2d031e4b1c453819d113d3b3619d943f032e10d41938e4d00164b6c27a93a7265510d67668ed3265a10d29c3c79d04294dce0858e72a65b3b4c0cb8edb001650fc2e086d30d8e4824194810107fe4aa41e180df0abe054404c8e5f1dc237ec0ba81b5113d3b4e7668675032e13d47648ed3087e4e9a766cedb287e3b14a208ecd253b3b1419b800b07f61c5c3898bc69d9b3b6c27a943f001617042de9441032e170c2a0809300e23a147648eab1d9a4dac21f85ad2896482494e8e6303963b2c7128e991c7a12fc08582351ce61e043c3888710be1e743dc8211033a0b3a995d3371c793b4e3038e3d832e3b6c005943f0b82150427a809300c23b242d68e251d9a042c0e9816d1bdf03049958146832f3b6c005943f0b82150427a809300c2065c6f78e3d1d8a11242738eab1d9a4dac18b849d039605d4060876f0ee6221c43b8759101e01e4002847c9c7b11b476d800b0b8213d436386d1066a1a7430f85691c7a3b426f7c197287e13d476d809300c23b4c76284e71d1a37bc40788770ee603040e5800726d53b4e236800b287e13d49c2937309be4e1c24e932d1d9a0cdc7698698a70f50fc2368197270a4dcc26f8edb001616f427a87170e2a4e1c19b83311d563b2c74c84d1241237e41848e5b0a1606d41708af4a70f11b49c353858d9e1b1c1879384a6e711b4a1f84f50d9e1b1c9b9849d1d9a0cdc9c2537388da3b6c005943f0b821504049806128d203043b78773110e21dc3ac880f26e611f2a34c4f51db6072c9c3833726d7482472d41979cce065a946c19303964a3472d8ee9876a0ffa405d3f10b821b1c3688e9907fe) (q (ReplayFast.packedGroup 6 0x2c00280bb09e24e247098ea4800b3b6c05d81970126002c0308435000a4fc470680c10ee222243c987b5103a07cc11d84c91a06383421a8093079233a44c581a9001a041c08582c905ba0b8416f860903f64ed4391865d1cbe16b476f44c9847607cc21a809300c23b6c05d800527e238340608771111220743b788870eca065c2648ec51cc63b2c26894351bf1132611d81f3086a024c0308edb017600149f88e0d01821dcc43b880f0ee2222440e87b50f26065c00583c919d2262c0d4800f001a041c16482dd05c20b7c26481fb0e461a1c4c884830a8217020fdce151c0639f402b81fa8993065c1e4898b0126032c27784eb1322381439180b11c2a015c73e423ba75200120f9c4350126018476d80bb000a4fc470680c10ee222243da8793066a07cc11d84f10d3a187c768423b866a01b40cb809300160f244c581a9001a0b2417084f10d3a037c30f80f51c0107ce19a93f109e2513a002c4351db6065c049806103e6181c060876f0ee21dcc443888910ee1d643e387930f6a20743d6823b000a1d1c7648e851d8a10fc765934d09921814216880b8b763b1a3a3c1970c0e10d404983c919d206a400682c905c218243a388251d251d1e21a8093032e0f240d480010206261c0058061257a4d3403b83a1145e05840ab93c0800b08ec21a809300c207cc30380c10ee2222440e8197000a3b24742843f1d961d1c2dd8ec7085a130a3a3c0c10ee2222440e86052482200a002c23b086a024c03081f30c0e03043b988770f0a001474994611cf1001611d8435012601840f9860701821dbc44387c71db6065c40587470c0a0014517c6870cfa3a84674400581260184060876f110e1d649558ee7000a16ec03d8edd093e3bd2405c23b03e6065c7539377097a51547704747813a03043b788870f8e2bfc40183a1045e37dc16c868385ba0d1a11dc435012601840f9860701821dcc43b87ad0ee222243da87930ede221c3ac8edb08da08ec34183c91d0a4ce476246838d8e1b3c31c8197012633a44c581a919ce003408386870592385434182dd05c201640fd8e0284771b1c0f986cf08da18e430384351db6065c049806104763a1474c8ec5013a183c6d28803045e19e416c82dd0e7908ee0f984350126018430380c10ee621dc407823b1d2639fc3a38e8d1cf11d1e06e945e8477065c0f986c70d9e11b431c84350126018430380c10ee621dc3d6876f110e1f1c76d880b013a08ec34f873d069e0b746fb82d9074208bc144423b8d8e1b3c2368639032e08ec0cb846d012601840608771111220743b788870eb21a0c26687471ddd202e2368ea726d2183c1f68ce68477183c7138da683e710d405d809309e207cca15880b1d0a08d411d86950d4e3b42405c09300c203043b888890f6a1e4c2788edb032e0f244c581a9001a0b2416e82e105be202c03080c10ee621dc3d6876f110e1f1c95e823b07ce4eca0f9c4f10176002c0f9944b1d3107ce21a81f309e23b6c05d83151c864ddc73f8a2f0d4e3a92517c09300c203043b88889103a13c40cb8695248208ea21ac1d503964dac1b041f383e602eca158edb032e024c03080c10ee222243c987b5086a3a141e4898b0352003416482dd05c20b7c405ca2f1be110d63b988770f5a1dbc44387c709e2018495e934d0742181434a869f0d4e0d3c6fb8ed083e711b476d81970126018427881f3270a3a640ea80c110161dc424d88891d361e4c40e84cd086a130ca234e13865e384a76dc0bb1d513b561e483a518b53a861f0834e800b024c03080c10ee2222440e8197000a130a73cc7231d1d39de30988711099390e005944a9c4f19e46d24dfd9d563adc3918eb29017024c03080c10ee621dc3d6877111121e4c3b788870f8e1d640cb8e7f1d324cac03d86050002000c34a81a905121a7c1ef834e8eef36ac3438da68177065c005833b017601b4193877709ba202c7268ec50202037c3468a0c90171374193846d1c925104705477781760c9c005877703aa4a34974920906c11dde05d832727e201b419d819700161ddc71392e907f60ffc20083a1076a202c7268ec51c86040472480df0132283432e88f11cc206d46fe4e438016395470f810102d2042c06f93d9013206d46f9480b812601844058ea1063a03043b988770f0a13b47214e278eee02ec19393f100da0cec0cb80930016018476a8e4d266e03043b988770f0a39e473b8edb1c4d39e676281011c9239e406f4e279c4e3a9a76ac4ef09e23a8476a8ee18e46397a76ac4ed1d913a8627884ed1dcd202e2768e9c8eef02ec19381970126002c236877707ba0ffc1d083b51dc251047628ed502163a8476085c11016150418e80b49dc31ddc05d800b064e0ffc1da83a1032e13c47628ed5276e3a8623686c70da216742b68ea09dab1ddc05d800b064e0ffc1da93f1032e024c0308e1f1c920c7471580c11cc650fc3b84ea18126042c2a68d7b0d1e02d23bbc0bb064e4fc40cb8093001601843bb94411dca03043b88889103a3b54049806101764fc4193877728823b94060806d032e002c7508edb8792262ca2b477781764fc404980610eee13c477280c11db613bc7674edb8ee2222440e84f101764fc427789908eef02ec19393f1032e024c005806109e23b940608771111220743bb8ed59d323b147248e631d951dde04980610182) (ReplayFast.packedGroup 6 0xefc2b1815e80ff4dbc05440338d9e1b1c019807f1c6207540e983611d963a1474c8ec51c4a16b432e86391d9208ec307819f19f901fe1aa8e4103b201fc0f98e1686ab07540e983611c4a07ce2d6874680674c840028355017e38c4390880b0f021b4c36383c703e60f240198e8b1c563bbc032823502160e9463187230d0e3bac14884f90b821ec42a0883b0f120532019c3c908da1b4c36383c703e61f1c07c80330b1e33a4005865d074a3a4a164c0a31cbe1c8c76240a38b224dec1d28e8e80670f244a8895318b6318c25f859100161974260810b1d263be4a2d82350b8215049f9814d0f0e217c3a187b900260b2401980a305ba02c4701480b800a1e0436380bf0d9e18e43908e310da60d541e383c910163a2c7158eef0c1a0e94630480b8e4202fc71886d30d8e0d541e3880a903b2c7c1f38b3490170f243e3880b0d8e1b3c31c8e83101b0e947148e33001650e2405cc630cba0acc77d47c7800a374c6e5945d1bcd132640584c88e4302fc71886d30d8e0d541e381f3000a375474c8e9f1cfe387c753806502160e94196872109f217042a0814d0f0e217c3d782ad1cda08c4144432d8d9e1b1c74e8639065a163c64e44c98da61b1c1e380051ba6372c6ed920d1da90d5674b80bf1c621f1c4068355103a48921aace97017e38c440683550b5a11b43e380f900d613247658e5b255a3b145f2865d01be1ea45bd81b51bf113262d6846d1c622094264840587921012412c3c90b5a11b407c806b1cd24d2c4c580df0f522cec0da8e02903b060c07c806b0da61b1c1df8157004a203e1ab80de86ab1b1c36786390f8e03e44078ecb1d0a3b2476283550c1e1974a0e8cfc901f1b1c367863901f201ac1e4880f1d163b7c777860f19fe264c1ac80de901f0f2436386cf0c720acc77d865d19fa4d1c748480b8792202c32e87232875202e77c82b31015203674b80bf0f8e13bc27682b3101a4f2c765480d901a3b3c77c83c90cba50ea406c59110161ce411d480b8e463bea3e3c0050d9e1b1c6e98ddb1bbe379c1e4865d19d248342d68639287237723d4c0f906a24db20f9c1f306360c6474241f383e63a623c0cddb05663b423bfc5911d811dae9c786968e97217c3bf474789fa1d9a39cc65d1d891a361e1940e8817100c107400b881638ca002c00b000a38fa315d42b1c1a3a5227ac7af25791326391933c8017002c970440b8cba387a1d1c5a51af10cb6753860f1cfd07ce18f8e7e8363059403b4197a5da1d6205fc4f1288102f604d9341036101fe0ec81dd1c5e4aec725400580160014070807f017a4f5404c8007066e13c4a3340bd80fe00140748dfa80ff001407580e900fe02fc75c800b032e00140f983271c9202f407083c919d2262c96384ef272a01fc96581f3817a002c0cb800501d6038c03f80e901c207cc6fc8ec501321344765865d141208ec27680df06a20d641ab8be71b56349420587ff100221b48f1423b9d0a3b1436786c70c723b243078da483f721b440087ff081907ce005800501c2065c05e83c91316261c03f81fb01be1b4c36381f283f733a436786c709da18e43a58ce6817b0014075807f01d202f405fceb51bf902f600280e309ea514c00280e31d9a03a4756807f132a002c0cb80bd017e3b4c03792b083e70d5c1df8434817f1b3c363846d0c1e18e450092b0817b065c03f86cf0d8e13b431c8ed30c1e369433c8723287a1dda03fc00501d6065c38b871309e25104755807f099102ee97a880c80ff002c2789441000a03ac0f98eab0792065c07093d50132261c06f83350659001605d807f000e01fc00284dd0176002c33a833707f60ffc34e869908020e8434f80bd1dda0a6c05f929d03f608ec39c8e8e847701849f441fb9d62138475940bd866e19d400581fb1dda3a7c270929d1d4501fe00280bb032e1c5c389823b00fe50941d180bd079233a43468ef92412108c734861f880632f205ec00500fe50949d38ec51d9e10fc2738e3c80ff08ec00284dd001601fc0369413066a3bb405e8ec909be3b2a05ec4dd0d32002c0cb83c9131638d203fc23b000a02f405f84dd00160184038807f0c3e4ff47428ecf1d9217049b592090abe15047128e2d021639cc3c08787110e217c3ac87af00ee4d3401d86051015187e0cb80bb0c131c5c389832d0993107c21a432d8da61b1c1df407f865a08ec00284dd032e002c26f84e500fe3b3c76585bd26d61344266850b1bf23b640da8b5c80ff001427284df0176065c1e484c90c5601fa264c2c10e2e1c5477584d1061237fc1708bc0865b001426e80bb00160cb419a8e4d1dda137c758432d81763aac11d8005032e002c38b86d30d8e1c4c1968eaf2652138475992090b5a108c1e384359bee1daa196c0050176137c2728eb10c563aca11dc0050176065c00587170da61b1c389823b284a0e8c76284e709c64b2404e832d267a482471e8423273e10fc2d683c71d96100c3b543a3a6763ada11dc0050176002c0fd8e9904764ddc25e84e1269e3a8a11dc4e5288a3a1c75141fb89ba512a0f9d44b1d29001605d8005000e0014005833707fe13c434e829b000a0cdc05d800b1db607cc18881fb09e21a6434f83fb080219d40498061253a3a3c0eb83a283f73b6c0f983110016001419b83ff07420fec2008061257a1ea444387c7069e1a7c278869883e7))))) (q (q (q (ReplayFast.packedGroup 6 0x10d425f84c10c124b8406c80c70146394c72883a5102650543d8883b0e8a38240828354814707649cb92bb0476028c9cc860d01da100c16192b88147209426480a30806281c95c40a39bea39bc74a82e301451ce600993c90f61183611d8e811c2239bca08823125aa13d2304d2bb1c32388470d81cf01da100c95c82dd05be4e8470f4607800a1c5c3898ddb1bae4e6c18a84230c0d002e9f88067136a38a43e3800a8c0f025c95d80051bae4bcc6e58dcf00c6076420193991b9204140b192e103d6378c27080c10ede1dcc44388770f3a1e1410a8145028e0e842cf843489eb04140b18144845b001411682a71bb110163048ea28753026c0f5872086ab010c009422d80664e6c116432d865a388a1a6c0051bb108b600287810066026c389822d01f20d349d0832505b60d74015929f01b607ac1d4808b0ba6147a1a6c033045a02fc30380f9080a0d340b08ebd2576064c0d6800b065a0d547414405832606b4088929f03d639d49988ec487531b443b3853686ab076495d823b25c2381c0f5878710be13d473a434d869a01a40c981ad25761b1c368808d095e15a475e850b0b6e1ce473a434d81364f12196c3a51d0508ee03180651c3908b60c981ad000a374c6ef8dcf00ca0c7c04b81cf017e379c271865d1baa4e849f6940105ba37446e380e5014700fc03f40339c7e3ae4051803327e21c5c38a823b065a08b415183051d7a48241e48ea91d8216445e082df1ce108b619683c90476028c01993f1000a08b499180051bae1c5c38a8dd1060a1832116c00504590cb69d480328477399c019419f83c2037a051ceb90e261c5c1aa842300664fc400280a31bbe398411d93f10e2e1c549c082a30609028e389871706aa108c01993f10e2a028c0cf80fb080a0d34151830526da4fc438a83a909b60cb414d85ba869b00cc1aa87130e2e108c051819f080a4fc431586d11c160d34354c4d70a6d18be0a78120869b0f240ea93f126421b3c36382ab054618bc354834d07531c5c38a83091d6e39a450383a8880b4fc41558ea4869b4d54202419f80660d5438987170846028c0ea93f10c564c8438a83350f8e13c434c869d0d3e067c1a683c905360a8c21a83050d5220349c08405880a209472b80e71bd9209607680e51be9203626f84bf28c91aa60338eba880b03043b788870eca101472b8e6f1bea06d401f82e301491016503873c869b3a5472a94491d3a03b40339404833f0cd427886990d3e1a7407d87c703aa1c4c38b842327e218ac990806d033e028404c80df053610d42c892df1cca3b8ca10840301da019c1a682c385ba4db2051d3f1000a375c05182c3066a13f434c86a71bc90d560198005104a00cc002880d06aa00cc15393f1000a379c2028dd486ab00cc193835509fa1a6435482a712a300146f24355806600141aa8825854e376a406c2a71bbd0d5601980bf054e0d52405d37d059d1f1e27d94128ef307bc2d64775813a47fa019c0331c7d1d9e027920480673ae40198ebc865b0f24196461f85ca039c95c460d85be2f02304c65d1df100ce019858f0c110a2e032828a8993027438b871525e20b5a161c0051bce37546e7865d07924e4211dce9f1d621c5c38a926883e71dd4060419f8e2e1c54184819f079207cc11d85911cca3bc46ff423b997a2f0420182e11bd907ce72b8df51d6606d42c88b3a833f3a546f98e551d4606d420185911699028e0028dd51bae373c90683c90c3d00ce01980cd01b207240518e411c8e38e404b8065063e02fc7188e4f27da500416b84e31c6e37ac16e803f00fe03943918ebe814707cc75e80bf0c0e028c01980d9019a1b3c363823b03ca067c9f6940105b600bc1618093000a374c6f38dcf1ba2371c03284e3007e03949b8419f8da61b1c3e383c7017e028c36786d1033e0acc3188778865b1974a0442c980ca503211dc6d30d8e1f1c1e380bf014611b401980d9019a1b3c11d82db005e0d54161c2b30c62481a11dce7507920b246318c5b0cba4d2a051c0a303e700143c040a38d8e00cc06d87670d9e18e406c80cd0da6028c7458eef0c1a0b0c06d87671dde07bc73d40a38066036c3b386070d8e1b3c31c8e0b26a2024c0e480d9019a1b4c3e383c701460794762823b05824fb4a0082d705b60b74117832d09923a2470e8e531d9a39ac218810b036a00fc072801303e60292264c3a51c5238646f4860f01ca200a196c005065a374c1598e90865b132419682b3268d13266308c9d033a2cb2196c0051bba371c6e7860f036a2cb211dc6c70d9e18e40cf823b05660cb474840a38da61b1c3e383c70066036c3b380d9019a13241aa94170566028c16b47c78d8e00cc38b86d30e2607840f783bf08421dfc21a42c3878e38ac1d28c6119660f241f086791d3e31cc1618cb4865b0e9440683c91c3d08ee19683c926e9067e0028dd507921f1a019ce3f000a1e04019809d064a0b6c010819f020213b406f419f8066027419282db00421c8405f93cb0066027419282db00420b5c05f880b0d8e0acc0cf86d3078e028e41280a30475209636386cf0c723a4436886c70ada163c64e8c8b268e506c773480b8e420d520cfc033013a0c9416d8021033e1c86080836189de037a0cfc033013a0c940cf82da86ab00146f387231bc508ee1ad843483e74c143b4419f8056008436986c70da2) (ReplayFast.packedGroup 6 0x1ac0ea83c9059e1edc3da887711121d743d687710f921a0c2d3810f02ae056c0f7855b01d603049a686050d52100c87384e521c216ec87290dd0076127c03d46a9862a0d1c16e92ae8ab707bc0ea83151e6a3dec07680c109ca3dcc2ad86a88d070c5404a823507920b3c3da88890ee21edc43b87ad0eba1cfc0ea8065020e10d40d98f3501d600dc060934d002601ec26e8605085211c424b848f21c1169e18a8095046a0f2416787b511121f243b887b710ee1eb40ea806500d63c4480180eb080603049a6942309ba181434f867f20521a6c06480d90d06055a260c095062a01ac7a4908f217e03ac0ea83c908062644805810f02ae031c0f791370b4e22243da84c08b4f01843b8879f0182169c10a8175226926460b781b30c1a083a4c3c095062a1a340d8911f046a1ec40b0817f104a21dc3db82cf12a70f2485048258eba3d7480a881381d620da3d8c1e100d6055c00c87b0901b136490847f1846a019404a87b70f6a21dc444873f0eba1eb43b8801300f64d340608471092e181426e848f21651f1e1eb83048f6303c404c80b1044a16b411147998e6a48da341c0190792025418a8099059e1ed444480b10f921a0a346c68d22cd1e5e03581e10306055a346c1b1223e1a348a5479387b21e4633983048f0f1cb43b9c6f50e111a3618a8095046a1a343b987771f424214170878585961ed444487c90ed51dde11a83151f8a432c07382e1036a1dda3c0c103021e10d43bfc77f036a06cc7c3477f9f5206e48014777812a0f2416787bb10761db421a800101491dae18a876a8ee7428411a8095062a0f2416780ef26da0b743da88890f920c54865876b81da100c1a3468d846a025418a806b01ee07840c181570206043c346876b1f42039c17082cb0f6a22243e483470edf1004111476b846a0c5421a8fc5037240523a3c2e105be3eaa21ac09503aa0f2421a81a28d1b03dc912921926da1cd4315c3d7083d183604a87a30f3e217c44487b90f2650da304d3070f69181e9e982cc8b5b1cd42d5c3d723e906c60d891830b56426488b914120aa024c0ea83c90216019418f8235074a0b3c1aa87b70f6a1eec43b888910761e143f7879909920534a1981a302c2100410085a9218645ec07b81e5044516ae88f914b214208d404a831507920b3c3db88770f5a019418a8193257913260ea8065074a4f9225fc5cf243d06c60d89182880b16541084355812612fa0d8c355080a445c8888f49211e412c04a83c903aa042c0d88e5c8983025404c82cf059a08cc16e8bfb21e106c607580610792025418a87950f2e21dc42f875d0f720b3c166800305ba06c49bc90be836301849c581b1201510962d485ab016910161aa8193063e01942028f312132425c81880eb012a08d40ec93f7257a4b4484287ad02ca21dc7fb87b727160b741654405863e019404985ad03aa0c7c212914086ab0d542608405222e44447a4908f1f620c5404a83c901d60b8416687bb10761db4a0c4405874a101481844c186aa13041aa809303aa132488b91111e92412c7d883150792018417082cd0f6e21dc3c293e502da44d2264c1d50126019418f84c91ea6450482a8fbb079208d408580e3006a0b3c3db87b510ee222439f87850f5a1dc4009814d0522030421484770a82181426e9177092b01bc24a44c9863e019404984c90b5b0f2411a82cf0f6e21dc3d692bc89930c7c0ea8425884a413a1aad12922de42ac8a98f671fa20c4c049823501d600d417083550595130684790991f42425c032831f01220b8498d44bf835210d620e82ce884b3d3c07592d102da457a20ed3d70f2d1016049831f074a415478f904f1f2a03ac1e48235006a0b8416783558f7620ec3b680a8865b0c7c03281d528664af43d688770fe108ee0c9941f18d908b6212871b0839064e88f80bf874a417a051c00b0da61b1c05192bb0d19028e005832901460ffc06d83f70d9e1b1c0c980bf069a0d9415986991b5618c41168ec4817f064c0d6800b0652028c05f41939c7e002c051832907fe0d3406d83f70d9e1b1c11d836505661a640c9423b80160ca405fc3ff03e21dfa051c00b06521b4c36383c303da0fec051835b257d028e1a6800b06521b1c36983c303da0fec36780bf014606b419685ad0e8e18e4762836504764cfc0ce942917310cb60d6832903da0fec19486cf0d8e0d94159876b0c623b1477b859104771ddc116c67d1b4902fe07c86c70da60f0c9b6800b03da4c0a051c00b0d8e1b4c1e181ed25524ba419486cf014616b43a386391d8a38c432e8e7f1caa37cc74e81b50c1e23f439040a3814602fc71840a380160d3419486c70da60f0c0f683fb0d9e028c1b282b30ed6064e3188ec50cf21dda051c591017e1012019c8870f21002e75e800b273600ca005ceb9006608b41a6809703261b4c36392bb078206b43898717083e10d425f80a327e20a8c315800b0c563aa472c81d900c603b4201931d2571002e04b92bb1c32388430484030015028e01981930da61b1c95d83c1035a1c4c1168717083e10d425f8097013608ec196939701464b8406c81c906aa3aa42608e5925de03b420192b9018231543b982c510ee383c3c284f489834e640194355a576386471080ed278d0b0e04880e705ca00fc05240a38e261c5c21192bb04761b4c36383c70c0e025c0c981ad272e)) (q (ReplayFast.packedGroup 6 0x1c7a3a2c7450efa37260738fc48efb1d14865877d1eb9203640682289a0713b424a477d8182078c070877d1086061428582248efb372488f8dc7046a0c4416587b7265e214430280b700ca02543be8183202a417c87e919f020e010c0a385470a921cfc2a091a1232a10a427784948efb0124070876f811a12e415b4745a23e03043be90cb046a019418880950ede3c141708851059618143db9407265e4d9c3b6828907420c1c3548f1f03a6042c0a393c30a8211ec26e8f73092a10a421b874500823dba183cf050ef60c1c788476f83c6340c6e3818501ee08d43b78dd29a073f1417082350622340a6e9c095140e0cb41708faa9a070b2ca03876d202a3f146818307807a0292181c3070e3a0c0a3bed11f01821df46e990ca9bab04549414dd3846a02540f180f127160b741968401044606147ae4dd1862248c4165477d8efa3d726e7c33707f5373602980f106030c04058477d8efa372616f8dc89b9700ac08c839904fd372687e8dc78562468a6d3c4c725a620923bed11f046a0c4416587b70efa340c80a81072346369c15890fc9b4f010c0964d038376405267fc40107e931561888095068e0cb43e5800317f73b5c03b42cd839606cc01b82cc880b01dc3ac875f00661e8c20281a497cb08cc01c82cb27f201da57fc03f046628be05293d1059528263be812c940f025416f82330659280607f8224930f00fc11982cb280e1db44c3443b887a10ec36d49b580ee4b3c41249958fb61f3a4c9c72b0e2126463d387b6878b06e41e24987837a02924a9c75b0e82029a447c16910491fbe16793010fdd10960ac86fd077d0f1608384348183447c00580c1074210948b7909922820c6c1e48235059e1edc9b38288877b0ef436683c4884b10948a5488ba6a611fa212d11f0626002c06083a1046a131c3d59301059e254c8c141dd83ba1092444c1d725b90cb6188832c8c3f024430f407f812201fa401c0651005221e372930a90ff01bc915487780ce4c9a43ac1cd262d10d618d843490df02549f1486b862a508a430c31f27e5217e270934289eb073427a4859839a4fda429c0912831214618c9324909f0014906407b80c201ea03bc06100ed01f6030807c80f3018403c41a38126068a144c065051102a604880a88597025416541a5812606920d4c093035111fe033847e814b024405244c5812e131223ec06708f9120e03384828903019c24041a78126069a146c06505190a460328290851f0194147414d80c605320a3c063028d052603181488297018c0a5414580c60512261c0970985029e04880a68157024405542cf812a0b3a3c7c87f0f1d211643f884e905721fc41547df90fe1f7a41fc87f10891efe44587be8f37222c3cd473f90ee1cfa417c877105d1e9e43b87a68efb21dc3be4801910e4ad239bc8870e6d1ffe40087fe8fdb20043f647d990021f623e2c8010f8920f641f883c906720fc419481b907e206a425c86b10b1211e4358850903321ac40c483b90d6211a3a4c88f0e9120e644788529063223c42547f58fea20c2404c7f5101120d641d88608a53217c294482790be20e23d1c85f0f451cee444873a900b222440247a591121e92362c8750d891d2643786c48b3720d42cd4529904e14a2009c74900251d163a280128e871d0c009473f8e7e004a39dc73b00251cde39b8012859b03a403082cc906f0f240ea831b07dd131e03284c6904b042c03192fa8fe31bd438647c3813a493a169c09d05a51eee03792028f6b03fc90b429f80da0a7a16dc09d05b50b5604e82d485af027416b42d9813a0b62247c06f091d055e035815682bb01ac0ae415f80d6057a046c069011902c604c80b082b701ac0ad415980d6056208fc09b023d06be04d81ae892301bc248449380de124a246c06f0919028e25e80a28f671bcc92f47ad80da477a3c2c0051bc51dde0028de08ee300146ef475d800a3772346c0051bad1a0e0028dd28c0f00146e545a7800a373223bc337270503060609182865b1ecc16541b181da041c0b781b3006e169a092c66f0e3d03060d8868d065a459c18a80c1024a423c7d09097210a024417082350f0904960ea812500ca1ddc7a78fb5218203ac01a8403036a1a0c166d3eb00ed0496049831522223d2485f8fb1079203ac0da803505c2181a060c0c1212e3ed48888f4f0d52403c092817322bd04960dc80eb006e041c2d340c18d52078418a806b012a03047fb908f1e623e8401b8065046a03ac17082cb0f6e1ed43dd8877111220ec3ae87ad0f921db440992bd068e02940b0812507ca055c01687f08183025435481e1062a01ac0ea83c9059a08d416787b710ee03040ab81611049030618a8095079208d416787b511121dc43db88770f5a1d7439f806503aa00b408184350ef603ac060934d09ba18143e181b9006e004c03d8477092e123c7ef47c38c0a13747c38035002601ec23b8497091e40823bdcf1103723c12166c0951f62402c170810703720b3420e81a28d530784035817f25ad0cb68b3832d22951a0e0ba915e8b4f20dc2adc75b11121dec09644c185d21f541d3c86b0f850cb634681b1130e130488f90a1046a01940b08095062a07541e482cf0f6e1ed443b88890f5a1dc43cf87c9233e432c7ae80e908060854a11832d269a03042e483a70cfe13ca260c4c1214208d40328095062a) (q (ReplayFast.packedGroup 6 0x1aa4869860d836a029a2d0c319012a01943db93011dae4d9c9fd807727fe28cc26e803b006a125c23986051fb61df47ef44358156447c0d384352305101608380370366101221ac319046a025403283c9059e1edc98093cf1dae4d9c9fd933500ee4ffc51984dd0076125c239860522121df488543c58372029a17dc3c520290b2618c823505f641ac1e482cf0f6e3b5c99a8077208200d416442fb8632202c96883a523050b269e78f9484770b7417d8be52209069e88f80ab034e428411d80f91eb908ee7ae82c904750d4e98c92e485930b2418c860d036a432a164c413244a078c209831906a62bfc16485a086a706e41118185202908ee21a8353086a3f1411d81cb056643a211dc1ed06520c6411a806504750d4e7e280990a0a01a41948319012a01941a9876d206e1d143bd936103e64d9c3d18ddd098d1dee0f8907701b60ca4274926f20f11db604c850500d20ca418c809521961d1406d81f123422224274926f23491d1618c809500ca037c26e874508024b8a1a9c50506520c6411a809500ca0d4c11d82dd01b607c416588510f6e4c04302932f27f61db483b84e920f21ab42b5476d8216051c8d08547233d14160e581d3206d10d621a8fc503c6104c0c1822b00d20ca404c804901be14140464745863208d404a806526c24d9c6e44435a0be0b260f1841306520fd41d08da6847701a404a80992702037c16e84dd26fd069e88f8319046a02ac0d380f901e603f47988f671e6a3c1435b83c9036a1dec3a241a7a142447c11a80ab034e08ec164876d1ece10d43bdcdf900021d94053476d8632183657f82ad21f9168615690408593028418c8235036a1dfc79a90d300960f2416787b7265e1e9c26490370f020604156813b21760e1c01f82e304b908ee18c82350b4208ec7b383c9078a0b241678f111e3e1edc43086a88477460c18c8235079210d416781030f6e4d9c11d876d0f2d16860508319046a06e42d08f670ef60f2416787b70f724cbc3f984c91bf63c7c0f0817f044516868c18319046a0f2416787b70f724d9c3f9823b244a37ec80a423b8326131a0d3d11f063208d404a806501561ea411d86b71c0a3d9c7828f3507920b2404c860d059e3c7c10887b9260201ac2e1931127f6069c26e85a11ef607bc91c80df1ee60cac2738f7c9c0b381c055423b8f52447c18c823504763d9c1e4843505920b3c0838f1f0f723c440f0817f0fe637ec1114861a6ce1db211dc8610476447a3d4c0ab223e0c6411a809500ca1ea470286b71c0e3d9c78283c901320b3c3db9301265e4fec26484dd1e3e01ac06f81ef1ef613a49378f7c9c0f0acc8d14e058f52447c18c8235012a01944308f671e0a0f240ea8099059e1edc980932f27f6132426e8f1f033f01ac0cf4861a23e0c6411a809500ca02ac03488611fa20f240ea82cf0f6e4c0499793fb099213747ca81e10306229c06f4861863208d49c082dd05961edc997835b244a460c264905e901707540e9906a8f53447c055823b1eba1adc1958319046a025403287a91fa23f943bf83c900960b3c3db9301265e4fec26484e71f2a3f7c0c084af01191ade0ea81cb21a50d4e9c080b11e6a01440d98f10847702ac19580d9063208d404a806506a608a42e7823b1ece3df47bd83c903aa13a4405423b81560cac06c82290b9e48941de87a91fa23f947f18f95047613a42d4886086a70d4c7e293811eb91ac635b86b10e3d380e2eb85f29c03038c6ffc03500ed37f62e782289bf7100441b83a10d52064a6fcc3c9063600cc9b28df9001a0b3a6fcc3c903aa068a6fbc32903e21c826fac66b0e3d03060f880c0932308cc165899104bd37ae2959282815702ac8b3476f821e057a23bc1ed00d611da3b6c3a1098d0c1e05387410f3d02ae055914a836313f43b740c1866e488a055d0a1223e08d418980c105c20b2ca03876d01ce0c1c0da80aa818342847e28307223e03046f581b11eb937ce0ba919e9be34d1410841b181ea06c26f6c4f9091906c60d88051039603b43a38dec836306c480a4deb860e447c06081cb01da37ac6f6c235012a0c4c03282cb1ba22144980869f0c0a4fec26e867f0ede46926f5c2dd27012bfe1718afe945f03b40df803d145d254e4a980769bd30dbc1e54a2f85c228ba6f3c4ed09191ace96982908d5f1acc357871e9bcb032406383fa9bc71d644094de18ece14fa6efc80125c9377697e820e9bb704b43a5c74b0e850cb61d080b4860f0cb4183911f01d608d41888fc505c20b2ca03876d10a5376603b80351f89375e11a92f71b930a241d083f4865b0cb4865474583461074167432d860e03ac88f8235012a03040f180f10e8a05846e3938b05ba088c200832c9b8f40540b9919e98ab090413f49879dae01ea3bec437091d1d160f180eb0e8a37343be938b05ba3154200880d81e20014406477d8e8a014c078823506224054409875926ca0b2c3a3c2dd01611d1687e80eb06220b7c5f24307a23e03043a290cb1b9208d40328311012a1d1c78282e110a20b2c6e886050f6e4c04a03869f26ce1db4144830707421aa478f81d327f6137433f8f7d0edf0cdc34d47479b8e0c443a38fc5130e43f23a2d0cb0e8a3d7407880c103c602640b08069009202343b78dcd0ef91dbe078816100921dba6e9c42f0bdd1df628584d909fe08ac06f84172726) (ReplayFast.packedGroup 6 0x25a604c809b1d0124ce136830a8e8b0334012815f0e8a37b23aac6e50ea9238e80e81b91fa5235692e88928eab0eb4382875511091d1606680cf07fe048c46f813d0e8a23544b2893307aa3a344a048d592d21d1446f813d0b2e048c4ca88e307aa3a3446a4995813e026c1ef909d0b1e460a3a2c7450d52009406681570246237c09e8421126604dc4b4859711aa238c1ef899492d3165c46c49338d5225944b488f08e8b1aa43a2893312ca27f4478873512d339f44d449338d52237c06880cf12d224cc47a87350e62238c34c890707be462c33c890292670344067809b1cfa06744d687330e6a288c34c83ed126628724d6c0d1019e026c4d687310d3226fc1f690b10cf226e24b4c0d1019e026c46c8969033a1cd439889590d3225dc1f08973126719e48584745804a03340ab81370b86033446f80d11d1e24cc4a088d5033a16f41f685a30e893a3e09188df027a16544b28e8d87da265271ec0351c7a01e24cac6e506ea0e2c4ca83ac9317027404d90a3229a0f248c248df9316237a711c3d71c453a2e23085a09d133f1c0da90cc9317165c4c54e878dea21ca742c5a313153a0684e8fc10372404273ec0991cfa0f9c73fcfc1036a431a73ec09b07ce427273dd2cf028939e6389824d8496093436d4e7580ca08c439b4405886e1012241c4e30862183c2414e73821637ba738c6e70e4d39be0f180de9cdb13ec2494e6ba19245948c081e30652104c1fa4e69809a0232446c88d10f139962fa8e63a3f61c0a221c5310aba110c36d4e5780d6395a2f9c5d90be539863d886609cbf1a8c72ec7511101396e40691e69cb314ac2b44e5780de159272ac4370a6d068e0e9810b0345394e50487689ca300d40534e4da7ce0292725c66f0bf904b6022812c9c93027419780de9c8703ac03b455b893e156c03c4e418db214e271fc73b0eb538f63ad874110a537be0318dee9c6f016c0184e358bce1bec36d4e33885a10ac8bb460986220d1c30493de9c631bdc3864e2fa4b21fea716c2c50cf24562715c3ed253138a68f587249c4f175c2f84e258c2a20c44204e2386b6109a710c26d072d387e09b83989c3b1cbc38f4e1b8cf21c9a70cc5370daa17f270bc72b1be9385629b8e138d961c32708c72b0e3d383e3ec83889c1b117429f45938b52164a1e7c3e1079d382e37e856c9c131bf41e04e078e660d9435c4e058a5614ea6fec3d504ea0e7a6fdc7310e3d37e604581909be70db41f383ac9bdb14ac29c4ddd88ca14fa6ecc45f0a7d375e1ea871e9ba30dec1cd4a0387aa0e6247dc8fb1405372623286009b8f044494f48fb8b2e23ea6d3c7e724b24ef2331c6790cc52f9637e81510acd2bfe3998365084d28ce19783fa90c321841c548898bca178c01848618d7a1c1241bc097012a198a406d3cd08110b9e1a082e690171f1417447f388ca14da1e8c36f07a11fbe11f82d48f73025c04a87808f6321f442b47a986b6107a3cbc87d0e091e062ec866487a70dd41f683d28eff0cbc9d1477d812e138c400477b813203c406f476d81fe37f23a2d2e1215d11fe23f819700f5141601e806301ca132427a93190ec913260df80a487df126c24e917485f719cc26d411d823a4a7a164d21d248608a20eec1d9074a05120c9c19102ad03ce08881df253d02fe21b855f1bd902ce16f82331ba102ae8a580b3015602fc17d80e901c6432c00281611b8e03cc7e240bf81660bec05f8df3219502fe85080ab05f6447c05980bf0592141405580b3223e0bec05f82c907de07240f081e523060c6411a80950792064c8d081dd20bd0fbe07e816104450b2618c823508260b22167c5eb0db50b262649182817f0b3c0f092e7059e078407e800502c2460c1118235017e0b220eec10b03b90d5606c8222859f0d5482f40bf846a0c641e482cf0f721fcc0ea840107de0e843d880be86ab059480a41dd83ba0d52264c3c90fde37ea17fc44308821b6a079d38b05fe0bf49088419044d02ce059914a81730e9426492d3051102ce85080f305f6038c7e280f305f603a405580b30172432c20981e327160bf440640b9816603cc17d80e9223e02e4865823527160b7416587b726ce131c1d086a90d6f064c8c140b381e60bec05580b301d24ba486540b381e60bec05980b9223e405408380370d6e460a20cc41b08321c7a35bc23500ca0f2416787b71dae4d9c39f807d146610a424b84710c0a4654306c4ed091d168629585368a0b078c9f042fb85f602aa21ac7f3106d0bee7038f5c81e703cc8a541a78d921c2a0cac37b072d03ce88f80ab034e065485080f303960724194843505f63ea401a80770eb24bdca1884c685f710d407981c906520c6420982fa886b03cc974809903ae072c28290e700d637da202c4a9091d03ce07984051bb21d6c3a08fc5219600d4306440581e60ca418c841303c60bee6eb87591bb103ce974831905f61d6411a936505960b7486580f3080a4052079c0f3263d0f1603581ed01bd0bee99a93cf21f906560ca90a085930bec7e2423b83de055a0cac1a7223e0c6411a80ab0592075411d8fd1006a01dc3ac875b26ca1d041678195014d08ee0ea86b7063208d411d938b2036041c01b80770eb21d6c9b292cd059e065409642c98156447c0d382c9063208d421a85a1059e0f247e8803500ee1d643ad92f70e82131c1d083c52036)))) (q (q (ReplayFast.packedGroup 6 0x44ec48a913d0d0e286a31bc0690c6e3cc47bf4f0b9e6a2894308c6110c1e38a63808e2910f122e603791970c6f1a4479a8a25031216042ba88b913d204dc7a989430dfa0fe44b384a190f61f44933418980d201bc7858f0f204a01ac7f684a10b9e408c0c4816d093e407c7cd84d700de3fd48008f671f0912863488f0b0c6e125c06b80c51e6a289428f8647143212842ba8ded13d1128679a8a250dc21c044408879103220a4250844b0a7a1484295928713d13c2e785849d1bda40ac7f1c0d701a617027b3c1b511393c2e6f680691e2a125c7f18f0b1ece3c4a785c06900d63c1c2e78f0b1fe63c4a11cc239046e1d227fec7011fef1d2443c4ff382d615244584fe380d23c540358f070d223f8c7858f130a92173c4f44fe380d201ac0fa81888d23170c79a8fe300d21a447af4fe58daa1b242b44fe38af63f7e2cc89089fb71be47a94fd3893a3cc48ed4fc58fa20e3a31bc06f204d18ce31b86c90c651a4624b80d701aa0314037806d00423eec7e29121232e126c28f8915231e1a7c8d584cd09ce0c84307919f08621a4432e8fd185b645327e2c06f01ae034c24e85bd23313eee8d4849d23353ed6830816921993e9e8c8849b233500460df80109f3f3e7c84181b91f4d3e7e0df81b31f3d3eae36186bd0a9d3ea60b48fee9f4b1b7c3924fa187c24a4a7cec43109853e6e069801f253d3e663e883889d33175c2f74e539d321c1a23fc2570be9004672980a680070044001847e9f2b0f5c1af84269df701ac0348efa9f1319544fa4f878dee26a27c1c6f51ea53df674a85ee9ef7262c7134f73a85e0d2a7b7c3dd078d3d9e7b38f6f13d215f44e24f6f8ae615dc4e64f67917222ac2b788b09ea701bc0358e589e4701bc03580691efe3c8c2a48f769e6b01a47988f611e623cd27a4c6e71e913d3e06b80c50a3d3d2633e84f29e6b01ac0378565234e4664831849d0a92271432c91ac9e63035c06985bc9df33be403580691e3f3d7c0b58f1a9df73bdc77d8f0d00d601a4782c1631e353bee0358ef71df301a47994ef79dee05a40b78fea9def3ffc0b290349deb05a48674ef181ae0314335851e9ddf034c06282249ddb466430791ae9dd701bc8cc4ee9880e3b9e3ff88969dcb1f441c54ee380de01ac034905d1eb605a48644ee180da01ac1bd83c29dbf178431a491581ae031448a487790ee0a2a0eac1d303aa49b276ec42b093211f276dc321051503be02480ef01193b6600e8023005200bc76ad1e50a753b4e2618453100e207a767c4fb091d20d61998ee89047032c064869c8d231314348883510453b362c881a89d97074c085814c9d9314c4763c4470db53b06089801b06fa04ea75fc17f02b10a4618c82909d7b11ac02b86009d7720343834eb99cae146275bc87b23f217ba75ac52b0dfa1b6a681cd0309753ace2ec85ee9d631bf42b34eaf9d5e20ec2f886bb0d821c0c945838c9d5f1f54440838d0d7a1c0a756c1e31c913aae76283370d2d18fe2f0863e9d531bf42b14ea786fe04c41ce4ea58cee177432f4e9f87ce1022707c41f06761a8a513d1931eca126c8ce49f3a21a447c32e912693d720fc43349cb8de626a6397870a932b17642f8898b9c1e21224b2c96510e525ce04c809d0ce209e41854965813202741ad892984da0c0a492c26d073d21ce43988de91b3453c7e582e122d52346414855090e72364439873511a22594386892901a2033c06686f3124a1a741ff868707da462a4b2c0cf019a02744b28903058a0ffc1f6914492cb1cd43f880d1019a026c4b2819d0b8242944b982c50b5227ca4b9c09d0136424a4b2c99512ca0b145064965819e033404e83ff228923464688e8090e723444398a270b2a285231fc63f0bf921ce43989730e5e1fc447480d1019a026c4f385b912c921ce4b988730dea279c2d189ea92e7150446c80d1019e03342dc83ff12e60fb48c349738b5216944fe4965833a429248ac6a70a3d23664b288d9033a25cc48a48d191a2262c46c8965033a25ce04e809b21260b144b9498b9352234474f86e51d4e262c2cb89fd0e6a1c7c1ea8941013e026426d844b08ca3a944ff498b91a23a9c2cb8e9f13fa3aa410f88b71d56262c2c08579139637ac4f34eab819e03341ff4ea98e3a1c6406780cd07fe1082753c8f1013e027404d8903058a424c2c7914a9d4b095c7324ea3843e109a750d1eb0e4d3a7e2cc8e9d8b2a23c274dc2750bfd2346490859711a13a6643d87d127793a5e2f88e9590761f5273ec3d7013202741af8e7c9d270db4095838a9d2349649d54e8f87da47ba746cf891f320e947ce4e7f90f61f449d54a238bb217c24d6c2c5013a26b451181b503723ff2511c9ad013202747c181b31f4926a606780cd013e0ffc00549698de249923a2c9a9019e03343a28a2307fe0094066815f1d0e243404c809b12d242743548e7e9353288c3a288df004a03340af80cf07ea26a4740c90d0b2e285250ec19d213924ce1ec89329353034406780cd01861fc4396872b0b7a08a434c8a1d135223c447a89071206168c33c91c4935306744d44a1d813e027404d9095215642b485790812162172432e8a1c935326a44fe8a0f141a19e410390da9447237c4ca8597144539f633683088fd3212c3f44a2387da23624d6c099013a026c7cd907f037e3fca4acc3ed07c225624cac3ed12c9) (q (ReplayFast.packedGroup 6 0x1a41808005024601ac0c68eef0b9e395c8d3854d11610a0e3ac93190eb6001401b8301093a048c036806b00d2017c0c38899219a418489084cd09ea0734082919f09be10c4141873a8d63076c2a6814685070a0c40046af8602126c24e918e86032394002806b00de41740b2830100d2048c8cb818d1dde173c72b8e6b23311aae2cb88b48b9b0d04206430180de0c04864434f83f20d1a1a5c1cd01d21732180c06f00d60c040e6905c86032394002849701ae03146f8851f06020d2c1a7806f00d21d7435786b102de00dc7f09179136a4f9c409434f81ae031424b851f1de2134403780690eba1c7c35786b10d56475c190816f01d201bc02f91cd22f21df46f1434b81ae031424b851f00de01a43ae806d0d5e44c2180c49701ae03146f8851f11ca0014037806d06020d2c88e86b50d3e05bc074803701aa034c037806b00be01dc3ac875b0ec24c643a087cd136a3e4c7dc84f510d60c4c1a783a119fe3f3a1a5c30111ca00140b780e9006e01bc03b875b0e8226d47f0430181ae031424b8df10a3e2394002816f01d200dc00a84d709a201dc3ac87610f9a0c04074806f01aa017c010834b06ba1ab435a82d510ea1d1c8eb877d23991d1e190831922b90d2e34f80e9006e01bc036806900be0ae43538e33069644bc89983170ef90d2e07480c5002a0c4c3a3834a9c6701bc8bb80971c6521d6037806d00d64124897910f21de44cc04b831d09c621d2719c06f00da01ac88a905322e643dc0828e331ce937c6472800502de03a401b8df117f72fec3d04df18b862394002816f01d2034c037801f042237c494f8f9e9cd7151c4584df189ae268e091853e91cb00144d188e4936b06fc4da49ef812a08d439d49b581ca029a4c0c66b0bfd2396034806f01a6007c472929f1e5d239609188e51bda27940ce898091cb37b447249a380d201bc0358f1d0a823dd42a38fe31eed24563658538802300f4072801091371b5429e484f80de01b437c86348d23167406b80d300de01ac0348023003e1b44363860709964a7c2b6854d109e279231bce5d0d4117360b48df100ed0d16440870685fb0b148f042f98cfa184a177c67d07ce39c20c4c49d09323d6205cc6e30e09001617c81890b3a395c24b80d7018a01bc0358fbb000a147c48a80b9093a41742a382ee8173167472b806f00da01ac8cb9061224246ac2a6860f0c8e27ba002c2f900de3eec00280b90312167472b806d00d601a402f82fd202e465c830912122d2139424d85cd03b6153418980eb231e1c6c44d85d310020ad43b285f91b9a3d9c7e382dd10a50bf603781890b3a395c06a80d300da01ac034849d22ca417488e80eb03b605b42a3831325a2513445883a12302063c10f83f485f302e40c4859d1cae01bc036806b00d20be41a68f511eb63d1c78d8f5f09ca151424c831303b63d8c7ac84d505de14444fa84d71e063b8c06980c5003e00542e882fd0446375c09d42fd9136017c0b0821f13460d041a2807f000237ba17cc0691e190bbe24b80d7018a147c4f4869f0af63e244fb40b980d202e478680b905de127480b42ef80de404a05cc1890c6e1c6c38e86910676167424b80d701aa034c062806f00da01ac77c8fbb0d6a147c2e981f50832484c11182ef05f20bf40b080f31ce6417488e90fb22923f0c84f803904620c6407189b501720e847354e7380da01ac272849d20c244847e3914d2146076c2a6809101c639ca77cc71b0b3a395c24b80d7018a01bc03580691eb63c6c2a68f630d6a147c2e988e501e626044f2819d1e5918de34881890b3a395c24b80d7018a01bc03580690c6e3d6c78d8f5f09321ac47ac851f09aa4844771c18f1fe63cca31bc6910b3a395c24b80d7018a01bc03580691f761ad428f85cd232e417424f854702da463445884d52422063a2e6c59d1cae01ac034849b093a41848c7854d09aa48440c78fb511610fbe9f380a88313062431b8ef91dc60fbc24d849d0b9a001406a80c500de01ac034801f002a463c26a871f1fa63eec0c786b510060da41ea813a9007007c00a83d902750fbe77c8ee3093a126c1f7918e899f08d440143ef8c6e3be477183ef1df23b8c24e91690c6e3be4771849d099e3f4e2e791a6899f3be47718fd309ae0b742674fd39df23b8c24e81891fa6133c2328f671f8e0b9487f4f67802a00841ca827e9173095c1c784d99d2a17d2267c49d1f8e03ac24e806b006a02a43b48ed71f6a01da1f7c5cd093a126c00280d500da01ac02f80210e3e13548e59073225a0fbc2e784cf01d60c4c86f91c9039a19cc26c84df05aa3f7445c915a9dc701bc8cb86371df23bac2e785cd092e035c06a806f00d601a424f8fbb231a063c771851108ca23247b388b10aea232c38686f30d36230433e919c917300d445c4fed806a26d22e6c06f1fda12742e691a69fdb17348cc4f0b911a0fe277cc6371e1601bc036806b00d217342e78f5b1e8e3c6c7af8f33031e3be47f987f111961b7c1fc887923d63f6c392860f11811e963d287c89ee33dc47bc4fd3818a00540584f7189323dc27c2c0690d221a327c1c6e5254e499a739c3191ce53d9e7ed8f830cb53d3e1718f4a9e1701a47b04a1b89aa1c7a45cc2e100fd1a4606b806d00d2008c26580a381461dc231bc8b90d22125c31b849d143628647e986471e9d286e24b806d1e16) (ReplayFast.packedGroup 6 0x480e2908536a3ff397c1fc51df8cfa1a828ebc3f910f247ac2c490f6a39b18d431884fb091918fe337863ea3970a8c31951c98b521c928e2d2810a79469629587f2a017402c3e049cb8c96272a8d0c64b2435464e23a82f8a3071b9c33e85a509e545ee36f8eae9f331c0c33e86369d5f0fe48fe887b0d823e624c5c2571d5e048c4c59179889614fa4c5c2571cca11fc35e898aa1f745e42cc90faa2f336642cb8b84a2ef2ee47498a64a2eb32bc7498ae0a2e70d6415a50558b4641528b7c3e72759459e09582010fa5457e37d85e90db545762d485a31b11456e8ad8d9d0b2e2e228adc5950b322dfa8a9d1531626165c62151538b2a452e2cc8b10a29332942ca8c9aa2832d342ca8b4ea27b479429b51378b52360289ac8450c2544ce29b844b1cc544c68fd8700a1674054859512f8246499a896c6690bc218ec2fe51178896048c88b51298df21b6a88bce950be544565858599184544461f391e7209621e42e391eb24e1443e1038e9ea217016c884c0570a79441634390b3258639c23a7c74f0e05398e7318eb2a1f716545bd50f78d0e1b9c3924ffd86da3ff2878c5a50e4943be23a85750e0a22044238612a1d3175c37091fca1cf0db43778748a1cb17743438ff2a1c30d9420f4e959d2a0e3a86fcee92051437637d83c2a1b7095c847d08f23cd434e39590d294e7081c1008a72a1a71bdc93c50cb85360efa861c6e10e05430610f85d2a17f095c85dc36d07113b1e2228ec6a1671774343865ea16300144ae509986da4262856c4e90e7942ae74a838ca13b0cec18247d387ce1f4a223c4470bd542661288388a12f178431d85fea12b00144e6508f86da4ee2842c4cd09d614dc29684caa107081c1008ad4a1031be431c4d7187ae35c283fc70710f61f449de838b06da318a83cc19d16c1400e8018704a0ef13ac2654f9f9f3e2d42839c0db07f941ae1038a54a0ab16946bb50538402412a3cbc6df0f2d38761eb8e1c9cb70f7c72d49e1800a27824d0c0051341413e103904b87ce396a824c50f01bd4106396871ea06f14c40185031a7de1c12814c6eb07ce1c9a357c5dd0dc21aba813c2491bd140961f083f924c237a2810d3bd25160fe27e9cfd31125407e93587268c7f117c31f501d8cfa4a2280dc0ff0a3d1f4e3e99266a02b1b7c79f8856a0272194350500f8dce19f4392500ba4b20e3a6b7c6790d0e35ba6dac6790d0e36d2801cfc510f540062d48d829fff39d40c74ff787a209249d5488d911a1c127f9c4750c25199e2ee86870ccd33ee1f08cfa9ae30d6c1864d6d9ada35c27f1c6410bfd3f8633c9288894312848f34fdd8fb2499a234c84b112a1c9a13dc46904f618027e9c87d07f13f3e33e8e709f77077c06f4fb990f60fe249dc00512753ed613886029f631b7c8fe4f9f84062a8a3d8c7b10cc53e5632686329f0b193c3014f4d8416290205ec0c9018e02f215cc4ab05713b360ef82289d7f19e47474e4f87da4e349ed87269c8f2b9423a8ac29c8b19f47474e3b86621a62715c6eb1c55064e0f781929b97043c6e5435381d20d4a17cc6e705f128be1888a2e9c7300fc98449ef80ca27ba70fc1d71d99132601e84c88b27148c2c942cd82de0b32437c31b10dd217e033885e953307ac94f49b5807a26d2429c7331f2920d60f08ebe8f0b07b441a477187aa387a3b6c3e724e11a460f2876c8d07038c42943498126025c723843f1c8a025471d93f11c722a6472786cf0d8e3d32196c1af005a4b8406d84cb03d2002a011c02101aa0b6c00f80d3253e4c8403580690c0e169c085806f0eba008c06b84cb0ee2137c7c2806d0d060c4c34887850b8215040e9800b06924bcc19683fe92e70f644b94f9b8e5a1fc27c9c1eb023d202e04880951202233c40588f680a7014c13f4f898c8e195c2474f779eea263a001c60f00053dd6049809507a13d9e27e833101bd3d36307863911f53cfe43e870290171ee412b880b10b53cbe33c86a09e07196490e47098d961c2277cc8650d453bc60878dec9ddf03c40584ee38df60f0c76dc6d70c693b3e3528e5d0e0d3ade36c83c28b9707d42e54e7582ba1dbc0c8487785be1daa001c00310ed39ce0f885bc852308d41484e6ba34646c432e914e91c7238c8564d6d8cfa19e46b6488f806a223a726c231063e0a22721c1eb1b8d38ce36d843b1c5317a40184e258dbe38a26f8c4371bcd378e30e8ece8f8703ec25c808c848b09143e1488f81c6393403b435383a605a41a9888e99ff00dc7214697847a0a7a34ac69501ba1a5a472c67d0e4e224c3ef884507561b0430a48b58bae389c33e8e249133013c25b808c90eb08943cc822290d71b842eb8eb70e051e9e2eb86af9fee1c0a27ac60f1db5097e3b487a704bd0c060918dec85db1eac14442838f560a2a0c4c1cd01da37ba02fc091012e3ec2002c00500d2017c0c4816502ce3d7a0c4c30100d601a478d849d20c1017e03482830602017c0c48f5e80bf0014034806b05063c6c082830109ae3c0c01e84cd1eba10c402f878309ea074c7cd8f2c80bf024403680691e8e035402f80210e821cec4f782311e9a3cfc16a82dd05da02a40738f5089eb0a0c034800500d63c6c1808105028e15247af42838506038c180849b093a3f1c26b918e8507001401b80770d5e0a0c180849d00d64184180849d09e9204e13f82b489eb))) (q (ReplayFast.packedGroup 6 0x1b40358069057a0ef419d83dd203a1d3c4d551d58dae1b241e1501d80da01ac1de83dd00d24ee415e93b70a82425451280d701a60d942df8a1f0c0a035c06a806f0d3e19f480e869b0a8e15248ea53c186de1d229ddc7d106de47143a453b9a772425451286e300da01a415a833b212a28940028703139a220432b87510d4a287a9dcd095144a1b8c12880050e06273443d865323f2389c50b4ee380d63b8a9dbc06f00d64174035854101ae034c83085450b7e418a71fce3f00f5425684a8f350b3a01bc72b89e90a9a151c8cb5095a76e196484a53b780d641929dad29d04a20b0418253b38cda1ccc1af86b89dc31bec77053a98676107a9d2c24d05b51ce611887391c9922d637388b482c7058c9d253a787aa2bfa242c64d090909ee339827a9b9319bc6e44e3981ce38e2264c0e50991450e3389142906b043c41a4a0982ce2822987c063261d07560e581d49117183c44584f4a74b07349a753a380960232710c3d91c414e8623a9196a73f0f6438f539781fe4e0a9cac2510be920364068702a7230dbc947c12b251d4a2e94593469d37178474d538fa02e3d7c0b29060a70f168c938538581b2036c34c537f87c23ba29bec099013e136a9bdcfa71f014de60a98fe4a6ef054c9bac5692276159a9b9c6fb0536054c1e15371a34e15348cb44e189c24dbe2c88f9ca6db053c1e1536b82a22f9436c8e08a6d31bec14d91cca61b178c986536587c2303a4e7c9cf0af615fc45749cf917616044e749c98af216044e4535587860f0414b83faa67316742e94a7b87c229ea8aec6fb0c69450e2f282690bfd419e1d29066a1f3457499c8d9ca03f0dec71a4f0587c2407c9d54ef7a2023f2c171914e90bb3bdc7998f051e191a3642e868ca1eb0b7c2034fbda29a45a41708fc69f6f1c6c35c4fad9f5a450c7de82e321f13eb67d682df05ca3eda7d6cfad05c243d29a9c3e707c22eaa9a8c32505ad079e0f38158a00b08fc16c4fa9831e05440f683fe9e433c848028fa91e254d3e08281469e6f0d7c1864f219e6e3c840b790389e6f058c0b28f36a69b0cbc16d534b8996002a9a4c3c3077e07b40ac52df818e4b7a798cf311cad45f619b869ca27713e42474859a1d63e048be907d10b244ea6f9c6eb1be54d1e1f08408884b10941de418982160622813c2c5204d4ca637d91610db531e69948c78a6870f8462b4def820a07346f75219886e4cf2555caab24314d061e1933f82361b6a99ec37d06fe00c28b0c38122c13f4e03680d51fa54cee0f7818ea2c30e0c0184cc9a2c247041e490b898f333241f68c78a67316946bf45338dfa14cc1c186daa66f05441de53359ebe223c7e353338db20efa998c3e107ce3162633d02918ce1c9a996d18522d2100c866532b87c20f2a954d2a9159216a455e532987ce319e1f08c66a64f1f7c44953258226045436d4c978dbe325a991c383077d409e9d583e1204d4c861b7836d18b94c7673f83f8a6370f847e74fd380d6034c1fd83bc9f4b3f4c7d244f38cf213ca98bc3dd1c3549fe290927ea6171b6429b530989b20e2211dc5690476158a983cc75154e050c68d4eaf84ae3aba48fc005123d4c16868916b08064622981c72d1c614bf606480c707f9440e12882b4a1fb0a4c1e150f3a1e6440c32e90fca5f710dc24852f38bb2197a978c2bd1cd20ada7b7c6e91edd494e2d49252a5df050c83052e98b3a1db2973d2c9072d4b961f384069cbf19e472f9276a4a7148c9295013889621aa7f9c6771fe51b168fc90128b0f095c37590bf255a0db43ec85870d89110e36d85690886186c3065299a5320baa971c3411dd1325e37486eb192d1926379872d0c914b7e06585c0a5bb144c28080dea5b72b542bc8d80a5af15c42bf8abe8be7095c85585f2a5ab1be436d8e298bce38a2932c5e924c94b4e8af80309edf20a48f585230b521544394813d1edd4b462259202a59f3f4c903488d8dbe22321a2c3450be1438639990e08f2f4eb43cb889291a3234443c44c186da1302966c52d0a714b2e22b853ca593098c1398030890b1bec14d85e7090a18d2963c6fd252d14c62988e34868b20ec1a24ffd8dca3ff2961c70123f6288a960c6f30c8626a286fc4ef0b713a867508862904f0f9c33c90de8b6307cc41385b0a57f16a43b6525584ae495295ec8171445445e2d091171bd94ae622585a0a56b1b6494152b18b4616946be52ad8eda49ac85d44c184ae1302955c4570a6d4aa62d185a5157511a6234929d8bb21982805c25720160ba294cc7c510914a3612b899483f707ec35251d7a3ae101a945ce2f07151e363e8878ca09313fc824525586da3dea8ebc7510ff942ce8eb90b28b3f148c2cf9254a4f319e4814526f8dce3522936c3410d4549a64188862a4cb0a5431a47b784661cfc3db93dea4bf0a8c25d50978cd2425a92ec6690c0539867308702898313041c4524f887e158a920c5dd0d0e1982472c6eb11c948e6140836d0dca0eaa91bc6a9241548c606180d10a3d48ae00288aaa44b17941328600a447177433b8660a43f1b943718c02a43716942d18c38955715fc2b8857b1555486690c85790b02351290ccaaf0aea2af283bd07709b5485e1a08406a4270c9416a520d8dc61b9464652078cf23e92902c6fb053617843208630a38b148436191c49c2319a470850cb8df6432a774cee90e4d) (q (ReplayFast.packedGroup 6 0x9d488183970e3a1c6c0d385fea2071b3436b870b0e3217fa3cbc5710f2d426631984af05793be62f384890c693abe37086870e492e2636c86cd0acd27ae35089eb0bdd11b65a7846d21323abc5c48fed170e2e0c38e87190cfa47fc19d835b15f619bc5c08b8522063be28ffc41f239f0f7489ccfcf10c7218c44a51358ca24872757c46d0cde3aba80ed1ef1fbe47fa757cb4f08da40745c0866b170e1bfc757509988da19ac5a7846d203a4262881c855253a0b1459e5099970e272c757866f17013abe5c486df0e3a1c641fc887923d63abc57d835b083e4c5c5c24eaf97120fe443d87e50dbe3abc58989a9167a2ca41f6938d1e16162c5ba501d969e09443378b81203a2e0c4e58b890dbe47f42ec8b84a03b1c7438c8e0f170e43a47f68b889c1f19f4713881723f20f744328e0e9fbf0f749d44f2387e608b2775c3dd05020efa761c847112926a61ea819490c719f4775446d969e11b443d888110f247e43e8875123d6218c4e5872f170626a45c08ec31fda2e1c33e8fcf1c4e1a8c1ee833b083e0f5c89a4ec388da21ec3e889a91702272c5c191f904a2389a4d4c6511f0e26a459486cd0d924a842ff90991625218e4318b3c9d5b1ccc1b2864f0d71218e4318b81169e2e24236887b0fa23ab48f78f2320563b0a791c25104ea4072756c86317022d3c236887b0fa20fb45948ee316264eac128902b170e3ab45a78863170211b443d87d107da2ca47718b13275609448158637170d3bae3a886a09dc70f5476ec2750329218e5a7846d11021d444318b870d42218c761cb871d5b19e45c2486388da21ec3e8886315f63b0c5898ead04a23baa756c86315f60f5c1b2860b1ae20c1405683d70e66214c20f85031d593b0e1eb83650e6609b49d38793083e06540f1832f07fd218e236887b23f2218c5c4864717061ccc36f8eaf1c4e2c4c12892490da6375a431c3650e662e2436f846d10f247ac35c86750e4e0f743158afb1d5e440a315c3650e6618aa236cedd15f63f7c2368ee313521b3436492490bfe2c4c5c08257220111b67618b8707f22e244e586510cb22e0c5c08b5f0bae19f4431833b05661a8c432886723f221142f782f9089611b451384f10ad5218e7618b8707f22e244e58b830cfa19445c085d70e5e3b7457d8fdf10c61a8c89a8f230be20f544248b3d16261f649d5513595f6095c17282df16260f54924839f083e109c1be938b05a63eca431c86510c647e48f58e271f9e095c1ee910396260f5420f4ec39d8619547714ec39fbe0d9476e8afb07f22e2476182bf27023bda815c3650e66425c32786b909e21a7419a82b69fbf3f7c5c38ee31fdb195490e4fdf9fda2e0c128867d07f22e243978fdf1702389c40b884923f20f743ec88650d460cec20f83d5167a40769d58b129fbf094413a8b130ca23e1c7ef8b2911223f3c1f68b3c9fdb272c7714fdf8fa23bae9d58b3c9dbb0f5c1ad8edd17023bac1288ee31e4723d430589cb0e5e2e0c20f842707ba078c40b8b870caa1ae419b9396902f3f3c40b8e269dd73b745c0835b07ae0c141fc8b8913961cbc5c1841f0dce175c1ee8e8716d63b0c32a8659170e2d7c7e7867d08ea44d44494ec393963b0a76ec35b07ae09c41828edd1dc70fe45c44edd93961944761cf870f5a0ada425c5d91076212c9da85f088470f5c1af873308453896913924e91ab183c8cd477b8dd62354938455d83be4a7c00f877a8aaf15742ab824c942f018476149e5a4861c44395851e927f139476e436181f601a40f883608d67137c218847c8c23129c05f455b806e156a2a5c1d3028d105e20b84110e3d120619d9102847344841d29184817302e406b80d30b7e182c037806d00d624fc36f89e524ee21e48f584810b4a4eb479191cf227241ec9108ee3063e152c308810503b205940a282390d65120649f89e50172035c06985bf142e0014037806d00d601a48e7913920f63dfc8158e25111a18442738481020a07640b28811245a051a4f2ceeb127f24fc4fb8a171e6924fe30585a51e6a3f7a3c4c0e31fd902e630589e5142e3cd406b80d30b7e407449f86e90c16048c069806f00da01ac00f80150ae2473c89c907b0a9602e409d929f02c242dc4128789258a22347269002927f182c2ca893ea68b166430552b787ce3c2a84ad26b27793b9e7739346a03b3f7c3054fe587be287a143c2870c293bd68318ef51ec1222e273823111153bae305857113c93b8e036806b22720e9483d4e5d827614e2476c5950b3223b2512c86b117927962ca89e4943f0dbc1e648d188ba14f205cc88d074a234405c4a1981d2083c9a28078942f182c2d285a313c927a62d288b0939b01b403483650cae0af24d5c5a512c1213e3998df48c174254512860b13d2213c50c89ab143e19f47d2859d1cad26ae002850d1399213e30589e900de01ac00289cd0c9a3f9442749678d46250e72e87028c17182c50c894312ce01bc0368005139a19347714943a76e150406b80d30b7e26ac1d28942935701b43058a1900de00144e6864d0c6619d49db8541212a289406b80d30b7e4a242a385491dd5250e9db806f00da44742a691228c17425451286e31356259c305894306da4ee40368069256e094415d460ba76e4ee484a8a2500de01b403482bb04a209d4892919b142e1524305834493574ee484a8a250dc6) (ReplayFast.packedGroup 6 0x112c9dd4f07877e0f0c0f693411d6a056276bc6410bc219bc95245ff84e219c42ff4ec181ee0892728c6f70e151e9603087a49c670dc41c547a580c6019c78e425d81d60c44119803905be0d1c3d2825c9bff14ac37e81510ad137c69a5843900152f962958be499871b7c7314bfb9bda286602c8536930f0fb41ba83ca928713f4004482f8f561d0471c46038cde180a412c3990e2e1b6a3fbc31f051d1d7629b87478d964cca35bccc307da31ca001c4e70005181e071807a8b4f0cc416d455789da124a26cd1e107be1fda241c29b056d0e36361855284bf03fc2e941b9837e06e4844422f92861a9210bc03f05ca097c71c40a387aa109a004c3370d310006072800901460004109cf1f02ea05a4830413d827a05d40b49056827b3c640b58f54800313540fa80e50012070c10980a30802170c10b87a1265e1e7c3a0822f027a0002053c02b0275000639a81230896119405380010906375c0c78a45148229441b784d90719120e3bb93f50c0e1d742a48146888700d4052422f845e03940e184010b86085c01a8bfa845f07d40e180e501460024117818f113d08be39a81f50426174c1178df10b6a150421b84ef246610042e181c301ca085c3cf87410f424cbc05185350012371c24181030226110c0e681468887181c2218f24890707d46f8843709de48cc037805901ca00c42ab81cd0905155e21b806f00b200c42dd84ef2466181c719818f1d81120e2a081470002042c05285a70aae090479582e31e4d0c1e0858146845f10042e181c301ca085c3d08ed70146002424b84b3094e130c2e18401042e1e8441784971e4a3e043048f7881534c9409d40a383ea084c0e180e5001210042e18307042e1e843cf935b1dae1d0426687350ba6043c02c80a308420f5409d822d03de01ac27785c102a21d141ab872081471cd405185d303de043c308806b09de14d402c86b707aa0f5c207813b0e8e2094117898707e20cdc199876f0152150401882411bfe28642418f42943300fc1618f4f0149120e79c8f4509063d024c3c7350ba607bc03584ef01be3ea496f422f818621cc0a8822e8d6f1cd450d40a38e2e133400587850146109a183c73502c20d340878059027613546eb421381ca00240fa87350322084c18381710ba63fe4790430781ca070c109803d0b8610041838216842707d40728009032237b40e187351ca23c1c01a86b70426072c0e88fc303ce3fea109c73501ca00240e181f50322394478380350802170c10989870f411ade2008f0903ea1cd47fc86b71fde3fa40ba81cb14313c260e6816914313c1e6f681f50ba63fe4789902d1e0e05ac78784a7149139460fa87350d6e37b424b8df101ca00240e184010b863c240e582130f3e1d047888e511e1d3c4620080e50386170c0048ded03ea064478481cb04261e7ca1f8ff11e223fe48164f119e2a1334272936f1e213fc620080e50386170c0048ded1fe23c22816cf131e0e05ac2a48a4a9ff337b40f78ff58a7214bc0ac4ff18396084c3cf87411ca13c2624b8df11e123fd424e8ff89f8707440e68ff09f270b8418883469c9b17e48ff4825849a0b4a3a3c1f1077215847ff46b78ba63e4c29c421597f608522d3c32d0b4d18262a485828a97129c6f8422f83de0fc411783c4898700d403c43cd8236057a1c2c37507990d865d493bd17950c3e0f7815c85073bec44e422f81a21702004c0fb0011066e11982df0c11051618c8282815300bc0168385087500260fa87350ece174c00492bb1c86062a004c76702c200240548ded0302135c7c8876702c210042e18145039608543cf874125ea02a42668ded030200240da80a7000206942c7905e829742ac23f41458ece02a46f6818102c2002481640a98e6a07d43b381610012174c27780690802170c0a582a706b60d5c15680a909ae0e840a288730302037c0e482150f3e1d047c8903f205a06d409ec03f014d02a639a81f50ece058400485d30802170c0548215039e072c0a28181027a40ba0a5c13d045902a63d093670e6a07d43b385d305660ab426b80a9028a060409e90451c9a41c20a2c7350ba613bc0c581ef0b8102a63cf87411f5e411c4da81812011002639a81f5039a174c27784b500d210042e182150f421e7c3ce932f26ce02a4412814b028a1504004800d027a08b4153836506b60d5c1d48457099a379c117828d033618142b5419b845e018c16b819b0e8e0c8418f8549238508be84685492121066e14488010336423209ec1f126b102a639a8767027a062c09785d309de01a41d080a9084e08b41eb81f110e6390c1b080c1061e133403185c10a82051c08590a10efa42a20cdc4df09ce42d2054c3a1287e04f403184ef096a013c03482a706ca0d6c1ab82ad07524e0422b84cd10e60d8406f80310d6e16d411780971bce152c746843109be130c2629351270a1d04879803f0e7602a4053819b05c6424a746d11d074a46022a5c13d1d1a042c2a58fc70a923f0a9d4c6f724e92e0e5c18a5304162d4a98bcb5f0b462d72962d3cf05e2093a0f3c11703cd49160259244a543169454eca9d0416081c5254a9d953a080c5a54ead8cd23ab27f1c5e11fc527be0318065075d0a0e4f78282a49f0c0c913c0ef05691f1e33687c6a443043c0ad521d82a2063a7b9c0eb1ee601ea8ffc05b04fd440e37a870e834f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369979367001a0772221c2e10885509602b803104fe116c89e47ef856646a2198c3310fdd3ade3658eb685930b247ff506ba0d6080c1058b54a0d741ac5535423826e37b29f5d347279a4faa340c33d0d021a8aa10c6752409507e1ef941c8e13196438492828b97050c9e4456d8a5615b22dfc1e50b7d108e2e58422a83b0dd44b4541ba606057a1e6c3cd0ede14e2a0cc4550a6d505e2f08dc89f6b19f48f7445f88be194c7da541584024d1aa09c29b07794ede24386f9276d3e663738f98a8231bcc386413f828204fc9754a8f89e22a3a977c57925dd503e5f28c499bda14ac91b853696332c642cb8c48a81b08048f4940ba79a4d1a8b6c52d276a4b2a8a8c46522593f36370886b0896430c43d93bb10f1371612b8f7a9b8745447e682e122d937066e08dc30d0e37126e0c6790cfa37027fccff91ead48fe278923ea81317743438614a80f07440e7888c8b4f169c18154058bae403c76182f88d8b19e43628eb29f1b1cd46eb4ea19d421a827c5c67d13d502860508f8b1f1948de91b85d2a807175c44891f917b217ba11dc569021e08eaa00c28106760ada3c6c1430f194ffe93e8bcca7fb1bdc328870ea7f342f482381691e8d4fde199829e828b08d40a253f595ea165c5e953cb87ba4f2a9f9c37510e13de62eb8891112647e44228f78a7df211417c4f3984ae47e43e88f390be105ee031806102f54fa61f09277111a22142e393e8a7d715fc93b53e98ffe4d1a73fce7f24ed3a467488856a75b0f849d653e786c6109a984c1cd042148669da85eb24ae006c09d50118e564042826c36f261140ee0379218814302847c5903b05ca41329f2c2ff09190d560648354a78f192c7284f2b8cf24a722c1c4e50b92151423e8f2b0b05156e083855aa667030c0668228a4470a4c9635131858a488a81bc115206d422689883bc8fd304dc29c86d90a5a14bc84443cb8cc21fa41e552d386f6407c9695297911209e4999478d825605dc3c6926681071be414d9297266e054436c86d30dae159c2b48de509f207c424480df26520ca404193c705694f8e9988c6aa7b71b1c2d65299a53217c29ecc66b1bf54f5e1ef82011e3d4f56295852d26d149ae85d926b20514f4e233853ca79f0f544d48057250904ce1bd813307354f2e16083ca9d77080475d4f95890e0a6c7ca53c98e0e05dc3a988829e431c6c79053c780ae01340c653c586f64b1a9dfd189229e0f2485351d7a3ae1a8a9dcc3d904da06529dbc52b0ac54ed6016801d02754e4e5ce812b18a54e3e38c871d083d35e66bc85a51b2d4e0e9588d9a88db16542cb846c9fd7077c7604f0da6de14e20b3d38f02ce3fac0b98f1a82cf05b40b38f0c8b7f48d42df536f8d961b641e0461988ea18629adcbd50b2a2f4a9acc9431d8927ae2eb89ea899f0c642674f3382024852109c2131e654d4e1b6928ea68719dc350533fa7260fea999c6710c011cf6076873ca61f0eb42a39270883b261c9c682cb083a069297ac3ed06ea050c2bc8754a57b0b144c352a7858e136a7f1c6d70d920efa737c67104e23f8a547c3371cdd29ee53d83e707da2a3a952c32b0d5a0da2945c3d525093ea621b8fa88c5b040494546278c4e18b436d44ad895a379a945c32b270549be074817500f1498621b8ed8a47f1ab428f514183da057a898c2a7045940f608c933e9d97073c18a88009c6f10ec71b428983de0562006c00d0511133e04a84ce851f48fc14741a39d96502c0d14fa98952378a1b3c36701f60afa69cc66d06ba3ea267dccfb1a713e3e7c78c7107da33027c7c3e707c2317a35bc6b707ce0f846304bbda6a62eb41f68bbc9e674334799816d20693e2e7c582e305be3e3a7c5cf8b05c240f238fc3db0e3d38268b08e08a253055475840b381da02ca815c1e102b138f604a902a83d3038c71e412183d20482879c00f08f942d610d85d294f729ec53e50a9a77e102284ec0fb274542461f39342a11b1ba49375089a5920e6a82fc52b225140b606780c3057640b415e505785360af274dc66f1d3540be337902ea08b479c93091e09267026404e893291eb40fc47885950a2223d281fc5990b2e14444fe502f88ca4df24ffc017004e40ba47cc9ff0b2e23e2507ca0f0b2e241a817c35d04fd40b61368368a0570c6c98748e993ce165c474501186ba1ae27fdc3d710e53fe6863816920b105960b290109e7b0dbc9454f018dee1c3a77fc66920553bf677f8f3d1dfa0b7c7804f3d85c20b8c79e4f4b819e033443983f49db71b3476d4e9d9d3a23d279dc0cf019a0fea51bc50d1085217e0da82108f530f5c3d440bb90be02ec70f492d925a28dc162899c9dff3bfc79d82e51e953fc632c8e509137119444d8dc89fdf1b8c671d1311d652cf659e8ce31fd3166459d4b3d8b2e165459e4fc3a28216642cb8d1e84d317941348dc89f530f64136830482530dcc094838a9f034f9c3414f799c4e18541288f5585020ad27a7ce7d10e53d168fd8e269e87078c7044149820a052211bc231046e0e227a0c6e5254e42ea79cc6c107113cae976882c80fb01f40cbc1970d651d363a685ee9e4f07649a74f21843616d42e94f1f8dca203275cc5b31d710d661ac829705793c7634993969e334af470d4f15a24a41941d291889cc3177433b8e609e270f7c8f0840705824272788c33b10953c3e22591c49e13) (ReplayFast.packedGroup 6 0x426e5bf85a916e53efe8628fbf036a426a8dad1bf0a9a151c8da51bfa36e15248df525da03e40d2828c06709ce4d7280fd05908064142222c445203d38f60ec8e3ca45f4d640054e618ca23942330c70310f621544b382df0cc136de33b8637218535063708e609a0b16042ba8ac498a72bb49c98d051a8250cc629499180862642165c23506320b2a0b2c1651ead24961ec89249b6b36d46db4f67813a3d9a001c0e30005487663f8ca708ea3232904c0c701b6147a61dc5a9187547b68f391ed2051450e1da93f6a253196c8d4478d97a229745d78ba10f1a2bd2503d1b111aa4492073c0e7140d05be91781dc80ef00dc074816f00ed4356080851e8ae715045558d630ae62ae284acf9d28d21aca843caab158e353c2be8d889f4715142a390688daf1b3436b86309f0b4f9431c4f698a5e04ea0c4c7f30daa372209ec13d031250d48ad45a78e361c741ae864f0b4e1ae27a9c59718953d0e2cb8c448b4f1c74138864f0b4e3e12124d267049250f23f1c3df0fc650f272ac52b0a6e37fc72a8be49e4b16545ae4c1581164872180cb810b2e36520c4cc1503120dbc18086df09613b965af8e898b2e354272ac4372275319e2958ded1bfe3954a144c1b881a40c43fc86bd1dc9305609e83d922a52b4e1f08a3290eb165452645b38b3230520c4cb3d027b0c04744887518360f7c1ba813d0b663e6c2a083d91e4a2b4c1c587cf0fa247ac3ed935f0ff247841c28f750dd63cf4633876d1be64f74274831d02d60622792ce8910ea306c38d86e507be3c7c38181f510f2174c8f5859d1f413c86138835d24ba1ae42d3d14309ae169a60dce890e3616cc7cd887507b20c0460d8ded0a56168491b859d256d306e60d8ee78fa6499c0fa87cf0ba647ac9744e8990ea0f642d98f9b10063b9c2ce8e8906024254599859719453b9e38d85d303ea0c0479e8e89980a165c5834e438b6a44a230dc099060516ce38d861b0b42503c6ff84370b66390c6f5848e9c87186c6ff85a1086e37b409786fd1ea62fec2958f2107ae1c5c8af8031019e0fec14d93369c130fec9b54a3388124f341fc485987ae4f84519461b90b221d409e83d9286a186a569cc4d0b2e2c7230dc6fd0e2e14ac5fd8ded0b42048c09d810f0a6639642b3859d0b66186c704909514b23cf40ba816b0ece3c9252ccad30b2e2962704ce0914e329042cb8a709c130f847048f0b163938261f082010b2e3134773929299cf009409d48df97f604ea42cc8df10b12e265a08b358b2e339a42cc71b10b216d40aa85d317123d0a42cc8590dfa0f641eb8fd317f637b49da813b22c2043c9aa485987b20f5c38b8f2102a21bf45fd8ded0b423d4ca1b85331d6a04ec42c916090eb21d41eb8f9b1bda048c7048b350b2e32f2704d02116b2165c694487587b20f5c12fc25f1615216621b8dfe878f033c0a88bfb0b4237fc21b83c6903b4dbc1998eb6878f45841e3480398b6165c58f4327864e2072137c26104de00c2193c3e1064d0f1e37e92f91c1104f609e81610e360b746f6940f0b42390c2e784d7078e060485190cd1f8e06d499a43c78e36503c6f68e432146168426b83c71f8d1e8606783fa878f1c6ca0785cf02c2170c2a0906103ba4cbc3d0830721990c9e1f68b20827b0f6409e8bfb1bda168409d810f02220c9c26b83531f46070c84343279bda0f645fd813b021e04f41938353a4125112193c5a109ae3a2212fc597184104f61ec83d7027a2c24585825f1f362c7212fc71b2749068e12f82230ba504f66f688750b6a0f5c38b83d9027a379411183fb06660ca406a80cf07ee1bf41d085b3276a14ac29b8bfb22c21d9c09d86db021e4de430d8858827b21d42da92e10b3a1c6c1eb83d92886170ca23852b0a6e2fec6f687670246200c09d8025021e044c09e93bd0f9e1f643e891eb26be22143fc927703461fc45ac41a387c21db450f93471ed20d4c836413d8a822cd409e90d5210e068c81c413d827a3da40b4906c827b100c1f3813d163e1c8437e8327078d511e2e788758e361c5c38e825f0ba6511c43a41a387ce068a30dc61b0809511e0f094458a56482c29b5443948a3e6c5238a59274b502c9d2933983ea4ce2430c4090ff21fec3e8887d10c151060db8408946728cc1815393a7262bb2a1ec3df070950ee1039346a87347ac73854378dae4d52a1ac71b0fe150ce1008f3ca817502c93b5431815e04eaa17c2a927e20c0a18dc31f0636443205ec0bd06052e168358d2f170a080456c4a5795b62aa41038a56a85b29245a4820b16bd425684a8fa09f0b09c47c2542b83664d1a9d2c3e11119287e1f08a1ea2831b3436986d92749046608c9140a4e30fb49384f098bb23c246715429825e04d4018430783960c1a547c0ff151d50263739408a7d7082c9f550118caa4042878c6e921e13e4e0738f92a54b087c0c84f9d89be3e7291fc101247d430639a90c088bf19cc22f49938caa264a922c10125493be60c092448987038c26147c786be1f1a303c0350c0d38ee37c8ef889ef13dc71d493f8a8a24fa79bc66d1e6d2fee2958bfa834f19440d346358d8e1b3c34a863509f610fc004800a94130414504534187064d02a13c6e321dd1e9e37087a6a4a71ba49294dcb8032372a79bc3d71e6d457e1c0915ea4e7350c2d28d5090bf015c939430781ca217a0eec1d3060d)) (q (ReplayFast.packedGroup 6 0x1a8e00293968c17001499e4607800a4b722e5c00522c115ce00290488a33001496444bb800a3922060c005018112ce0028df6875300141d44415800a1c82190c0052401037e00280de8507001428c4031800a00c20eac00523c9069642a884c80670dd4a1e83df0eaa0754204810b036e0694019859a847319cc70e422b8b3235420dcc98b17a5015602a8eee823b1d4478886a281ab19b480840d390ca49b2062cbcd14ba1e341008af481730014973406f8ae6421a036cdd5027500fe01f82e3046602949e8886e8047043c0ac4015a07a0562002c02304560054002872f1bae1c3436584d50a6d007e3ab8840802b035411580050e5e007c00a870d0d963972035c5dd1fe501a650d85a0800b035400286ab1139008626a8f8c800b001406a80d3018a01ac0348e570426173c112400581aa001400a801f027601b403780d5000a0084115835b1142228c05c922b0976262c45e406f802a007c06a800502760354465806d80d601a40b34005804208ac06a806b07aa0014945839f055e01b446589f712f23bec0a184131e2a41c2036c02104560f54002839f055e01b40378a031db6034c08e82511bfa4a2c95b81b90826462478a896b273a25ba0dcc02104560d6c06a833b1df60a0c45088bd1182175c94c81b90386401a002c005045601b403583bd004226a4128841508263b8477180d507aa0d940348213119222f470788c080070c84001400581aa005411580c500420d6c058806f00d601a40028239119627dc4bc89e10286417478d8f91006a181c3ad880508ba416c1fac42b08a508e606a822b00420d9419d92b704720fd411788c887eb4adc010822b06ca0cec2bc822f13e908e695b80050e0a220c3a9823912ba235c28593448473035400a822b018a00841ad80b104722274458822b00d641847e386ad0826070c8664239824600840358069042608ac03681f5082608e40bb40d78af2172a06ac0d5026e486a010c9670042035c4f040218042007c00a83f5027637b405c893b096614fa1fac02101ab24f43e940218c1608ac1ea8735084e173c72b821f002a03141fa80b101aa008447682d51156268448448ab91563ef448f48ed8a16182e476860a92ff19bc7c6496780da01a415e40d78456035c06a806d00d601a415e82b5139a194c3268251147628b45188e27108247ac4bf89790d36259c7e7497f80da01ac1de83dd102d259e33e90671169258675b853c927737b4034822b254a2584455806d00d2001449d82b512fe094473f496184561cd406a80d307aa4a2c1ff841e915722ac2c08575116122ae45585791389253e1ea89499c820e6244ac895073925162d291a68bef39041ce44bb927a08ac39a802300de01a400f80151bb2118409d8dd70a6e12ec36c85f724910fd6115806d00d20d6c1fa493d845601ac034821f031d028677e8fad02da028248ac9152499229633b926c912b1b6429e480d87be43d48f047d39e6202e2348c6e10cee259a322c123113512068da906e816f02dc03c43f584da0ad2115c80d09020fd411588cb0d2222c43228fd311491a462d08fdb1d16112c51288c089030fd4036806b112a253c348893d00d201ac1fa818f243607d40918481128a1f4c4b0494580de01ac74585a11cb23f6c22586dd09620db44b5886b12dd24f61fa921b026e24f474585a11fb62514225886b12911a46034806b031e01bc34889af13564dc24d7c06f00d64174830854520c526ae03785490a8e1a448cc49a18b2e28424a7c06900d6063c90d822b026e253c0fa812309023f4c3e9897892ab03a40759030912b3adc94146458902035406983a107ce0ff4322480d82c2034c062822300d601a410946498a7a1b641cc43f5890208ac4f0800500de01b403583f5077a0f7432488951bfe271437181f51019225632480d3018a088a324c06b00d2063c0358069042648aa1fac0050c92257406a80d307ea00144e2848107ce1912356c64500de01b474683a50d4b1524890464580d6191482c854923091926002895d0456278424083e71cae0b262ce8f0a84573f4c11586550d4a1924164822b090201a4375800513ba27443569029112a1d44351833b0c963de44ea46ad8cf22762322c06f00da01ac32246a58ca208aa324d0b105931964115c48101aa034c062806d00d601a41fe92432206182c79a89ab059227a4115820b27f23fe41d290348593440c06980c500d20b22322ce8d20d112064d08645137619244d986a50cb2194c4e089af0bae430c2408677136d1206036806910f622048fc87510be2120435146a58c8a26ec32489b301aa03140368069266a0af4128833b06d209c44d78e2723f2219435246498c8a26ec06a80c500de01b403580690c9a18cc76d93350cea0af419d836904da19244e086ad21ba2552324c649220602e2356c6e512cd19164d092f913661914036806f0d5a18ca99ac06d00d20aea97cc9a10cae4be4037806d140d3c561ee8f14a5f3268432b806d0d5b01a435682bc9e2b01b40358f14a0db46d483652b78dc61b944b052939b82471a90dc06900d606323b8c1371c821dc28f8c209206203ac0be51bf8cea49aa33dc67b0d41455e8e391bd0cba455a867d3250a6a217a7ddcb750b522daa621c09b1f7530ee90d8c3b188543168f88dc6920f240c33c8906a14b433c7e481b52149) (q (ReplayFast.packedGroup 6 0x14b4297943120ed3c8682c816d1ead3c762318f1580ae14fa788c1d51e2204ec018845511793c4629c94191141392682a8e4898bf4eac85d8c5e9ddf12bc8e540bb821602ea717c6e11ddd35e66bc85a320010cd65f98cf5257a36e2199c365057e0af434b8335066638ba787c46308aa182a243c6f9090e14ac11d8dec9dfb0d9439990e1084e078c1ff86930532426277dc201150908a60458137032206340f082289ddf1b8c3728c909dc72cb42cc8ca69dc319b4790426b84d6075276fc6ff03ad306658c8ba9257a30620c2c1850a713b6e07782be9dab14ac95588a11bd93a8e5a8911117013a3e2cc8d2a8d1f0f9c8f6868f1119392e1fb8f8f23091cf616290448d1f1a3c8f388850ffe47b4274904b25ca074439e45e387fe08ae064829925e108661fb93a704320ffc349822a88b3178c22c8e4a9d13178476f84372399399613a81889c3319bc70c4e5d88c214dc301852d1cb314bc13248cb91964da422d8536896719c43cc426584ee09940184421884212cc2e945e58bc61794617478984264aa47f38f7f20f61e2485b4b838dfa4dda56bcb830402081c56b4e1988ca3862361d3b3113a18aa2a7c5150a06037a299c0cb01b608a223cc20120610fae92b853287d308048f488850ffe10241f583e911061d4c43c882910f61f442bc86e102564a3c094817d23e2400c71986c3007238fc50b84790b5e153a72bc59916dd392689b8d949c6f20d41de4e2f8e664e3c35c4e2b9baa0f0a714ca190061383e025853a9bfb141c28d80de9bef1c747db4dd7827a0c2a6eac37b02b2043c1cc4d758daa179c61785389ad315e42c08cca985f04e46174d639ab614e429b84571141356e29681d51142119c29f4d518bd21b542f388a10a71350e28480de9433286429c4d098b2e35d2564c59715913356695859916a1333e27693e4999b07c406f4c7d8b523e82633c59715a1310e41a8538986f4cfc9a54c2f826200c25e9c5971b412d9e110836304592cde59b8b6c9693165c6724b378b2e35da3e9c6fb053628ec09987d295632d442cb8d20951f165c5654a3b87064db2519d3ab1c5e4f724d7c37b251626bc518c10f078528b69a0934893ef0fcc06f49d58526098c15d413384e604ca4d7c519135125be2438dfe92d708849f346a983aa4aaa20ed12f1bd90d4e128926a8593075c1a988c0845719ac70341d792d608ac4b581d70d52268420e897907da165c39982c92182312446b496b83ae1aa44d08b3712d63c945af496b87da1ccc164896a883b1ccc93b887b0fca25bc4bc83ed1c560e142ce819d13ee10743b88aad25ea350c6248599135d25be3998b371c56167498b896ba182292497a8c4916b5221e1ea90e08d53075c4fa888712d61aa44d589b712de28cc10389af271a1f947dc49af833a35424b7cb5f1466172478546a9a4ee2234354887b110a1f943ff8385262e0674684943b1aa125ae4fa896b0e6228cc0fa82c90ba5221e5918511135d1aa665c8b37209e333a20ec3ed24ee21ec3f28c2d1cfe436c6f4825117a60b043e3439da4e6168c2d48d4486a714440ebc1d7046b2d9c2cb8d5a83af0d4c4bc823513420fb41fc887b0fca0e1451883ed07f221ec3f283850fa20dd40eb859703760e2c6164235990230c41f689f7110d075e1f683750dca0fe47478f0b10f621e434287e523d61f6c4c3938d075a0eac0eb810b046a3c2c1c286e51c36162c616898b08390d4e4d08979073a0fb44b7835316ca0fe443d87e5145a0e121a9ca8f0dca28ec39a89d506ea1b941fc8f0b10f621e42ce87e523d61f6c2e98385261e1aa41a9858b1a8527561ea853f13aa17da547c6e50e0222347f0887b0fca0e142c58d5692df35a474786791acd0e764d0897912de27d41ce813707f23c2c43d87e5070a162c5ae8d0927ae2ab21cec9f5073928ee78585c51d124c5a1cec5390a7e1b6422586e507f2399443d888504a21f944b587ff073a0e1478f880d07b206dc57a496f93a61fa44b74a3196ca28b60ce8d58944b0b147954a1b8cf233524eac25113a928460dd902094071cd475144cf87da0dd436f91ed23ce396c43d8879110a38ac0e887e50fb61ffc274898707564f7407684ce823b19e408e49f7a0f2354a4fad09118d242441f68cb88457165c11549e98b3230ba4f0c5d71f9927762cc8aae93b33c3c43849d5889639924e8c52b101d27360ea8538938b08042e649c1826e37424ddc4071bd20cec160924e8aa3148c2c58550936f2d242cc8d0a93672c8c4d7c59918fd26ae59b8599199d2686591859718f925e659b8597199925be6688d6b1a1a2d8455893d7190123064608d6292d72d242cb8d0892cf07840ae495d8196036c111493d86de4a3249dcc3714da15e4615491f9ad62ac42bc8d469213115c01848ed889647147fe48d79ab62ab42bc8d42848f091c15a40f98cb60aec15b80f90119232e36a93d491931b5436c8f848e430d8c39048c18b322d9a002c005219d22f60028ed4916300147b348ab800a310a451c00518cd0f1e00283c690bf001442f426f800a09ba450c005285122760028a8e91130014a1247e9800a1fa2437c005252d21960029036909b0014714480f800a4b52041c00501051f4e00292d28f1b001471b462d800a18b23abc00526511d5600288888e43001440746ad800a44f2355c0051e39) (ReplayFast.packedGroup 6 0x8aa192c597168508ae710826d056a03bc046892901924502114c3f9023a2202055c0ab043319cc49989251c4204e40ebc6d92556182a055c0ab0c823a6a055c0ab0c8e075c10c928b06ca4e9c51b90568433075c055832506f61bec14d83bf078607b414d864707f64f84349835904563bbc15b41d781560d0c0eb864707aa086487041d78156144405583430dfe191c09b94230452075c2f184cf207e3a72267c6df0e0221ec8fc84cf229218e4432c6d90a5e14b428c839a8c7314f49658638901f166419344cf87ee133c7e146399fe6112c9ca839a8bc70fdc8ee857526624622267c3e723110d0e055834307aa4e9c87081e321c20d943238efd0bc50d0e1a1851101550d0e1a180ab0dbe191c267870110f61f941fb8227238243ac53d8327040608040db8cbf271a31ba267c50d15550d0e0558647090e1bfc0eb83430a561be47798ded0a6e2864098823b11ea203a1a1c3f7090e14ac37c89cf0b0237b429b8a1914f604c411d8ed1101d0ae69a882b681570ae43b880ab064a0ae2055c2b90ee20ae405587e9013a26fc4bb899d125a3d2c1ef9144857302ac15c86fb06f60a6c1e1834307aa26a46e5837b0df60a6c1df83c303da0f546ea8a0f10c90d0e15c837b0df60a6c1df83c303da4cfc1a18159145a00ac6ba448b9a6e2b8c75d8b8e86873e5426742b989160d0c4b28e5b01561b7c15c870110f61f9431c859719d6328463385971f0918e65a28b9916624af458142b98dfe341429b82b903ad149e29392ea868702ac37f848b0686142c1648d050dbe1c0c43d87e51ef2165c31c48bf87c23aea1a1c48b01561b7c38188790fb621ec3f283428917121c24547d395a2165456d46399b56349c6508ceb0e7a2fa21a1c3430b323de21a1cadb1b0e34c4655941f19e502ae1a180ab0ee20c961bd86fb05360efc1e181ed064a37449f0818105690c9637d829b06f60efc79d837b0df60a6c1df83c303da4cfc51d81330fa6146442684411b9e18e2055c34306f61bec14d83bf078607b41ee832511920f544d48dd51b96401445f92891fc2223433a92d9118e027c50685890155231e9e7829b0df626bc42684890c7122fe4d4825106f61bec14d83bf078607b41ea8dd50dbe0f7443288e90b02231c78c88be90cb26a413193cf2516219447148e993b63c644e948e3a79e0dec37d829b077e26bc42684891d52250c84044cf86f61bec14d83bf078607b499f93e11bca0fec26780cf0a6123261bd86fb05360efc1e181ed267e4f846f283fb019e037419b84cf0a62375446483950a7114c61bd86fb05360f0c0a985310a31133e6e893a305690d0e19286ff05920d0c267877111d2066c1fb81370fd2026c04c899912b2238c48148e98aea23a43f444cf86860c9430284cf1bf115461f391e316023aec53244cf8dfe0b2436f8a930e0221ec3f284cf07aa1cd42a88cc51772397e5978597193d33165a1859719d12ee61f6938d111a162c56792f51af515467f08fdf1cbd133e36f8701110a1ffc0cd8bb90dbe1c0444287ff099e33147e98bc8899f1c0443c882910f61f94267938d1a364c1c2a88d24952715d42c08a931502297c55f8ac306ea0fb416286790bb20f2a6fcc32506862aac6fc4f6787aa25946f8ce5b0a6e286429c813108ae3d9a1a1d4231be1066e93b887b10aa1b7c7f086791cbe3e3c5de929d06864b0c1a082c5033537c6192848a9773318c7f38bb889171be42958ded17f614dc098823b0912122c82783f71be2203c06180cd0e8a088c0468213113e165c45b480fa076203a827c3d512ca40ec05c4df9a1f62cf46fc92771d7e21ec5d98855144937e66fc9148a09309cc02c839ea07b165481bc59916ed40d636c92cb1fe540b65958597193540462cb8d2496932d2459f50079496165c55d5001985e14641cf4bb395de16645d94ff386fa30bc9e9860a9f2b0dec37d829b077e0f0c0f684851f2a002419b80d1135e0fea7f3cc751fb70d049ee4fd386824b92783c3e11fc13afe372870112d322043a88f2e871b050c1c68968864b0c943b88ebf0df60dec14d848525160efc1e189af02620fc41f980d10d323e540ac4ebf864a25949418e5b87aa1b64297852d017137e659e8ebf21f528fe160824e864b1934192808b026e06343f48745053640b2114c1371bf203fc11443258a160c9215cc46308aa19343058a3f0bd2098c14a82b9049d28fe2318455185e2732044c84d011118c639e943d07be396c0db8af7283a28fa192c64d064a4a0c70686cb0daa1b6409c8f0704c60a5412787750c613c1e941852d0a5e193416c81d52452027c0678f4b0d3243ec59e8fc307c2455a192c6fb06f60a6c1df83c303da4cfc78385e9064a05646bac0251ae90c967ca8943276d022614a82b70576093c192808906d10ae63ba9351057218ca7e6d3271c350a2e093828a9f7b4b5c96d4cef8cf243c256acad50b3229422efcb3f0b3233ba1d7cae124f22a8a145c7db028625a41d78231063e0a2c3d5873b0bbe14943a44fb98cf247b27dbcb1924f2309a13ed3bb18c909ae29e827d04d53eb66de8dbb0d0e47b251aca350f7228aa7c8c15b244214bc29c4f85a5ea35f27bfccab0b322cc27bccb3117322c0c5ab82fd16893d9e30580b8989f2c542cc8c4e9e6b0f5c1ad8a029e632e1c2cb8d9a9e4b117433992831c1a)))) (q (q (ReplayFast.packedGroup 6 0x1c0443c846b067e0e3414588810bca1a0411391a9219a193ca16867f0416295a340c5e506a238bc3808879067e0e3414585dd0d022c3433dc4650cf51a062f283511c5e1c0443c833f071a11ac14585dd110219fc232867b0a222c6a33dc87b0fa221e48e290e6851723ec58b8b6f14a6423c14584a08bcb0d44717870110f20cfc1c687db12e50e361c68b62867f399419f44419b9240bc2f2889a871b20a43ed8b5514aa2e4c5b8847507ce0e3219fc351067e18c422085990cdb165c64c44419dbe089c5928b2d16562c8433d886b08ea11048714631867e18c47e1459f8b3e2d32318c33f0cda11ac1a88e2f0e0221e43ed887b0fca18c459e466d844e2e14866433f88d60d4419f83e50a2238bc38088810ea2211c76f848b0cda31cc9a18c768cdb38bc38088810ea222143ff85970b4e4d0c65045a7976e2a244e28cb489172cc4592806b16590f965978a8b18ea0f8e100940b18c50cfe23583510916144419f42fd94c20bf454b433f9c5e3b7c2d3833f07c6177438088810ea24d0c68e868721dd0f8e75f8d3c867f38bc38088790fb621ec3f285970c6219b419f870111021d449a18ad0867f38bc380887b0b2e3b7c44287ff11061d4c440875110aa47e41008ebb081a05ec1f283e3067e3eb444287ff1102211c03585cd17b90cfe51187b911c64d0c5e5833f05be1e0494e84e3178d19b6717870110f21f6c43d87e50c622cd22d3c5a716a636dc5ab45a79c5e1c0444085a70cda19fe3a888470cee01ac9368af68cdb1c0443d87e51ef1169e7dc8b948917144424545278aa6048c290853c891711ac1a88e2f0e0222143ff88810ea23b7c24585270b4e4f5c1008bc90b9a34022d3c55115d1149e44088471a3634ec69a89db1a7d122e38088850ffe21e441488810ea221ec8fc8b551732295447f890117262dc45c68b010b9a1a0492885d721d211d40a1942711c6094c12c81fd0aa619fc293446b88d619b41ae848b0b4e09c43278edb0619122e1a88e2f0e0221ec8fc894b139e089c8668b851192122c2ec8eb3089628343498fc2941b480c7fe49cf8a2211aa4b9c973118e29445b68b51283e2cfa4b9cb0f16162904a0f8b08929711ac13683d906a234e41ae87ad0cda489c186468f96d62a7482544d18cda09b41ae83d9061a37ec1fb84d10015082e5ab820b170d11ae23589cf04e20d44717870110f220a44408847141a1a3c4a585dd141e321c63b8c0d16623254546847521de3aec94787231f55252e6058a89165a4e44630468f8e0221ec3e889730d1e0db44a586af08ca47124a5cae712222e52347c2dd129a30a44a5868e92e709c4380887923d622044238a0f12e63eda507c5dd1a8219dc34882c10c2a0cec1818281244d283671787011102211c58c8973190a2cbc6598cb71516324c23a928f0d820be24b9c645094111ae4e7845b84e225cc1ec86ed08b611ac30583968ddb0f6475386ed02722252504ccb1195a32bc0358c8e93b7175c8c948c99192420c7cf8d2a939f0d4437f91288883112c24884410a6d26fe6c582ef1b1926ee5c68ae11a6a4f5c67b49af824622524bbc6d91fe5250e3278ee08887038c22149338e5e1ea208cc3b302311ce60328738925b018471f4929806e2822488c6e526a5156e0b9855a91db03b4765486f8aea3fba376c97310dd01ae376806a91d347e44c585d91d662ec45d5844b0dc64eea1d7c3af15c50a2e02187db06da27bc14548e3889a176c2f748c996a229441058b8086a30d4432691a88d2719ec2cc8efa8cf72ca41058a42891744545398f4d16250d4605586ff0c0a0d4424591a90c8e190416491530792232409f914889173b5c288848b06a21bfc16480ab0c0a1c1c44287ff0d26232409f8cb1176a2a1c63889c5165504fe38388850ffe22043a8887b10aa47e44c58a231d661ee412a8bbb175a296c57789111762096c226867b24a23aec100812b027d232638388850ffe21ec3e888790dca128485d88c7119204ac0e08ae31546173453048c980861f6c1b689ef14a22db4405828a918f1c1c43d87d123f217644768eb28d271c1c44287ff0d26200e5ff8c0d173e29a44e28b068d271a4c4018ebf1851200e8298fb914f11a4e5858fb916350f26383887b0fa20f22245c0ab16320d44383887b0fa23b5c1e4c3c9131645d45c643c9a2ee2c021a8ce6f01560d4411390cd0e0e21ec43c888523f21f443f287db0ffe122c09191530d260f248bc8eb28d2741ac6c28ca919e234bca0f8ad88917454c2508e53163e166462e435186a2191c8d4435181560d44091848b0942394c401448b8b86487c38388850ffe21ec3f283f7230a0c9c2cb8c13184200cc60243519192122c1a843c998be09445a4902d15623f9482283c9247226ea245ce6f0dbe1a4c7c78fe109151a4e383887b23f2231a1a8c0ab0d261c1c43c882906a123260558e6f0e0e21ec8fc8b19243e231c60b8c0914ea2c549eb8c24918f19cc9618eb304a2112c29e937d0daa1b642969077015e03bc45e8295258a0ad209fcc1b27920c5409f47939e862c52349d07f163118e655883e71f72122a1a8c3510256165c56744799632128463a8a8b08f22cba115c92502720d6c11545e3803a02bc02c9076899f4aac617435194aa2cbc5b8925316f50d0e1008e9e85b70c34185835105b508ae136879327e2) (q (ReplayFast.packedGroup 6 0x4694019407b80f602ac01980b5018a479c43d91f90b42112c75991e710f61f948f68687066903160558033018a34cc8598d20816b02d40fb863909a2232482541f7818a00ca05ac6e50e0222043a880ab016a34cc66a84d1268634da05ac701016a00ca0a0c007001501ee01986e50e0222143ff887b0fa201ec062841d162a0d0c53a40c58dca1c0405ac87b23f202d203dc6e50e0221ec3e891f9006601ec5358aa306da17644ec8eb280f71b94380887b0fa247e403d80b5a5723aca03dcc251d262d42019c0b5018a00cc0fb807b15160f8c597407b806640b403d81f7006602d41a8850b1c5e1c0444087511dc605045d988a50a1a3dfa0a0c3d905ba38bc380887b23f23acc2258a23008e094424b88850ffe220c3a988810d262254339840d0812048c19d8315109619dc7b9817d0a1a2a3203dc1f7006602d424b83511c5e1c0444287ff11061d4c440884710f61f4403d8c09165625b45438c8f195a080475d812b23e20de4206817d071e05dc18a80390282285a03dc1f7006602d424b83511c5e1c0444287ff10f647e45118eb3008e112c29b853f235214bc09d8f250cae012c02888031ebe3f1c4c5895507de01ea0fbc0331642165c6364033816a00cc062c653235100ce05a83511c5e0314103803301ae2ac4380887b23f23acc2258a23008e21543dc8881108e0de4143849711061d4c29f8f91024636dc0ff81f704bb165c54f41ff948e2d5c0a1825c81af2d2c2cb8d12806700cc1a880b5018a081c71781ff06ee1c0444087511f220fa42cb8acb1f22050c10080d7207207140dd835512ba3e5c2ae903287d32bf452888a502862e3c12ec65720f908262cb8a9483ff1c04440875103fe14341f441ff8e0221ec8fc8eb3089617742a941fd961e165c61c4179987a2db47498abe80670d4405a80c5040e122c717870111061d4c1ec826d1d4e056c01981fd03fe2d4455181431d1e09b41ec838709a217dc8218d3702463504348825d02f107fe13683d9092e38bc380887b10aa47e45118eb30f72112c023820903fe291c2cc8aa083ff1c04440884706f20a1c441875310f220a423d89af03ef050c06b817903ee07fc50b447b8b3e2d3a104d1f91d66112c2ee8e2f09a214dc29093f31b6e331a0fecb4b03fa166468a41fd89a236dc68e403384da0f6471787011102211c14388850ffe21ec3f2803306f20ddc0fe86731e262a5a0fecea702b61c0444187530286125c2fb90430246035c0bc820103fa082401c88f7142d0dde717837686f31774344847b0c250dde380887b23f2288c7598047089621543dc85dd092e14dc29f852102464fcc357837906ee12842d3ca950b2e2912019ce2f0e0221e48f5887b0b4e1c0444287ff10f61f9434785990b2e00cc66d42878bba1a2c14345a78bba47e471784d1137e3acc22585538a6e14849f9852799b2165c59c448b9e4a02d2103c9bb018a175c1a88e2f0e0221ec435844b0a6e14849f98cc4818b02d41a88e2f0e0221e43ed80c5040e2d4c2cb8d22840f1c0424588790fb6081c380887b23f2288c2ec8eb3008e112c47d84970e0221ec29b853f0a42048c438837906ee128452985971599128638088830ea621e4414814301ae154c0bc8209085624b2245cd1916de414c56044798b32360a062c0c51a7511ce647898b176111ae33e926c87d32f744528d8c867f42ec1c6926685174984248420795be362ca0f8cf4818b363c572941f19f902d61a88e2f0e022204423887b0fa211ac19f80c5040e0a2c05a8c6917fe29f45d68c7318d604ac4c5806b071e31c463b82510793119409fc64f0c0502d61a8833f08d6031471787011102211c10380b5180231ec53f895f1906256c1f440b586a20cfc23580c51c5e1c044408847040e04fc05a864f235102d62cc80b5150e296c4c58a68816b38bc380887b110a1ffc44187531102211c3e882011d76103419d8315079204a4095928f071e47c40be81770d82094403881d9056a0a0423c861708ea11cc4b180b488f32edc4c58cac87931444603413f86a238bc3808881108e11ac19f80c5040e21ec14588850ffe1f4443c88030b4e177409f8465238a4f04717870111021d4463291e3175504fe71787011102211c09f8a08851738bc38088830ea62204423887b0fa22c646598a8b18ea324c642812b251e080423a838f08f205f4360861704a20cec0388f54840f38bc5778b07164a2cb45978b230916262c23a85dd1656185c30986690c9e23549868490818b11ac19f83511c5e1c04440884705160f2431880c50bca307410385990a22308a103cc1f184e01ac61440c58c620d44717870108d60cfc14583c91102211c0628227235243343278ad7040e080455e8aaf00d62b6a062c3511c5e1c04235833f05160f2425080c50a2222043a885271566229455b4527910a1ffc43d87d11d2608042e68c34894318c4145846b067e0d4471783c90a221c0444287ff1102211c29384a10bba19ec53c806b14dd128653b8ae714c61284322c1c10b99149e38088850ffe21e44148881108e21ec3e88e9304021194322867f0b9a310423a81430a4e035a33fcba300d62ea2322cc510b9a2e9a1e4cb190792179684784a1071b0944322428b867e11ac1a88e2f0e0221e41c6828b16162bcc84784a106da4a34128812311362d42145c3511c5e) (ReplayFast.packedGroup 6 0x97c177c01300660bbc372870310f61f9458c836d09620bf42cb81bb287a33a217ec36d0dca12c4091870310f61f947a0825112062e3429c85210daa1b646ad87a717262d0c14a8a3f23c10bbe8088b548027004c8d280330026508c372870310f61f4429585390b42048c22592671cc61e4a0fbc09d01320c2a009c033002607e40fb803300261b9409b853f0896398c177426b8f724bcc3c0831d0f6d07de00981f70dca00cc09b826b0a7e112c73184650a220cd2135c013006604dc17e8441205e119413542fd83ee004c019813705fa03142ef873d24c62fb217ec6e50e0621ec2ec8ce3089614f459e852127e5004e009827984ba00ca009c27900261e4c372870310f61f44933812305df383476f8575166d004e01982790dca1c0c43d91f910f20584009820506ea0bf213cc2ef04f207dc7dc86e50e0621e48f58d8d257e368219acfb917a62e3a177c2790dca07dc381887b0fa217641778fb906433d4c58d42fd9612165c60942798a2209e2177d26724fe3ff213cc1f700660584286827905de313c372870310f61f4493382fd1702070482542fd8b323a8a177c16104f2231c8a9428793d22c3213cc6e50e0621e48f582790026454a13cc2791b0215ec6a342798aea45bc6ae425fa05e09a46ad87f283ef00cc0fb825d8cde40bc23287f3244a356a0fcc1371bb907de0fb8033026e14fc37281f8841314e40c8818d0a5e086c0af42058bb217bc968874883ff17643a641f78dca07dc091853f03f3112c7318ab083ef1b94381887b0fa2499c12f40c5826e2492019c033018a07dc54585790b02324c64285a1090e3a2c2258cb310d632ba0fbc1ff0a821b9406281f7154e1c0c44287ff10f247ac46188c50066295410485c31d3e40a43b692e503f2081427483170b2e16c2104cad90af637ac55a41ff8dca03140fb8aa70e0621e48f58ac3257e2b3a0fbc1ff0066160406286e503ee1c0c44287ff04120d0c5b142098b42112c3728703110a1ffc2438e8b066a21ac1a18b8c83ef031468884870b4234ec74581f683ff00cc2bc80c50dca346c38188850ffe0d0c5b8412d8b2e35ea062c0c5025a290c2cb8a8282f32c942cb8c8a825b00cc06285790b0215fc09681ff234a05e20ffcc8d1d1631fa096c033018a160409685a10896330c6f58c80825b15e42c0857f025a05e62858c7a825b32946468c7f090e16848098ca6818b00cc09680c5234a07fc732817883ff1b94381887b0fa2118429b8dd9022a14b40ff902f050d05e60bc81fd9e8209440c4417994de15d453640c5825a031437281790e0621ec8fc87e503fa14ac29b844b1d660bf20fec12d00660824019812d0a1607f20ffce0d0246499c5384179825a0974523412d825a4694019817903fe35a401985790afe04b40bc81ff0a1609e2143c321088109e68d28cda840f34245b54179825a00cc2c08579018a1b9406b8e8b179a1c0c43d87e5257a32e2096c0330b0204b46f58ede825b00cc10381ff0af2149a062c12d08b609e40bc86e50e0621ec43c91f923d603142d0844b1d6614441d740c582f200cc0628209850e1bfc2cb88d70aea2aea062c6e50e0621e48f5827902f204b41ec82ef018a4a0c8fb8731075d03160bc86e5018a0dd410442ef82f21b9452880c506ea291213cc12d08b605e4372803303fa14ac8998ad483fb07f42cc8ac883fb293c2b88a4a82f307f40198581025a1b9413c81ff0e0621e48f5835102f202ac2688cd705de334a1a8c0330b023b7c1a882790dca1c0c44287ff06850d4613c803303fe15e46f58b3884f304b422d82078066160476f8deb006615e43728d17018a0dd465d41fd806615fc2c0857903fa07fc3728703110a1ffc103834316bd081e6f58cda83fb00cc2bf85810af234546f58d0a82f309e423086ec825b00cc0fe817880271b94381887b0fa2499c7a0804310f21f6c1b689ef10aa17643dc8e6304aa04b443881290b2e10bc3a180130a5220242ba845282f31b94381887b23f205e47928a6d0aea29bc2d091a5040d05e6372870310f647e41b684b1024637b429f844b1d6611940bc4287949615d452441798fa21bfc0bc85751e4a247a0fec0330b0215e437286ff0e0621ec3e881fd234a117c49d8e9316b507f6372870310f61f448fc81fd0b4237b422581231d66499c7928c3083fb1b94381887b0fa205e4731844b0a7e048c93381fc825b010c381887b10aa17643dc8e6304aa21c4084842f0e9604b2103c44b1d6629d20ffc6e50e0621e43ed837507be0eb40b58f1e818b1c0c43d85d91cc64b44438407b8402082a019c07b00660f9205ac2c50d0e4a72019c033234a1c1c43d91f90b42112c7598e4a80f701ec05a81ff018a1b9438088810ea21544574905317310316062826d015600cc09e81ff00f602d43728701110a1ffc43c91eb10f61f942d0844b050e19c47898206850f1b9438088850ffe0cd443c91eb10d60a1a19acb9306862b92143cdbd05de36e2103cd0105de33f20ffc07b0dca1c0443d87d123f200cc5538b551d262c640558d3b0b42112c74c8e651a6902d60ff86e50e0221e48f58033016a1cc49748c48816b01ec05a81ff80f6031405586e50e0221ec01981ff04ea0f220ffcd3b23f234d495c8e9883ef404c69a40c58dca01ec380887b0fa200cc20e8b18816b2e14825407b80f6))) (q (ReplayFast.packedGroup 6 0x37b41cd820906fe056c03488cd206905a60098c7907ee179c09b922103ae05a2243c8650a7905a60b48aea88b7219429c44418d2a15f2193c1a5064e48c41398263072a2732193c327073648c481a434b8a66406a193c441064e08f41fb8137044e488484e845b1ff2149c24382271ff24e642db92a909ae0d2a243c22724420fdc7fc92090aae437c243445b88b629ea220c327047a06941fb871b08821fc400986950bd331e41be4327834a1c6ca0885e9047a0fdc09b806f2442461411383f7064e31e41c98a7b25de084c8d482b30b324cb463745e9847a069438d94110bcf004c1c883d90e2e417c09c81310bd221342f39229019e11ca2cfc6952315122e396941088e71a64239447781ba41ca239c09d07ee28e4497899f147a31e471643999d863f3a1c9d3e307da4cc465d437d8cb64a4a0d2c1a5026e2522136ca6314ce205c53041d79e4246120d2c1d70a1606920ebc1a506fa075c131827307260e6447a8c2f03aa50620ebc23d06fa075c158827304c60fdc13681d52312256459e426d847a0fdc0d2837d04da089c0eb839307320ac4156938104c611cc04d9189064e2ef44ac8fbf133a0d044be4473a83230ba1c9c6d9072614e20ebc37d04e6098c0d2823d08e60e640eb847688e70e4c0eb8f0f0c910d2e85790d71ed641bc1a58fd4872f004c8ad437d834a4ad41cb41d787ee122a0d2c37d08e6020406181d704c606922bec5e523150df61be823d019a030c11183f70e8a026c1098a7b114e227c50e88b68a0746ec8aa865d2385066e55f819b15c5128634a801318f237048c543e388ae0f8a245c74501a2033411385bd09163fe477a89591d0a2632245c8bb0b2a22da0ebc1d7072d11de3548c2e86fb11dc1be4487a5523dac8d9849b236d0df61cb8ea70db20df4955900088ef098c13981a58d5206921a5c035036a21d41a5445f81b2031c1b4445b844e488410944479b8246ba11ec77104790cde19b800a847b08f44a743d58b6e0f521f2ce3704590cde34a8007055e0ab44a842ff8cb23e1a11ec337088e0bfc11e83930042117494183e50d961b4436a852d01a228b424a82a524bd111e6f5802087ab43e48d3433792ca08f4131802107aa396c0989419200105a622d8aec81473d8c868816920c90086051833700420f5422f877108e5028e369871300420f549248399055a210c05141658bca370c9fa406982ca4162010c3d5088e1cd4010848b00420f543698397055e2542010c4470e6a00841ea8068888f0d3419bc0211d0e3d9c9dc83d5109e0cdc7b383d51dba196c4d4826300420dec75a844705b243ec34a8e6a866f02ac8ad403f836a00fa090c6b90a2a140c19b84770242037a23dc48726f510e65c885971b450fa616b824e80431dc41ea802108e6030c1f2439f83c60ffa1a8d049013e10e40d2423d93523d9a115c57d10a500861ea822b004226a4924839f10e60df409c81a508ae0d44010c021110e0d941ea83e90d1a4f62010c22b004221cc1f24021847a0fa401085f90bf625447c64021847a0fa439a8e310ee2167c4a8802085ff0a6c250423d87d208ac29b823d10e6396a11ec7350a6e1b2c38686d50da20f543248393026204e41288771145a0a0411e81d505fe25fc150859f20ae11ec4e989df116a275a23dd37b04fa11ea2cfc65b054a12821f4c77107aa0fa4399859f00de1ddc6fa459f87d24b0432a859e87df44a4037c3ef00dd08ae3b8822a8bcb35bc6b641a58c1606921f7caab07dd05b6890816d208d177e54085a91505167e7c383328aff4844500457d9cfa1b0a171d0ed1f5e0b8c8864553a2ca458c24d8f508aa3461c83183a5224514a656185a9159d149e4ee8a4889a3032406c822489430f541bd86fb077e0fcc1bd86fb1c550bfe17f922927c9122e346841e890f3e9c7b8447b919a15dc4fc44739cd2023409c839e88bf1cd44b5445b992e107633c8ea087df0fbc2be856f158d0fbe56e85771b110fa691883e587aa37c21f1c97701710de69588378879316948cc41a5985e0e620cdc19b14c22b7c54b81a522610ebe32d91b086f3361c2d4938286ef037497f4351a61649221a1c6531cb90bf64c18579114d09f64e488b30aea22ba13cc52712f243945c4425f8dbe19e4330419b95c601ac56f41799c6a21343ab40c58f024a7421684e31da500ce50f942b2779004e0098e5f04f2004c01980c5284604dc29f844b205a38344d0886f02f1031606280132059031606285a10896330a062c01304fa097c285851113421b7c062887b23f23acc22588790bb223a41a183210aea066a17bc513016109f636f801304be00cc37f86730bb21c0c73191fd10f6220443c844b04a24df429b86d10daa1b642968d5b20ee09f428582f71342093c28883430aea0bf21a1cc032776316217ec295225109f633985d927b2047413e8c0c85df40bc44d8dc9025e04d43aa425f802607e60fc866d165107e62ca8599164d031638186e308e6487a009c0c5006607e40098b190dca1c0c43d87d1217609441b684b10246226c062c013018a2e342cb8d9e818b031400982ef0dca097c38188850ffe21ec3f291f900660bf409b853f089617d440689990fd10bf6580859717cd097e0098d3504be0bf4019433587da3f3a17ec9b90fd1097e00980c5179e262c58c40c584be0314019425f8066) (q (ReplayFast.packedGroup 6 0x1f943e886df0b2e097c5f385d91cc6112c1ca839b07da4e3470d81bb06c10e6e9dd8b9e872b0fe444087511e5e2f2a12fc3f910f61f948fc898b16321764511825f183230321b4c3af003e0fe443c91eb0dbe0da41ca83ed07362c0470d8b02875f007c28883d5075e0f0c1cb43d58a220e541cd839687870fe443d87e51316166458c92bd180d0ebe1d7859917850ebe4c585b287370fe443d87e513162c6495e8b06872f0e5c2ca859715f50e5e5f1859915f10e56578898b16110da6577898b160d0d462d28b68868b389ca1c8840867321ec44287d10fca1ffc0194337827a0f6a131c21f0e6a022c131400d874a0032194c52d25550c9e21f800b03e20ca436987790d8e0ffc73383c286034cfc06d83f7053645f4733844885fb007c62a406d80a201b216bc2a5285d003618f800c859f395413c42cb81ba4a6a13ec641090509e66f68bfb0a564ed45c1813a84eb08b40c183bc800f0d6c00342738e6a174c11681f10b81098e2be85d2847b167486041a79f0238020cac39313ea11d435b414f832206340f0815e827308c441784f482671b6c12781d48263131c98982ca823f047c95d85668243090416740b982463772034d03d0601007e05c91a1003e0dec05c829b00d2048437c83bf047a3cec05c837b047a1be414d83bf21ba055499f815302722742034c23d0172048437c801f06f60a6c1df90dd02aa4cfc9e293b900d2374429880c3121a24bc4cf8a39044626b2090c0b9234201a40908e810fd1048600f80b90df60dec14d83bf21ba07b49a48023004a116a05cc14f003e0dec09081330dea49ec7cd87f11bd614ac098871b255648c405c4133803e053c09086f706f64ee40d38131026e4d241498133032a0a94387414f84c6048400f86f721a64a1438d8ff12462053a131c01f2606048210ccf310b3216545be41a580de0f52090c1a50a2204820d2c069030e39940348dc10d2a0eba0c3c50b22b505a6061808c829f0dec9428dd10e2e098c13a8273034904868ad8069843201a2055d07700a20b1a034ce650156007c1bd8069047a04840a780270052033406885eb186e3ad20a7d4230a1a1bf4335837b029e04e4098909d058e05a401784570266136c0ca8ec912a21ad4152868d077d05a60188519052605a44ea414fa59a4a146e8871707d61462090c069003e1434090851106f608f455581371ba214e422d86cb266606441518f3b077d0486034851100d2007c28683a1047a0484113814f0136005c0128099018603340468159013d053e1bd845b0262427413c829326921b24131917307d104ce09c813107b1048600f8069026e374412886df02421c0443d91f908a9048609b8dd104c64a1438d92cd026619ac1bd823d03aa14640a7862f0a2a3b340c382a3055a0ac409083bc82d31ad415a40f98672067a04fc5b70f1101a6055801f06f601a437f839701f2098c0b48029013e17ac19b8eb482d314ac29c839504c604c437e837b0b420d4419b878c81f314ac29c813906f608f40ca87171d6a14dc21e85eb05260d1407c82b7096e0ad2034c397064e007c1bd823d00d205a404d809d004a033417e8f3b084a0a949df416980d209cc13181d5099e14e2034c327047a0e5c00f86ff06f6374409c813102d201a4066827d1e7605649b7928282d30a4c1a2934901f20ad415b86cb26ad01a637f801f064e0e5c6e88139032a1c6c11e806905ae196c55580f902d20a5c15f845f06d24b7c0d14397803e0c9c1bd823d026e0e6c12894230a7e14e422586cb10ca3cec1df828111f21b7c2fa8841072e20c42eb8615120e38342cb85e50aea279a1bfc8171dd622d21a2c45f26a24f847f1824e864f02ac00f837b0882098c11e825108e60d1437e852b06fe04c41ca832711f20f8c2d0437f904a14f421e85ea868b1b7c3808345110221e4558875123d60dfa239c44104a21b7c380887b23f21fa422ac8f91c4e0e5a1bfc45506fe33e45c788bf15c511565c58cf515be50346c54441803e08f437f8dd1026e110487d8b3d1f860f8478392890fa64fac6da44418a1644a21ecc7170e3a0f642f580310db614d49be41a590ca22f4412925703490f6638e84571d8e4a9a1cbc8fd0b2e28121c8c6e30dc2362a1bfd31b0cfa49b45e24327864e0d1638092c310f622148fc87ff1c4e36fc67e8bf71fb634ea193c6bb06890b5e22a8c2e84f330bc22b80688413013c29e41a58f1a0e6a00fc01f1326007c288823d072d066e84284da81131684037401f8112117400f4089803e069438d870908e608f40d283d901120dfc2434089847a007c0d283d907220e541bf864d047a04e4098808900d304e4356401f847a0fdc034801f13ea110200fc01f04ea06941ca80690e3608f40cd81d79c2614e20cdc69500260fdc2f4401f84120c9c25080690a4e069c11e81a507b21a547cd92fb08960fdc38d813702d21c347c886dd0bf2075c0cd85fb10824d7c418860306aa0b5c266801f0bbe14a428182791f464af452f46038ba6167400f419b83362b822fdceb31d322b922fcc6b7072629ec2fbc4750bcf15dc8cb457da6763ffa293c4a1034a1c6c70a44a180d211ce11e83f7094101a603481a5072a08f41ec83270916116c1bfc013019e03442394069834a0c9c245823d00d205a4104ce41073505a609b909c80d3004c63c83f702d2) (ReplayFast.packedGroup 6 0xfc1f98572807f0d8c1ad931f03be4e648c490d11ec6453c8808fcb214e03a401f41dfa76a0d9407992350b7e20d42b5849500fd046e02082a906ca00e417f833b0b6e01bc7b191ad20324aa41bc81731d9d027e8fd809e81d71b2c239409f9af2027c7138fbc813f0d847244041808200e41f983f10ae501be34a85b721f2111a020c22d00821d1c62183bc80a741847af83a102ce405c67f81051cf5010601c805326de0a5c116806f0c56027c06d81df03ca1a6c46893b5092a046c15f804105ea01fe265919b235a41949df8e6b0a9a3382020c05301b608b49b782dd11a24ed424a87a503ca072422e9191231245ac7b1919b235a3f2c02080eb062a139403f411ba71e0a94036c06d1ae1027e01c806f07ae4e3c2bf822c80df014c9b7938f045a14e49c5806f01b64ed4265845d09b501be14b857280a708b40f08159023620d4468403985220fcc01c829b00a601bc1b182b3011a006400e815923aa4da2037c053052200e414d83f300de437475b809f0a624bc204fc3830102172c09d92cc80df056400c839a80a700e4037873500a60a441f9809f081e108204fc7351c461bec1e1829b20ae027c15a405380720a6c14883f300de088420992f1042a210c04688990032014a10ac291082600e437d83c3053601bc15a821508220e5210ac41304424bc41f9809f84fe393400c805700a705644b0403985220fcc037873524fa0e841478e2300a603bc01c8363055a0acc04690d11f96006c00c804b05a6056480c8ef70a0a419201cc05300720fcc1f882150cb603ec978405380720fcc1f883a100a60d94390865b09ba449415d8f6321a201949f680e9229e0254263831926ce4d840e681cb20ca079c8534053857a085432d40398e6a388c1f983f108021e14122803901de0a9c15582a300a60d9c6a140539f9643448a7809f22d64194880831100c6073430f40398e6a388c122878505260fcc1f883dd0b8600e402982158a3a350a01cc40105520a848688f6320ca028c88080e90072073410a40538cb60afc051825100a62364136428f80de0a44110927d08260a3c97884110cb61cd46fa428f80de08841478843011a013c29f428f85220fcc1f8806f0e6a104c93e84110526153c8fa828e852301bc39a927d07421ea4148822d06ca0d5c2e98415075207bca0983bd2112084c32d824521a23d8c853809f231241948a780e9021638f2148c06f043a0a4437d829b28264c8c0ac429180de08745b382911086023400c81591e190a46037821d24fa0a441ab860685231cd43d48b6705220ef415a81590056006413f429185260a5c06f8509051f196c15f827f23fe3c5204fc4dd09261a6c8cd84e7236101de1dd801480df49f40378401074201dc0778fc7013e0fc41f98ec1219a03941a386050df60a6c1e1912105220b741ad916906260a3a148c40107420b548a6829126ce1f2c7c987ef22d10d1e037854f2251027e037834722520d9404f4077a4fa01bc03b912906ca027c078c3f107e6153a04fd185045a134491a85bf234e1c8c34e91aa80ef1bec1e1834707e23f441a383f3053644847af84010742131c9b392f70f961d6407890cd00ee405c22480231b8e04ec028809e81e348f411280f122d23e4c7e343478536448437d83c30c0a10041d0918528260d1c3fb81e706b6484c3d790a3086a4532298c08d1132383a1a8c3511f7514a631e870a86a3168c1a8427b8daa09ec0ea43d9903a0f62293c5a50a3113ee2ce84f284cb3ae406f415384ca054a13ac50d04e9116638088810ea24d0a13ac4fb04e90996327909704ee099213ac64f06ca3ab4278869d104645f414b835904ea4bc2132c29b1c76172c9b9826482a7193c77f8ead09e2116413b86fd04ca172c0a9917d078113ee37d912d0c7613ea28cc6e921ee3b0c87244fb85363a2225ec4bd1ca909f632085e11195002632085e1240a0a6c8ae84fb00120d5c34c40098536178437d8641240a18d49a0915d09f609f413284370bfa00249c745038652062472c87f289eb168c6a9443d8df610f2267d30301a2033c06685bd1c1112f6295915f114512de9da926087330e64a04415582aa07949b78e0a894342ac7134015802a495c0ac44878e321c7421344838dee11ce36a86d91459117e326829b0df60064042846326920aec36c910888930e0c087844888b7006450c86d92691115e9a6933688ab193482b444985364372220c05704fd10fe2cc85950ae22da221ed0dd021e4d22212c38124450ffe9f788668613027404c830887d702bc45e43e9843a3c8a1f1d34d27e20efa041c29b02a24cdc8f98e430f42020a1a3c29b0df608b4a09932320550a3e147834681b3036406d869c87b30fec9b743d5813a186a1e1c02b07020a4c9a443afa5063da4706439b81f602321b4c0ef09b50d867a2929484bf46e4307912a8283004c36f83611cc6112c12f83d707f22204339811d028208641eb873523ee14da0a0c3f910f647e41b08a2304a2097c1eb867310aa2204399835f0f8e212c16086750f0212f40a08df486c3007c87d8b1906c2097c1eb83f910f61f4439a8597193e499c0dd81ad23e90d8612f82dd07f221e43ed887b0fca2cbc1b0836917310e5639a91f486d32c641b686df16860fb44c38e4510a20eaa1b0c51121f5097e00f83af06d20fe443c91eb10f6))))) (q (q (q (ReplayFast.packedGroup 6 0x384804909d097244920adc13b022a14da070c1610ece268a01ace0d01dd008e0708023201205c4890402382c200d47a380050096023422e810f02c21684011875d02b505ae40283f481c344840b59046818712a4892400581ea03ec7d78f4701863804002912701f63d1c070811b2241047e96c908a8237127c24e911b224a3ea488e40e18eb61d040618005224e03ec7a380f51f5e040407091128233371c84541179532422a070c1e91c720b7417090ed06624432061c0fb1e8e03fc85e803582ea4482002d121000a446c0809113062e03ec7a3806101ea3ebc01a809101fe42f4070849f24de1d64061912309d2074440040c3818e03240618607247500160809113062e03ec7a3806101ea3ebc01a809101fe42f40708e83023e44742739121093a49bc3ac875b0ec24bb447688010e821f3488c81d103960734891908b208e001487682c305ca0d3a002c11701f603fc06180050322064c0f386fd0766046c3c64005822e030c00285410ac2156423e842910bd001608b80fb01fe031c0618e7502320ee43c6843b0486001208fc54b094e032c21b92330202444c18b80fb1e8e03d47d78035012203fc85e912102ea047c05f90470602138c266911e860307340709314823f03ec7a380ff217a44840ba810122260c5c03080f51f5e024407080c72246172427481d11bbe06d408f908a800f272c15089330d2a001a13dc1ef21bd09d62ec84690d7a0f2a03dc07b14ad002e33886d10d8e1b3c36987171cde250c13885ff0d2a0d1c13a800b09a60c34159834c84eb1b4c3638007267e0fdc18093b084d309a413d87f282a7054c13a4361972e165c6d443578dd219e48e443478c021c5436d431198f205047c7407f80fe41b217fc01f16310bee2778ccc85eb125c2ab40a78036029a156c2f505660a9c1569101224a222c8d842f59eca183c7b182a91e8d0b5601885cb21f90b1e1289400857307c425d42a396ca165c6ac42918c9644ea147c6f30a5109de148828f0572341c1b282a31a8e0b5477f8277058e193c7568bd10eea236216ac2b91a0e0a3c39982f4859b0fb41e5428f96b60a3c6a48d4d0cfa423416a8d4f07f20b346a542d58546351c328924305a90bd615189431a8d0b562cc8d4485730ae466542cd8bba21ec440887910aa211c8f58ea50c261c942c4909481731c0c43d87d101720e3a15cc28f211a0f8415c82cd0e4d0ae61478d490d0e352a151cccb05460ae412b90271a950ae61478d4919960a8c1698d4d05722f42169c3e122710ae64e189c7051e35248468ccb05460ae46a790d301aa31ec33a9029059b225c0198b5a85730f845699025131647bc785874f01da074418e867d21590a8e665836f051e42346a48d070546353c381931d131621ec440825117a21f943a883d723be353487093cb0f8d0a8e665836f051e35243978fed1a9a19f47bd825717a21ea475582388543195411540d39e72034a147d1a1051d0a4600f8c2a851f0a446a6828f0cea353c14bc6df0c6e1c0a148c5111a8a16645ad428f803e30ac8d08d4f051e0a446a392051e8231ea148cd4b0bb23ec2147d1a11a9e352c12883f911021d4414786471e5e3532147cd4f282e351c0a0829b0df64a8c31986d7199d0a0e3758fcd075509b66008257175d05a600b816880671ffc3ec87ed0065082e9b28c1c840729ec8c4407b8416080c03d423f8cf2471a03dc07b1a61008e0f6802284433d747b085911e59000e88c8f5723023f04001918a842b183423d41df847e007c13f41d587ee002a0d2c2571c05049639a812482cb3f74424411b8ab2158412040eb8c3a39b204fd31925da153427290f30d61021654283e7154101fe7d1848080ef15dc1c9406d82ce07847fa4053896e124201fc03f00a6069401f86f708b64ed409d85cb1461014e0d284830a7100fe01f8aab23520aac154829b00822aac11390cd280e014c09193b509222aac8cb8227219a1b7c2db91a7073a35e461d92a108ea4a4466d4053a19a45a47af901700a6079c1da90a3265a0b3201fc03f21a6069201fc06d05360fbc780829b07de1bdc14b804105560aa4152803f276a124403b920921be008c03f80510b960fec1e0407f8046089c33982dd061a0c0c17d88591b8e13dc03f8ff91dea0e743918a2680ff4aa47b08fc9214a223a03bc3ef0dee119c29a807f027500fe15282ab052601dc1f5803e80ef0a4c23389cc80db0a6c1f78f0100da010414d920900ee0f6203fc38324b501b614b829305aa0a6c32d86f705520aac020916d092217ac34a86db0b96119c9e9805102ca154c7e1821906820e5a02ed005057101062818038807f017445e40398072010401c803f010a0eba01fc03f00720a6c03693b500fe0aa422e8d0280ff0a5c1f4828280db14e429f86cb0a5e118c1e18f10807f00e401f808500da121414d85cb087a046a036c039007e01b4153804080db01b401c803f05fe03ac9ab82b704a2046c1f283f300464754042813b264a1b742db915b0e06027c8d6406d807200fc08d80850526075403683b1076e486436d406d845a20d49c782a305564ed42df92351fd601b414b82450a1a125434d807e823702144e6829301d614e201fc039007e1bec14d84550c9a0f0c1ad82bb08be09fa01fc039007e01060759282807f046c02082a105520d6c01c824506ae) (ReplayFast.packedGroup 6 0x151425f9122800b447482386a5013e447c88e80050f0650fc7ce801122461644845800f273642f2008d11d013e447c0028783287e3e74008858f2115004600790bd03ca4b82002c09f223e4474823843109be00440009009020a019c04b802302921ac40ee8f270742448c8459119224a0ac48768043000a131440f873f04661dfc8864005800a026c060809f0efe27ca008d047223a027c88f80012012008c7a38037006a00f400886b2807b3d1c88e803b893a448201ad0470d4a4472008c811102a48b43b180b7269d003e05291210022003c0e880230b9200d410880e5021d00d63cf874109ae000401d90088023000480481bf021d003e0fa809f223e000480491232242003c26f84e3223a449c01e80111e8e00dc93787592632030c88d84a7017e10dc823810b02c500460fa9123013e447c00784df223a000425780350022157c0224011800240240fa8023208e062c08280ef00223eba01ed1210002001424b811b1e8e44940758de30abe00740c5808c806b03843b3400f807a449c890800f02363d1c01a849700be44640e7912303ea027c88f809700020014061911b0ece062c0f780bf11624474886831b00ce4f0c89287cd05620acc87688772225003e01e912700be44640e791212246027c88f809700024024002800f1e8e00dc074926f00c21d6c3af831b0e821e8c458807903d63ebc84581b30ab603ca007c03d224e017c88c80350092003c18a80e3222501268918067223a018c823855f0002184425780459db2379a01ad12303ea000407280ed1f5e444c04c862d03de062c01a400fa24600f489384fd00be44640e7809f223e025c0009009000a4fec9e188010e821f343ce80791f5e0264024800f036602c484582dd03d6037c195876b2225003e0e7809f223e025c400879d26c2201c0118ddf001e170c889923f096a011488d4079839e00048048023037e1324007820f05ba444c2009244807b017c88c81cf2242448c0fa809f223e025c0009009004619d419180c32236044c7d7803d01ca06fc03c80611e8e1d9c0c58611223a019c21890510efa0ab43ce800f22250186030811480f3000480481131f5e06fc07280c32236017c88c8323039e4484891809f223e025c24b80791e8e018424e9361223a24a405f904680f3125c0898faf000240240df80e50186446c02f91190646073c89181f5013e447c04b8005009e02340c58611223a019c9fd91250e820ac403c84c8822b4acc9374113818603ce26b911a808b027c88f842d00024024022845280bf017c052c0010a7d017e891805f1e8e44940f8800509de12ec88682b1056643b488980a52712449a052c233013e447c00090090cba28bc087405fa24607c400284ef09764434890809f223e025c0009009004603a402f849d02364474893854b0c220c742a08def208d017e0748001201200dc89181f1000a13bc25d910d224249bc3ad874109ae3ebc0df80a508860b8c02f911281c70acc89240e1817e062a061c00122f1027e00084cd0a7d01e687682e5222644940009009007a008c1598f4701c6254a02fc2af224900ee4da8fae801f03b42054001801e447400080f2801f000488d912100be170c01184990a6e045400790470a9218244169319013e077408b9122801f000429b81150b42446c21591210932008c41a90bd0b06448c14481811e8e00ec07480e100f10006890805f0b86008c000911d09ae3ebc266911f0186003c7a384c302de1d7c2a285490f46448c82385cf03de42f41838118801f030c000911d099a447c26f84d71f5e448402f85c3004612d40b88843208e42f42a480e5001e09dc0da85650b6a0462061c001223a133488f84df09ae3ebc04880672242125c24e8f47224a05c43b38843208e152408f400181863d1c255843700b20014046818100be135c7d78843217a000409b8e830f76511426a8337241d030e26b8faf018610dc02c80231d0601c42a585bb0df214d43f981a705ba0bf415d82e30c4202741258030818710dc061811502263a0c89284ed10fd043e26b8fae801f073498485490f3a4bb498c847d001e051a085c5410a8e123427c912280bf001402f911d09da03cc22e85bb0a3e191c89240f3865214dc29584ad2249017e1949121004603cc85e805f223614dc24c842b0a56160c087912309fe16e40e481f103d607bc1de908b208e042c2a481470f061e2c40287f502d9017e07990bd2242008c26b84cd1f5e447c218805f02e23d1c24e816f0b0615040b5417183021d9a0b7c49d02e1017e266911f09be135c02f8faf01e642f40339121000a411c2a4816f224a047c24e88991e8d047e85e9047004604bc0c782b1056643b48898e390ed21d9499788ed03ba047c88c416f8a9210c401185830d66448c40884ef0b7a48b40f581dd211503ce890802301e6135c22e8535099a3ebc88f816f108605fc7a3904702e712742a48171832e130a0b7c023000a08940f281e12246482c95440f3a242008c88d85370a5612fc07988352246422c823854702de24fa0b6c45102821612087cde7223a1264087827682d709ec891410f8a8a16dc89140e182d61d6a011c023217a03847a3816d224205cc804883502e200140b081e1021e088c01088de82e3008c85e80e11e8e05b48908173201237ac41a415d803e01040ae40e182c2)) (q (ReplayFast.packedGroup 6 0x18e3288c088093210c07b82090119000e02480030a7214b429783d7044e1c6c2e781a3019a09ba001c0491b9a1c6c38e871707ae0d544ae8227273e04f441a805701aa173c3b3854b0346078c285871b0e3a1c5c9cf93b509964e64288871b0e2e1c749cf805701aa09c41eb81a308960bcc09e938500c6122c71886970005018e03182a5077a05ca031c0570276040c05d8633053605ca024c0490e361c7438b939f01f901260b5871b07ae25741aa80bd044e173c07f84cd034607840f1850b00c6144428583d7027a152c3b38465077a05cc38d83d703464e14245813d0007000c4fa83930d6e01dc9d040038092000a03bca7b00ee27d205dc0bb018a33240a340bb822a044c1b08dc113d633ea031c71b07ae068c09e854b0ece4fc416b830306ba2794232938502e60a6c89491a3214e466c9df9065235a39ac0628063017505ce1648311009105ae05784d70e361c7438b939f01a903f629f85e301a902f6455855d01fa02f2099c01f064104b607185751aed03160b9816b025a15e437185750e0621e48f580c50266142c5ae851106ae0a8a099cb6314aa383409b8123163240845a140c58aea15e42cb80c51aae2b3c706813702462c648108ce8818b165c371870310f621548fc85750af2398c5118047018a0b040998aad0a2e04fc568413382821b8c381887b23f2288c1288575138204cc28581b9185904ce3718e63089614fc09a870310f647e451182510a6e1b5436886cb10f208141b5867326fa358c1498132825b05cc0a0816b025a17640ba85970dbe398c38191fd089621ec43c825102fe160480389c118724eec66c417f84ee145c09f8d7c82eb04b40b98175003e2c3a0bac6df0bb2398c381844b10f621e49dd8b3882e705cc0ba811716d905d62cb81171aed05ce0b9816b0aea05d42cb811701c6145c09f8da082eb05d44788b5d06862dda0bac11701c6145c5c785a9259d05ce0b5812d0af215d40b98597171a097452a41738a16355a096c12d16e105be27d90c082db4ef459e416b82d610fc10385751dca3e9487d86790a1a08620b5c5c521f6081c2ba839d027e14341bc40aba2da02aa0b1c01f22a50556295823a80b7016c17e4149805600946b14147a17247648ed91d11c3e2084270403f8dee1bfc9d48f010ca200fc389870c823f144459e40bf8dca3cfa002c0bf0ce6001408f8007800e387208fd30307ed001628880bf12663e6c396811f0c96155c9818a7b000a460472386790b3d047e728820281ab056c29f40bf8e5a02fc3f88a5e817f00142888a670e5a122c7188a6314b602fc42087cf1d32112c897853e817f20c44ed4005956a00142f6801f14e203a405f8a9b023e194406a82a30f6649ec55986c90d0e0d4c4c040d586da0f9c33c882705060b1c93540bf823e44d4002c11f000a02fc4e582a112662acc8e782a2817f047c45488ad003e29c407185d9153602fc12d825501aa0a8c0848a7f149216649818aae821319e41f3927906da1bac44888970fa2215443887ff24ce197c2198109081207046ed40d59536007c5388005023e434c06a8a7f0cea0f9c8148891112e1f443ff92670812070452440bf9536001400f8a71023e02fc15190d301aa46fc53f40bf9536007c53880e30cf22a4478286e9222e09da002c0e3003e29c452e8257000a2a6c8138a90800b007c53880e3000a0a8c05f8a90800b047c4e58ab321a629fc0028a90823f2ae408f82a3027f25a41fc411f949216642888aae823718fc13e411983c6055208bd02f0a05045634a837c8227314c5ce410f80a20bda085c7130979002e389800a81d3038c07293fd01d103ce13c804081d74eac9e082510baa3722074c0e913c6140a074c0e91dae0fe444087510546179435040e98a22434c232813f04a223041fc887b0fa24eac4d540e581c6386432786510c820a8c6448f991905038e5b085971aa5038629587351bda174c5fd92470acd003e0078d0d07423b7c6b5872f01c216746a984f50b523574624827681c333445b083ed24e222443f28385033a354a007c2a319a20f8407180e11ad647bc33e800f1ac903860718cd101ca1cb40708e5081c733441648b6101d2359437985991aba0384926400f9ace03941518679001e038a074c2a32636225c00f8033186103966ae859916c1038e6b5872d278d038615183e101c22f5c1a093dd23ae1fec33e887d1aca0fe43258d6a81c30f8415182dd01c235ac00f91ef18621a1433c931d204a264481040e187c2359c00f864b186235941b786e72636177488288930f1e16346a940df994e0f9c69640d187da1072067c6ef0cfa0f9c97140c3944a2c62060c0c104ae0d0417580c3038a0e3a061c7d10ff2070c2e640c184ae1f041d392590ffa19141c740bf944a095c74840b78dee0dfa052cc4d16fe3a4c651409f87ce44e203ec67d13b649a4350407987ae2c64339822880c735cc23a8d9280c346f48388f6d1fae46e40b991c080bf1a1c58c4049a30a460424e8f56808b033c068869c807b0ca4714403b9daa45b201bc01f181900d67c88f9680470b1413a4011805e007413f400f87c247ba002c5dd0d0e0b141ba82cc8003001400080a51bda152a002c00f217a0004002801103063782008d11d1e8e00ec0009009006e004404f911f223a008c03e4011801e42f488e85412242) (q (ReplayFast.packedGroup 6 0x584022865702d20152025c65702d2012c02ac0dd01b6153a025c2b10cae03bc79b83650f86006c16c808102d20aac353804b07e227da025c22d01f20ef2022c04502c2012a022c04504560d9415f82bd069a415c14a82991e9e015470386290c4a017411686ab03c2059c992888880bb1e1444e821280ab121c1cf938e808b08ac1b2805d057e0ccc15e829300aa005c0228ead04fd01561b2805d057a0ccc1ac8063076a0edc0b08055069a0afc11587330082026c75686b90022121c07f82fb0c1a15b204dc05d06660d643f0406384560d94870822d00c637dc06c86a280ab0ccc1ac822b06ca1ccc28d809b21c2018c02a80d91bed026e04d833306b208ac1b281e30142381c0228dfc81430af40f1829306b20afc334827f002e37f202ec50d00b9026e1b28aff045a37dc283917c80bb058402e80fb1cd101760b080ef045601741b2840122d63f2c8a78f930f921d0471c910080bb091402e409982da454a02bd1a50a221684266805709ae168202bc02d03aa19cc09e920f002637b42d0802d0a56511491b8ef10e261d143398deb005a14ac01e83f718f2045437c8241013500b62958537003e14ac016910b00ae020c6f6405780ae04f46ff8be509f237ac72a848901321c54193934b1ce60c240f883c70c0d02666ff852b0c4e4b1a016c09902a214ac6f586730b4214e4233802c813b0d6c15a402d827a07dc02b86fd0a5615a4758843709f244ec016832726960c141978e7303e2181a016c52b005a05e204dc24d1bad02666f6852b1432168400f8083805a04ea02bc37b07020e0c041867326fa015c76a813b1c09020e04e83810706020c04c89088107027404d838306f602846f6813b1e6a305404182ce81430e041bd8383027a14ac6f58673007a40bc16d923113fe0c2204ec38100ad026e1c0809b00af04f42958673015e4f4c02b82da81371b4c09e91f50ba21c6409e809b0b960c2420d933281370e041bd8029007500b622e802c80fb04f48fa402d805a007c2248278805b00ac012802d114101de8b2918108064322031c099013a026c9df88d912310156116841f0e2e089413280408097012c6f0404f8a7e013c4e6404b8096007c3b380d48093259c18785d2806b02c409e8790801f1cbc3888655003e0124397871124fa003c0318055009249f400780350e5e1fc460187110cb201f4600400f9e06012439787f1001e304402a803507da44e2007c055006a012439787110e1a1b2c03b8651001e303ca01833480ef00d4024807714e2454c05e859d0a322c6203bd27d0e5e1fc44e58077006a012402a8f030142016405dcb0d0b2e30b2050c03500921cbc3f8913907da304202cc161028602ea02ac01f00b20154024803500ee272c39787f124fa30345388143014202ee23a857705ea41d4910902280b301243b8805922a50156024872f0fe2007c620404980aa0122050cf030545015639787110caa028402a80350e5e1c444e587f10cb2194497d80e31b1a11d42f38ae300b236cc2938dbc8143112c02a807724fa02ec7f680a111722eea05dc36d006a175c22580771efa0e2a02ac03500ee012422580bb00aa059474c40558e5e1c443f88651166e1cbc3f8804900aa039c38886590ca202ec34f800f13964bec01a85a908ea179c56540e781ce00d480788910fa201dc39787110fe219449de8cdc81cf00d48078893108a20ac05d867d00921a7c39787110e1a1b744e587f10cb2194497d800f0c3211d414082f90d7e1554746919d0362466205dcf030092112c01a8f8b0e5e1fc44e5804925f6015401a927d01ca44d454385f7191d015602a8049089600d439787110fe249f432880591f16323c8c18ca480ab1cbc388870d0d96196402a82b301ce02ec21340e7806a19f4397870d0dba1b2c38886590292015415982ab01ce0f7439388910fca49f415886c90d9a3fec02c803d049e0b044c38b3c81cf08b405dc8430a71015639787110cb2012402a872f01761a7c38686c701fa135420c4055806a473c39787f124fa012438886510292053c05d836d006a01dc4e58401045a1ea402a88350b6e039c12882a5094239242a840e78cfa1a7c15a82810f5a1a5459e83ed220e3f648ac91710732039a07ec72f0fe249f49048ffe81771cbc3f8927d017a087c2be40498e5e385201ac72f0e1a1b2c29b872f0e221954050844b009200d403b872f0e221c3436e89cb0fe249f432880bb01fa362c6dd85a509e636e207ec0fd08fe3acc5fb40fd90921f6474a825724ce2eda05dcca71b622fbc1b6825702950286397870d0d8e08e2024c72f0e1a1b1c02c85ab0091016607e872f0e221fc410f818f0a020acc13940498e5e1c3436587110cb200d41c386510176012410e8539021e14dc02c813b005639340128fed089603f44e585010e420b64088810317f20284573411197e6028456f41038d8a2e4c2cb8da481771cbc38686cb0a7214dc02c8fed089603f438889cb0f86084c5738adf0d8a2b9201ac01f02c6272c07e8035017503f6397870d0d9614e43f8927d1f221dbc0f780bc806b272c07e816324fa302c7f68c510e5e1c3436585390a6e016458b86dd0fe2040c538813b028615dc08893db2066043c0de8034820705bc58c40fd8e5e272c3f880cd803e30fa05ec21f0e5e174a05dcf03186501de091872f03ad) (ReplayFast.packedGroup 6 0x47e443c80f701e62d8a07bc6df07f221ec8fc88790b2e355c079ceb30bb2112c9dd897881db08d406d80ed0bda07f407440ed8a220a8c072c01f027e2c6206dc0db01ca0e84074816281cb036c07182350026008407286e50e0621ec3e8833f050d039e7a082511dfd036e11a801526b608d40a083f910f221ec00f802d04ee1b8c06d8d610b322d8a06dd1f91d661764143844b27762cf2067cf3514b102ae33782ef1136119405540cd82562a3a05ec07f0126097c8e340b186da1dea049c0b11b16024c4f88268816302c45b7851108f102c605883610bda395c6c1850b018a44a2058c0b12606033a058cc91017e346400f8c3f0162360c0a083610e5a337c5b78033112e1db42ce85d303ea3cf40dd87e28163324405f8d1907ce02c43b69387074502c605f8d19112e1ffc8878b6e812703340588d8b17be095c05f8d19017a02c46c580db003e30fc5ef825721a632446c785d9017e346485f87d10ff21f3c8f592ad0b0e3a7c2e3809281b702c46c58bdf06c2007c4c58c3e81632f7c06780b101b3194492140b186c202c406640cf88f22dba05fc00f019a0d8405f8d8b07f221ec72b8d831e722f7c79a86df19be2b04062939116dd02fe1b0801f187e02c45ef8e570016360a049c9ed0eda0f9c74f902909d2101c07681d1062e024a05ecd91068228cc66f40b1816207f464840b196de11e41fc887b0fa214446c880b12756337a058c3f9110a1ffc1c389f104a20bbc6e48ac10d9e01045b789c51a3102862f080090c8200a49b4405b8482016c220853a81370fb46074097811e0bb200bc0170211025600b924a8127005c2d84091802e1ce2047c0170e75023600b87368113005c0f94081802e4d8203ec0170e7d01b65fd808280c7095c74b90ba80bb2fa44c58da080ab16646ca404b8b2e2e6a022c6eb1c9d00765ce86791735002e1eb800b0249005e0228017003a1ee442b887d107e1c1c75992b90189007600b801d012602540254045802e00740498095008a012e1fc887b0fca0f3c4cb4045802e405402a8017003a100402283f910f61f940444045802e011447d804b0d761b04381887b0fca454400e80952656263a025c097012a1992022c097012a199a00ec017003a1c0c36f8016803b0074025805d10f6007c42a87e5008a1ee4036405d90f60174031899b011e054a031c01f10f61f947ba83210a2221ec3f28f7522a501763f2805d023e266a02ec01f1eea024c9c689308097007402e887b002e05043f2804b12da263c049809507a5012e031887b0fca020402584b300f9020600f8093012a24c41e9893480fb21ec3f28f751679018e43d8855012e02543318017028221ec3e887bf012202544b88a29124e007c58c9267071a0ba202ec01710f6215402e87b900c6262c17f4063803a21ec3f2805d00c621ec02e91f900fa21543dc87e500db01b458c407d8096023c0498097279e0dec4d4928b04ce094471385f111f6175437d86db00fa4314850407d8df64c94222803080c717b40498091012a245c7ba890f279e26a494581df1f66424c9578dc680bb007c43d805d00c62c6443d87e500db3dd44cb406390aa005c04a8d41106e508447d405d8fca007c022cf77128d0076022891b12f6007c00e4055802e025c04a87b107f10116022801700aa1c0c371802d13490156036838712ae005c05f87e70141011643d87e5003e028200bc045002e01542cb89a6808b01740318017008a1664491404580ba018c022807d132624aa03ec05d00c6011498189132342027c47d405d808a024404a8081008a017404d899314410176022807d00ba024404a808185ce1f1443691a108d623ea02ec08100ba024404a84c081034c0c4c9897480fb007c022807d003e0114498801f2342264c47d80cf129901f69819152802f023402a88e100c6233c0228091012a005c395890505ce1ef49af8080802f01541c380630096005c38f4063813601f4031859713f5028649b8f7512f5018e03e806310b61fb42cb8055012602544d383cf1311018e022872d012e0254050866700c6025c04a86630cce28d447d86f30c864932050c597141501f604d88f300fa20cc050407d808a1cb4477804b0126025c2c9807d11cd02863f58080813716642ca88ee811b007c4694089812602544cd83cf1379020602a8093012a23741e788e0803b24dc0498095003a3fdc12b812304a2226c4d8406d803e24da031c28f11f5017692186550ca228aa02ac00f0089012e1968348808b242c2cb8a12803b369c7ba40178cde202a00ac98b02c5004600b8161008a007400880150a22012c29580150a7a191c91a840502322802025c16100d9005e0228f4f02c200740088015002e08740b3834d1bda057200bcf4f02c2011400e8011002a48d426881670a2a067a00ac34d002e0054323864f06ca18ac0538441056a0a7c28884d0802f0d34323865701e6005c67340158cd6105a008c01d008a191c32783650e660584711822d0022029c22082b52286084a008c34d02c221740f6804b076a0ecc1dc82b5002a00442958120809707b40ab802b00321e14409401d808a195c1b2816100960074116805510d24e8a02ac1690f86006c027401d80aa011415580010cae058407782b1001e0d9407b8899011a00747c4851101121a9c7e390ff232e45a409c91aa80ab)))) (q (q (ReplayFast.packedGroup 6 0x7c8a983f906722cf2020cfe9003e452c020825122b64eac3e887f90f9e47ac73f93470b923e82020d15b0312166400983f910f247ac5bb801515f200b49d68b688027002402381411935002e10c80091f86002c2cc8b3b07c2004c5bf91a122722de2009c00b0b322cec1f080951f6a1e5c5bc8b6927d215ec003896f0012004a005c009003e347c8a98b75167a002c6ce833907f1002e6cd80f92342365a004c00f00120fe443d88790dbe1f44031800b00aa01045f1898b1b2a11948e280eb1679010602080a1001e04fc004404180aa002c02080550016003c004851100b90286050805500160102050c0550016003c0048be71316367a02ac01f1632007c6098055001e00240058ba522a60b1428580cd07f221ec42a9241188e1bec43c91eb0d3e481c795859d188a0384050400b816e02ec067800b015602942ce800f0186002205bc0bb019e003c00486df07f221e443d80db016e33ac6d580c51e11036e28880aa819f02ac00f80cd8a220c82005c00b0155030e6728b772042430406640bb8156003c00483f911021d4400f86731e5e1e6458c8b7b19d228440d640ab814a018c007800907f222043a880ab1b3602ec39186a081770fe443c91eb0dbe386c6cc40ab80c627f402a80f10c55029600780091e160f74315800f00123c2c1ee8063015602946cc40ab801e002478583dd00c60fe443c91eb240e366c052c7350f51018e007800907f2220c41e85c30156029406280bb1e163e941ee842300c502ee05585c30b320d42052c5c3003e02940209152814b170c0078009003e02ec1cb85c3001e029400440bb974a005462240b7805a0152055c5c3003e454c2e1800f001201540168397008202964c580688083003c00486df003e02e412880aa8013007c00483d722b601041af8a0301b501068ad80091e6a36bc8ad8ced00120f5c5bf801f189a296409593bd0faa19cc0058da3023a36b2004c0bb17d6456c285869f142a007c62680551b5a19e4020800919da24f46d140418d3e1a541678ec5008246c412e865a8137142c0034055801e015404d8187000d026e04d8055001e02dc6d1801f01860f5c6d68673023a1f5405280cf22b5030e007809b00aa02dc6d18beb003e313412b8ca30dd60db45bf8ced07da205c79c904d26c61f74227844d037a06ec0cc83ab028a402a05bc09b00aa003c00f8ca304ba296405287cf23d63b5c1b0833519d9015602a801f016e030c0fe915281872c9c2cc8c98816f015400f80c3000e02dc58880d383fa2c9a061cdd908c23a2c0c48f1d04c6056a05bc0550dbe007c05b8c05234a322c62d85752722097454140b780aa007c0fe91a51872304c2ba92f507da29c411e888c80ab050400f8c4519362ddc02a85991f063654091812b038237b4565812d043e433202acb770a16015204dc00f016e026c6d781411b41026e05b809b0282144481b8d94813702dc04d800f003e368c06980c31e6a036e0088a5881a7003c5f58ca306da4a346d640c3801e456a05bc00f016e02ee6d7851122b502de04d80b703fa328205bc09b0a22039c0fc409b803e312c00f851122a5025659d8b7527d62932031d0fb0cf20862023c3a1002501166d8801517dd005e34393ae800f007c06d800f008a001c68780bb01b6005c3968007008e1b2c36e86f70a72320c09183e724ce1f3c3e891eb0ff21ca402fd3390811011e06d81ab002f005c022d1a101b5005e0038d5f000e16546aa4007808a018c02f801701b6007c5d08c0121a60a8c003820b227101160318045003e303a022c11701b6038c4c985d707da1b9c151867d066a205c47280451122019414293f31f1610bc08680470129018e06d899300c625e41f6836d0dce181415183351122224c8fc87d10fbe4ef41d681230136036c48a853f0ca2112c74c80e281370e8406d8ded04ee003c1fb828b0b6e46d2031c06301860a8a031c05f01b6018c5d793ff00be018c1698bbe80c7018c4d08e3101b5018e06d872d0e5e26cc0168277135626dc07c918316bd017e04d80630546017c06d80e91b8a095c1b5836f016e315a04dc01f00c60a8c33e805f0dce036c6008c0f013649f460e409b86824dfa031c05f01b6007c8698c0100c60dbc62b406381b6434c00f82dd022e038c1368c010bae1b9c031838880bf017c08b80e30bae007c37380db01860a8c33e92551272307404d8c0f1d0e39c440b8375008a09dc448825904a621c4086852523f2025474c40c39326036a031c7d50f9e1d2441d852117b2069202fc01f022e038c2eb806300be045c07185d700c6007c1f386e720523ba41a2889105be1f944c38c0e802f19cc07980e301da005c00f8c1d181e2e841f080d305460d0420387f910aa030a079c71d01b61c5470882a301da005c38c801f183a303c5d08b19058a0d0426c8e611801005e00b80f281a71c7438a8e1701b5005e33980ed002e2f34688928d06de32e200bc71501b61c7400b8e170545005e33980d3123a2f6c2ec867901ee2ebc1b6801681ef19cc0698af50b3203da07cd31b0066225a069c0d304ae0d045198a1a81ef036c9818bd4802f49e41f3926b01ee224444b825b04aa1f443ff90a9002d03de93c93271be503ce33780e281db003c06dc235003e036c0768b1907f222043a88f2f0a220a8a076c23501da038c36f83f910f6) (q (ReplayFast.packedGroup 6 0x165c01680171615005600f80090282005403c8320802b0f5c339835b061203c48704009801200541cb40098a2200241fc887b23f221e400f803306421b7c02385d91d66112c9dd8bca808f00245fe8033801204fc5e480e502820fe443d87d12756096c00493bd0fca47e443c83a10dbe00cc028804700a501461fc887b10aa19e496792f30b120012023c29b000204c41e88de9020e0242004c3f910f63ce40238051003e0022028c3f910f63ce4099404787f221ec79c82970265011650f8fa10b160012019c5db1ba64f0200bcb0918fa2c3a005c00b25061b2c93a400b803e002c00b850b0066061a020cb3d24e23292005c66f0016117429b8e0d01aa1b5475e400b9c1a048c28580171bd6061c020800b2642483425840419c1a04dc285915280332ccc3788b72802f117400b937d0082007c22e804500320352022c01f1c1a117400b813b00a2066a020c08b1c1a04d40978d630a6e0ca428790770b960a4c36a931f258a09bc15a4017802e4ea40c340179bd603148d486730e32142c335866f0e3a37ac3268041008e016400a80451b7236f400b901c808b005434a83f910f247ac0628045002e46aa022c0bf008a33bc6dd405987f221e48f5805300ba016405f405d87f221e48f5805d0cee407202ecbe117e21694757405397ee3e645fe4047808219ac339850b1bd6193400f866f08ba011c0298b1917ee2fd44f08bc880a737ac33786730cd6142c1fc887923d6014c0498059808a33bc5fc405380163e645f8404787f221e443d80150722011c6998c251a6a17749dd8cc0808f00541c883f911021d4443c887b008e014c8f18dba80a717744528321277633e2023c01507f222043a891e31b790106326850b0cd64ea46f5806e8067050403440138b2e0012005c5950009002633c8b18800b011c029803300b2328c1b68009008236bc5bf8013001636b40028da3018217645f580571afe1bc402e812324ce33b43e883df04921fe4a20405d8a7214fc290844b0e99001612e800480b3010401980531b5e285400980051ac610946bf86e91b5a33b41f0841c80a7004c00593030082014c6508b27008e468464e80f918b5014e005872d008e004c029805587ce1f3c3e891eb0ff2017c3b64053a4ce048c0294047803e002c0198c4d26063014020801300aa490a009c009001600cc694924323420172002c013000a2b2c005803301b22962002c013000a2b44020c5110015001600f8009002629c454f80330016296452680c10a160012019c3f9110a0024009805900661b7c020814107f221ec02c8f3900c645ec128806b10f2358c0238af9052600045e08f390fca1f448fc836f277a278410281bb10a20f42023c0090dbe01041fc887b00b247e443c804706de081469283f906722dea023c0730082002400586df02820fe443d80591e72018c8bd825100d6358c12d82550fa247e40238b3b197a2614094833d0a160a4c003800111c6025a039c00b00121b7c02083f910f6016479c806322f609440358d63005606bc37f8057110a1ffc0628073167632f420681b7214501ce02083f9110a1ffc43d87d123f221e436f800906de4ef41028b7b1a4a0704206406b92420f5419d822e80672a7c52680330b4d018e031800b0a2233aa031c05900820fe443d87d127560dbc8fc88790dbe08140048d25110a1ffc43d87e5268e4f74059932a80b3002c00f80590a22312a02cc0410282007c4a0801314e2002c6b183810dfe00247cc8c470df60a7402c80571826002400f8c21163203147834059803e0024610814107f222143ff8ba5242e0f741df4041803e004c0208c4504ba29c2020c6df002601045268b7705de094405c404180821b7c009846507f221ec43c87d1238a03ac12e85a680830fe444280091a4200cc67240138016026c00980410012018c694820100b204ac79e8cec80c7004c02c812b0dbe1604031806b0402400c43090310e0a24449c8928f062a21ec43c888306e20dcc3cd88290ea605ec0be8177042e01cc03a81d9038e06a43ca9311265e01f4044814d08de16bc7d5406b80161b7c0048d210a22349c8018251282e348c22c8d2480c7160436f801300b204ac00483f9252221ec44191f90f361f4479c8fc50ea604a4719825b00c6080465e406382f605f40bb806311c601f2031c7690f2a1a0c0e381d30351016600f8c13003e004c0048c210082313436f85810e0a22143ff9414802701045bf86df003e1604382887b0fa22c440b080131bda16845fd812301060162009c00b00c6170c0208b7f0dbe007c2c0870510f647e44758b110026046c5bb917b11c6095412d8b3b2522166c093808c80c701045bf858100c62da45bf8b790dbe1c144408847001614445be806b16f5004e00f8b1101a6004a031c04116fe1b7c00f85810e0a21ec3e88b11092e05846f68279024601669338b268083002c7cd804116d215dc24b80590aae4e845bc40598916002a029c72d03ad010602c800b00821cb424b801f02c2122c3f880532606459c64585f7193901660058041025600242458d2300ba1e1c7808d1300b231b202ec0091a46002c39686551c62349c6368863066a32f2020c0412606002a020c01f008230e42bb8161180a050c7c8906080ab312c325809f188d01067cd800b8082264c005404180123f0c0208d9d16ea) (ReplayFast.packedGroup 6 0x1654057400f81f6006c00880ff018e003c04f8ffe801f00cc00d80cb002203d400f802f002a026424780ff018e00ac0138159099a144c004800e803700e400d802f004e172c044829301320efa01cc0c701fe00e40088fff0056057c00f80c900de032c0178033091e144c053800510ba16e4050804100fe015a019c011019600bc246808300764992007c00f006500c60078030807f003c0ca4009807e0022059c00f069502be00780de815b003c1ed40aba2060022042c00f010902a64c98008814b003c29940a3a8360022050c00f14f5027e7808008813b2794004409ba606002204cc00f1bc9025e8208008812b3e6c0044091a4860022046c7110011022e396800881131bdc00440838de6002203ec00f1a5901ee0078d3a80f3003c06b4075801e0fea039c00f07ed01be00783fc80db003c551406b801e2aa2034c00f185101960078aa480c7003c69e4061801e31da02fc70d001101760078d3080b7168c6c04059801e005c8a98d311a5631bc69694050dd619f41b685d70a8639da02bcac500a73d240494051a3420022027c0110aad01360d5800880971964004400f801e0022023d29f044101062d48040808b3d5c8c280250046460497d917e8083168c55e403d80ee0084996403b8c96002201cc655001100ce0518a7b00c100a67af918f0052465a009c81b0fad00460048ded0a56286437a8013003e00442b38ef10275004619480110dea004c0aa800b2276192c37a8329007200440098155001644ec2ce852b143214dc00f927b0246469400780330baa188c1fb844b0076203c11390d900f608fc5c2403b81321f543e7883b23d617bc020403980221bd4009815500161cb492682911891004e7cd86f524f6004c09e812f0a56002c37a85a10ce648c401e87f104c239e426b830a802700e4295801f234a1bd43f8871300b646847cd927b025e002c009923126ea00f40c0824680731bd48d08f9b24f614ac00f800b0026183479985628023007c6f680090b4201b40088e311bfe3c04254810a806b3c6c830802520b900ce6f687730e2602a2018d2fd08ee147a003c4a3000d00b623880068053126c0034025893a001a011c49f000d008624c8006803b15dc003401988ea001a00bc56f000d004e014803a80233a1c2674009802600240258511009d002608b8009002600e400880330032009400f803506de26549468251008e1ba402c841d00620f8400b80448033001412e80110b2e00cc01c8523003a00c41ba80250012176400880190e921f3c01881ff089614fc091813724ce00d200ec04f009a358c015801b005a354401c825d00120ca4012801f0df60e0414e803506de26549468251008e093c8658f350a260b4416a82cb0789004602780050b2e46940048039004a004402b8045008e0f84011851100390046027802d000a165c01c8051004a002c8d280090b42112c6f681230df20084070803506de17cc02385ad002200749174051865200b437c852b1c4900b6016805100a646942d080090896001474c85971082011c01c8839016a0092029c00b000e014401280050b2e014c28c8032805b013c0028597007200b4288804a805b00142cb805110c63d2419a8053005a00c202cc6eb01a100462868021009e3cd40088058807700bc01d4009801210e200cc00900310076004801c80b3002452c40538012426a028c00906c1013e004915a809b0024486404b80122e72023c009160901160048b58807300245a3403580122c72019c00916e500c60048b32804b002402580048013045c1fc887923d621ec3f28025003e00240028ab10b2e1e4c0228b3e804b0014012840108d900961fc88810ea2002408b8511000a165c5c78f2f1719005e1eb835b003e0f5401c87150d8e1b4c18283c307c5005610a8006801300540a083f910f61f4401293ab04a2005c00483f910f647e42f7844b002a21e436f93ba801300142cb83f910f247ac43d87e5001217642eb8b93053602740228b54804b005c002800b000e00540a083f910f220a443d88550fa247e41d0800905ba00b4062802502464e647e2825b04aa331475988e30896165c1c591c511b62ce41b9826b011e16242c787ab250e3eac1468b4109360a6c794402587f221ec00291f900664b34004814107f200b406288790ce614f49be90770d961b6429780af006200b4002859716720a4c7b74017828200241fc887b0fa2005400b8123277a00b40628005070e47e4012803388963acc19240259df246a429b82ab1d6d005e00b80250056013a00bc071002e112c0a0800b000e00241fc8881103200b406284a4802f00243398033009a098400b4033806606bc004814107420fe443d87d1002a002c00380ef008e001401a93f1000208dc02c80c500a20e2c1b9805280a3000400383a1231e428c083805080b34fc4212845680a7463c028c065089a113c04b831322d100d60a0800b001202b405783f910f6001c00a87d123f20e8433982dd006a031402882ab0002019411b8053228e403489f9093089a113c1898107012d014e03281310632131c75987ab11c6113c980808f27be06848514051856e0a4c00b404785e20a9c15980012202464480c90a7229e019411b825b089a041c18c80968067002433992cd20ed005e9be88bc802b050400f8009002a00141fc887923d6))) (q (ReplayFast.packedGroup 5 0x19403680190bae19f41ff86a0800301cc008801301f601442ab8003001a01dc9968007015200042ce9215009a1b2c29b853902e249742a480528003004c07d80510aae000c0068077265a00f400381170152007c00a851f004200041559304800313c42ab8001000900862a480170a8a00648a9921d015e02c2000c0930002183c77689eb00b5007690483cc8027000c05480130afa3ffc904808b2169004e00680071f22004a00ac08b0ba5004e001932d00a2155c03b8025007a045c10980130a92407c78b401381263e2c55f400d820202a400682b3054e0234048809d0e3248fc79984eb002602a40488005241201442ab814902be0052009c76706d1003600180a9001a02449048f33000a3ffc73a8213008246b2006c33b01520aa400990d509ba000c05492091ffe39d410980510aae1e940038045006a000404281d9001a0c7c040820d03f5004e0288557000e000c04585d30b3a15f40248213008a00d400083a51e922a22003c0a900264824018800700a2004402783cd003a32d464a802119550076054920921be0f9c00e4021802e00648cb401d800602a48c290c700fe461c2e48d868027001c02880a9003e022c02f86cb0026314465a836d0a72015494040138116017c3658051012a155c04880070006045c05485370a72174c280844b0246004c6588037192a22e400c8bbb232e0074546857d09ae021c15882b306060ae403b40138152007c190808b00be1b2c29c81231dce001e00180510152007c031806100d20084045809500be155c03c86cb0032465c00e806b0ba614dc29c857d0896048c03892670026001a010c0a900a2018c904805d0022013c03c90df00320f2200dc05900f1000e001801b0136029200dc01b0022000c013804b00a20ddc010803f0089008600180270096210c29c86cb009a029200dc02700960144027800301521ed42758005233216248ca40038006009c02580510152406c3da80950436124c0148023004a006c0108149099a011c002401b80360132011c027009600a402686cb043602a43da818523323d6c011918d029213348ca80050b224a7c84f4021804200947ac402984360254013804b01521ed48d39197005200ac0a480a28057019c025805120c2076c2a68093005a00aa014c027009602a43da91a7108600a40a484cd233e00142c8929f214500ae8308161031a405c15882ab020a4d3c87f80010f0608c4021808e8007009c02580a9003e406c045805f0d961b1c001853709aa02b404b4003804e012c054901b0116017c36386730006025a013c0910152002c059401b8d96061200ac091013e02ac02880bd140e) (q (ReplayFast.packedGroup 2 0x6008800100a202a403c80032412437c002807d002e2512002c0a900064824000807900a2155c0038117003e006433e800d000a03ec28f84f10036474a006c0a9003a000e009808b00be1b7400080070006014400684f300f5004e00380031e9200362ce8014800b000403c80070006045c0288fff0426) (ReplayFast.packedGroup 1 0xb0022000404d80a92462007c00492090112358c00782930702147c1df80dd00e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38728 : (runProg 6 (evenMask 217) (s38728,get4 s38728 0) p38728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s38728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7075,(R u1 Z5 1)⟩,⟨Z770,(R Z4630 u109 109),Z770,Z770⟩,⟨Z1606,Z5315,Z1606,Z1606⟩,⟨(R Z2611 u122 122),(R Z6096 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u84 Z179 84),Z3862,Z7298,(R u84 Z179 84)⟩,⟨Z917,Z4804,Z917,Z917⟩,⟨Z1790,Z5448,Z1790,Z1790⟩,⟨Z2832,Z6408,Z2832,Z2832⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4107 u78 78) u117 117),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1119,(R (R Z4933 u78 78) u117 117),Z1119,Z1119⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5581 u93 93) u117 117),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6720,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z574,(R Z4386 u93 93),(R (R Z7734 u28 28) u92 92),Z574⟩,⟨(R u121 Z1276 121),(R Z5036 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,Z5796,Z2262,Z2262⟩,⟨Z3422,(R (R Z6879 u52 52) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,Z7152,(R u65 Z26 65)⟩,⟨Z804,Z4663,Z804,Z804⟩,⟨(R Z1655 u92 92),(R Z5344 u109 109),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2647,Z6192,Z2647,Z2647⟩⟩,⟨⟨Z247,Z3982,(R (R Z7356 u28 28) u92 92),Z247⟩,⟨(R u84 Z997 84),Z4831,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5485 u109 109),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6480 u108 108),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4224 u109 109),(R (R (R Z7593 u28 28) u92 92) u108 108),Z436⟩,⟨(R u7 Z1148 7),(R Z4953 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5626 u109 109),Z2083,Z2083⟩,⟨(R u63 Z3229 63),(R Z6760 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z618,Z4422,(R (R Z7756 u28 28) u92 92),Z618⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨Z2403,(R Z5825 u109 109),Z2403,Z2403⟩,⟨Z3471,Z6926,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,Z7209,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z4735 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5387,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2696 84),Z6260,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4030,Z7428,(R u7 Z317 7)⟩,⟨Z1023,Z4871,Z1023,Z1023⟩,⟨Z1888,(R Z5515 u93 93),Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R (R Z6560 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z500,(R Z4284 u109 109),Z7637,Z500⟩,⟨Z1197,(R (R Z4974 u78 78) u93 93),Z1197,Z1197⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨Z3322,Z6799,Z3322,Z3322⟩⟩,⟨⟨(R u46 Z665 46),Z4462,(R (R Z7792 u52 52) u108 108),(R u46 Z665 46)⟩,⟨(R Z1390 u92 92),(R (R Z5227 u93 93) u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5864 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3530,(R (R Z6992 u28 28) u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R (R (R Z7253 u28 28) u92 92) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),Z4778,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1752 106),(R Z5426 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6328,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4071 u78 78),Z7468,Z334⟩,⟨Z1079,(R Z4890 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6640 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,Z4334,(R (R Z7683 u52 52) u108 108),Z546⟩,⟨Z1224,(R Z4996 u78 78),Z1224,Z1224⟩,⟨Z2234,(R Z5689 u117 117),Z2234,Z2234⟩,⟨Z3357,(R (R Z6845 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),Z4506,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1557 63),Z5282,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),(R Z6016 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7020 u52 52),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7097 u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z775,(R (R Z4634 u109 109) u117 117),Z775,Z775⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5321,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6112,Z2626,Z2626⟩⟩,⟨⟨(R u84 Z186 84),Z3868,(R Z7305 u52 52),(R u84 Z186 84)⟩,⟨(R Z938 u20 20),Z4808,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,Z5452,Z1805,Z1805⟩,⟨Z2837,Z6424,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z396 1),(R Z4114 u78 78),Z7540,(R u1 Z396 1)⟩,⟨Z1126,(R (R Z4938 u78 78) u93 93),Z1126,Z1126⟩,⟨(R u104 Z2064 104),(R Z5590 u109 109),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6732,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4391 u93 93) u109 109),(R (R (R Z7739 u28 28) u52 52) u92 92),(R Z594 u108 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5040 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),Z5800,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3428,Z6901,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7162,(R u65 Z30 65)⟩,⟨(R Z808 u78 78),(R Z4679 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨Z2657,Z6208,Z2657,Z2657⟩⟩,⟨⟨(R Z270 u38 38),Z4001,(R (R Z7361 u28 28) u92 92),(R Z270 u38 38)⟩,⟨(R u84 Z1003 84),Z4835,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1847,(R Z5490 u117 117),Z1847,Z1847⟩,⟨Z2911,(R (R Z6496 u28 28) u92 92),Z2911,Z2911⟩⟩,⟨⟨Z446,(R Z4240 u117 117),Z7599,Z446⟩,⟨(R u71 Z1163 71),(R Z4959 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2105 u42 42),(R Z5630 u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6766,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R Z4440 u109 109),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z625⟩,⟨Z1361,Z5205,Z1361,Z1361⟩,⟨(R u63 Z2413 63),(R Z5830 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,Z6940,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,Z7220,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z4739 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R (R Z5393 u109 109) u117 117),Z1706,Z1706⟩,⟨Z2700,(R Z6280 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),Z4038,(R (R Z7446 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1044,(R Z4876 u109 109),Z1044,Z1044⟩,⟨Z1897,(R Z5519 u93 93),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6576,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,Z4294,(R (R Z7645 u28 28) u92 92),Z517⟩,⟨(R Z1204 u20 20),(R Z4979 u78 78),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨Z3327,Z6812,Z3327,Z3327⟩⟩,⟨⟨Z705,Z4480,(R Z7804 u108 108),Z705⟩,⟨Z1461,(R (R Z5231 u93 93) u117 117),Z1461,Z1461⟩,⟨Z2461,Z5960,Z2461,Z2461⟩,⟨Z3546,(R (R Z6998 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7258,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4784,Z897,Z897⟩,⟨(R u102 Z1757 102),Z5431,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2809 126),Z6348,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4088 u78 78),(R Z7477 u52 52),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4898 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6660 u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z551,Z4344,(R (R (R Z7693 u28 28) u92 92) u108 108),Z551⟩,⟨Z1232,(R (R Z5021 u78 78) u109 109),Z1232,Z1232⟩,⟨(R Z2239 u108 108),Z5695,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3375,(R Z6852 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4594,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1562 63),(R Z5289 u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2548 121),Z6036,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7037,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R (R Z7128 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z780,(R Z4642 u109 109),Z780,Z780⟩,⟨Z1635,(R Z5331 u93 93),Z1635,Z1635⟩,⟨Z2633,Z6128,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R Z7328 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z4814 u93 93),Z943,Z943⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨Z2848,(R Z6444 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),Z4193,Z7572,(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R (R Z4944 u78 78) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5594 u117 117),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),Z6742,(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4402 u93 93),(R (R (R Z7746 u28 28) u52 52) u92 92),(R (R Z598 u92 92) u108 108)⟩,⟨Z1320,(R Z5045 u78 78),Z1320,Z1320⟩,⟨Z2310,Z5808,Z2310,Z2310⟩,⟨Z3441,(R (R Z6907 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,Z7182,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5357,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R Z6228 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R Z294 u78 78),Z4014,Z7369,(R Z294 u78 78)⟩,⟨(R u84 Z1012 84),Z4843,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1854,Z5496,Z1854,Z1854⟩,⟨(R u104 Z2920 104),Z6512,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u106 Z476 106),Z4255,(R Z7616 u52 52),(R u106 Z476 106)⟩,⟨(R u71 Z1171 71),(R Z4963 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5635,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3304 126),Z6773,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4447,(R (R (R Z7768 u28 28) u52 52) u92 92),(R (R Z651 u93 93) u109 109)⟩,⟨Z1378,Z5213,Z1378,Z1378⟩,⟨Z2423,Z5838,Z2423,Z2423⟩,⟨Z3505,Z6965,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R (R Z7238 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z864,(R Z4745 u78 78),Z864,Z864⟩,⟨(R (R Z1733 u38 38) u42 42),Z5409,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u84 Z2707 84),Z6296,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4056 u78 78),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u71 Z326 71)⟩,⟨Z1050,(R Z4880 u109 109),Z1050,Z1050⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5526 u93 93),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2959 121),(R Z6596 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z529,(R Z4313 u93 93),(R (R Z7651 u28 28) u92 92),Z529⟩,⟨(R u84 Z1209 84),(R Z4985 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2212,(R Z5680 u109 109),Z2212,Z2212⟩,⟨Z3335,(R (R Z6829 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),Z4490,(R (R Z7828 u52 52) u108 108),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5249,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),Z5976,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3564,Z7003,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R Z7263 u52 52),Z141⟩,⟨(R u84 Z903 84),(R Z4791 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,Z5437,Z1768,Z1768⟩,⟨(R u126 Z2816 126),(R (R Z6364 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4092 u78 78) u109 109),Z7495,(R u71 Z362 71)⟩,⟨Z1105,(R (R Z4923 u78 78) u93 93),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5568 u93 93) u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3034 57),(R Z6692 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,(R Z4355 u117 117),Z7704,Z559⟩,⟨(R u57 Z1244 57),(R (R Z5025 u78 78) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,(R Z5702 u117 117),Z2248,Z2248⟩,⟨Z3384,(R Z6861 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),Z4604,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,Z5295,Z1584,Z1584⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6052,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3609,Z7050,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R (R (R Z7135 u28 28) u52 52) u92 92),(R u65 Z21 65)⟩,⟨Z790,Z4654,Z790,Z790⟩,⟨Z1646,(R Z5337 u93 93),Z1646,Z1646⟩,⟨(R Z2638 u52 52),Z6176,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3895,Z7347,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z4822 u93 93) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1820,(R Z5481 u109 109),Z1820,Z1820⟩,⟨(R (R Z2875 u117 117) u127 127),Z6460,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4200 u93 93),(R (R Z7588 u28 28) u92 92),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R (R Z4948 u78 78) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2074 104),Z5620,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3201 126),Z6753,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z605,(R (R Z4408 u93 93) u117 117),(R (R Z7751 u28 28) u92 92),Z605⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5051 u78 78) u117 117),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5819 u109 109) u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3447,Z6919,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R Z7198 u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R Z4716 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R Z5382 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6244,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),Z4022,(R (R Z7393 u52 52) u108 108),(R u7 Z305 7)⟩,⟨(R u84 Z1019 84),Z4847,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 Z1863 104),(R Z5509 u93 93),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2926,(R (R Z6536 u28 28) u92 92),Z2926,Z2926⟩⟩,⟨⟨(R u106 Z486 106),Z4265,(R Z7627 u108 108),(R u106 Z486 106)⟩,⟨Z1177,(R (R Z4970 u78 78) u93 93),Z1177,Z1177⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5641,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4456 u117 117),(R Z7780 u52 52),Z657⟩,⟨Z1386,(R Z5218 u117 117),Z1386,Z1386⟩,⟨(R Z2449 u109 109),(R Z5853 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3522,Z6985,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,(R (R Z7248 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z883,(R Z4749 u78 78),Z883,Z883⟩,⟨(R u102 Z1744 102),(R Z5422 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u84 Z2712 84),(R (R Z6312 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4064 u78 78),(R Z7459 u52 52),(R u71 Z330 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4885 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5551 u93 93) u109 109),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z2963 121),(R Z6616 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z541,Z4320,Z7659,Z541⟩,⟨(R u84 Z1215 84),(R Z4989 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2228,(R Z5684 u109 109),Z2228,Z2228⟩,⟨Z3351,(R (R Z6840 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4498 u117 117),(R (R Z7838 u52 52) u108 108),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5253,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),(R (R Z5992 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7008,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z7282,Z163⟩,⟨Z908,Z4796,Z908,Z908⟩,⟨Z1779,Z5441,Z1779,Z1779⟩,⟨(R u63 Z2827 63),Z6380,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4100 u78 78),(R Z7518 u108 108),(R u71 Z366 71)⟩,⟨Z1113,(R (R Z4929 u78 78) u109 109),Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z5574 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),Z6708,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4362,(R Z7716 u52 52),(R Z570 u28 28)⟩,⟨(R u57 Z1251 57),(R (R Z5031 u78 78) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2252,(R Z5791 u109 109),Z2252,Z2252⟩,⟨Z3390,(R Z6867 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z761,Z4616,Z761,Z761⟩,⟨(R (R Z1602 u93 93) u127 127),Z5304,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2602,Z6068,Z2602,Z2602⟩,⟨Z3615,(R Z7064 u108 108),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7076,(R u1 Z6 1)⟩,⟨Z771,(R Z4631 u109 109),Z771,Z771⟩,⟨Z1614,Z5318,Z1614,Z1614⟩,⟨(R Z2612 u122 122),Z6100,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u84 Z181 84),Z3863,Z7300,(R u84 Z181 84)⟩,⟨Z928,(R Z4805 u109 109),Z928,Z928⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨(R u63 Z2833 63),(R (R Z6412 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z387,(R (R Z4108 u78 78) u117 117),(R (R Z7530 u28 28) u92 92),Z387⟩,⟨Z1123,(R Z4934 u78 78),Z1123,Z1123⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5582 u93 93) u117 117),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6721 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4388 u93 93),(R (R Z7735 u28 28) u92 92),Z577⟩,⟨(R u121 Z1277 121),(R Z5037 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u42 42),Z5797,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,(R Z7154 u108 108),(R u65 Z27 65)⟩,⟨(R Z805 u78 78),Z4664,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1656,Z5345,Z1656,Z1656⟩,⟨Z2651,(R (R Z6196 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z259,Z3986,(R (R (R Z7358 u28 28) u92 92) u108 108),Z259⟩,⟨(R u84 Z999 84),Z4832,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5486 u109 109),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6484,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4227,(R (R Z7594 u28 28) u92 92),Z440⟩,⟨(R u7 Z1149 7),(R Z4954 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5627 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3231 63),Z6761,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z620,Z4434,(R (R (R Z7757 u28 28) u52 52) u92 92),Z620⟩,⟨Z1355,Z5199,Z1355,Z1355⟩,⟨(R u63 Z2404 63),(R Z5826 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,(R Z6928 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R Z7211 u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R Z4736 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5390 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2697,Z6264,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z318 71),(R Z4033 u117 117),Z7438,(R u71 Z318 71)⟩,⟨Z1027,(R Z4872 u117 117),Z1027,Z1027⟩,⟨(R Z1893 u38 38),(R Z5516 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z503,Z4286,(R Z7639 u108 108),Z503⟩,⟨Z1198,(R (R (R Z4975 u78 78) u93 93) u117 117),Z1198,Z1198⟩,⟨Z2190,(R Z5672 u109 109),Z2190,Z2190⟩,⟨Z3323,Z6800,Z3323,Z3323⟩⟩,⟨⟨(R u46 Z667 46),Z4477,(R Z7793 u108 108),(R u46 Z667 46)⟩,⟨(R Z1391 u92 92),(R Z5228 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z5866,Z2454,Z2454⟩,⟨Z3531,(R (R Z6994 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R (R Z7254 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),Z4779,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1753 106),(R (R Z5427 u93 93) u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6336 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4072 u78 78),(R Z7470 u108 108),(R u7 Z335 7)⟩,⟨Z1082,Z4891,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6644,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,Z4335,(R (R Z7689 u28 28) u92 92),Z547⟩,⟨(R u84 Z1225 84),(R (R Z4998 u78 78) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2236 u108 108),Z5691,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3359,(R (R (R Z6846 u28 28) u52 52) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),Z4508,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,(R Z5285 u109 109),Z1558,Z1558⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7024,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7101,(R u1 Z13 1)⟩,⟨Z777,(R (R Z4635 u109 109) u117 117),Z777,Z777⟩,⟨(R (R Z1630 u30 30) u64 64),Z5322,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2629,Z6116,Z2629,Z2629⟩⟩,⟨⟨(R u84 Z187 84),Z3875,(R (R Z7322 u28 28) u92 92),(R u84 Z187 84)⟩,⟨(R Z940 u20 20),(R Z4809 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,(R Z5473 u109 109),Z1808,Z1808⟩,⟨Z2838,Z6428,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),(R Z4115 u78 78),Z7546,(R u1 Z398 1)⟩,⟨Z1127,(R Z4939 u78 78),Z1127,Z1127⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5591,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z3119 u92 92) u122 122),Z6733,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z4392 u93 93) u109 109),(R (R Z7740 u28 28) u92 92),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5042 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2299 46),Z5802,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7167 u108 108),(R u65 Z31 65)⟩,⟨Z809,Z4683,Z809,Z809⟩,⟨(R u1 Z1663 1),Z5354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6212,Z2658,Z2658⟩⟩,⟨⟨(R Z271 u38 38),Z4002,Z7364,(R Z271 u38 38)⟩,⟨(R u84 Z1006 84),Z4840,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1848,Z5491,Z1848,Z1848⟩,⟨(R u104 Z2912 104),Z6500,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z452,Z4243,(R Z7603 u52 52),Z452⟩,⟨(R u71 Z1165 71),(R Z4960 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5632,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3301 126),Z6767,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4442,(R (R (R Z7765 u28 28) u92 92) u108 108),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1363 u28 28),(R Z5208 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2415 63),(R (R Z5832 u109 109) u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z6953,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,Z7221,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z4742 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5394 u109 109),Z1712,Z1712⟩,⟨(R u84 Z2701 84),Z6284,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R (R Z7447 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1046,(R Z4877 u109 109),Z1046,Z1046⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5523 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4301,(R (R Z7646 u28 28) u92 92),Z518⟩,⟨(R Z1205 u20 20),(R Z4982 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,(R Z5676 u117 117),Z2204,Z2204⟩,⟨Z3328,Z6818,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R Z4484 u109 109),(R Z7812 u108 108),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5232 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5964,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3547,(R (R (R Z6999 u28 28) u52 52) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7259,(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z4786,Z899,Z899⟩,⟨(R u106 Z1758 106),Z5434,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6352,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4089 u78 78) u109 109),(R (R Z7484 u52 52) u108 108),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4899 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5563 u93 93) u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6664,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z553,Z4346,(R (R (R Z7695 u28 28) u52 52) u92 92),Z553⟩,⟨Z1235,(R Z5022 u78 78),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z5696,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3376,Z6853,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),Z4596,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1563 63),(R Z5290 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2556 u117 117),Z6040,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,(R (R Z7043 u28 28) u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R Z7130 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z782,(R Z4643 u109 109),Z782,Z782⟩,⟨Z1640,(R (R Z5332 u93 93) u109 109),Z1640,Z1640⟩,⟨(R Z2634 u52 52),Z6136,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R (R Z7333 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R Z4817 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1816,(R Z5477 u117 117),Z1816,Z1816⟩,⟨Z2858,Z6448,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),Z4195,(R (R Z7578 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z4945 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5617 u109 109),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u126 Z3195 126),(R Z6744 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,(R Z4404 u93 93),(R (R Z7747 u28 28) u92 92),Z599⟩,⟨Z1322,(R (R Z5047 u78 78) u117 117),Z1322,Z1322⟩,⟨(R Z2321 u61 61),(R Z5812 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,Z6910,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7184 u108 108),Z35⟩,⟨(R u1 Z817 1),(R Z4709 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1677 1),Z5358,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2662,Z6232,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z302 7),Z4016,Z7377,(R u7 Z302 7)⟩,⟨(R u84 Z1015 84),Z4844,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u104 Z1856 104),(R Z5499 u117 117),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 Z2921 104),Z6524,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z480,Z4256,Z7617,Z480⟩,⟨(R u71 Z1172 71),(R Z4964 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5638,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3305 126),(R (R Z6783 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z653,Z4450,Z7773,Z653⟩,⟨Z1379,Z5215,Z1379,Z1379⟩,⟨Z2432,Z5840,Z2432,Z2432⟩,⟨Z3517,(R (R Z6972 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,Z7241,(R u65 Z67 65)⟩,⟨Z871,(R Z4746 u78 78),Z871,Z871⟩,⟨(R (R Z1734 u38 38) u42 42),Z5415,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2708 84),Z6300,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4059 u78 78),Z7455,(R u71 Z327 71)⟩,⟨(R Z1070 u93 93),(R Z4881 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1957 102),(R Z5527 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2960 121),Z6600,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z535,(R Z4316 u93 93),Z7654,Z535⟩,⟨Z1210,(R Z4986 u78 78),Z1210,Z1210⟩,⟨Z2213,(R Z5681 u109 109),Z2213,Z2213⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4492,(R Z7829 u108 108),(R u7 Z716 7)⟩,⟨(R Z1473 u61 61),(R Z5250 u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5980,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3566,(R Z7005 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z156,Z3837,(R Z7268 u108 108),Z156⟩,⟨(R u84 Z904 84),Z4792,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z5438,Z1771,Z1771⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6368,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4095 u78 78),(R (R Z7502 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1107,(R Z4924 u78 78),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5569 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R (R Z6696 u52 52) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z561,(R Z4356 u117 117),Z7705,Z561⟩,⟨(R u57 Z1245 57),(R Z5027 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2249,(R Z5703 u117 117),Z2249,Z2249⟩,⟨Z3385,Z6863,Z3385,Z3385⟩⟩,⟨⟨Z754,(R Z4608 u117 117),Z754,Z754⟩,⟨Z1585,Z5298,Z1585,Z1585⟩,⟨(R (R Z2585 u54 54) u58 58),Z6056,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,Z7056,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,Z7139,(R u65 Z22 65)⟩,⟨Z791,(R Z4658 u117 117),Z791,Z791⟩,⟨Z1652,(R Z5338 u93 93),Z1652,Z1652⟩,⟨Z2642,Z6180,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3939,(R Z7351 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z4826,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,(R Z5482 u109 109),Z1822,Z1822⟩,⟨(R Z2876 u127 127),Z6464,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4203,(R (R Z7589 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R Z4949 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2075 104),(R Z5621 u117 117),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z3203 126),(R (R Z6754 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z606,(R Z4411 u93 93),(R (R (R Z7752 u28 28) u52 52) u92 92),Z606⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5052 u78 78) u117 117),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5820 u109 109),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3452,Z6920,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7203,(R u1 Z39 1)⟩,⟨(R u1 Z830 1),Z4722,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1694 65),Z5383,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,Z6248,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z306 7),Z4024,Z7405,(R u7 Z306 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4868 u109 109),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1868 u108 108),(R Z5512 u93 93),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2939 57),(R (R Z6544 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4266,(R (R Z7628 u52 52) u108 108),(R Z487 u78 78)⟩,⟨Z1182,(R (R (R Z4971 u78 78) u93 93) u109 109),Z1182,Z1182⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5643 u117 117),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨(R u46 Z659 46),Z4458,(R Z7783 u108 108),(R u46 Z659 46)⟩,⟨Z1387,Z5219,Z1387,Z1387⟩,⟨(R (R Z2450 u109 109) u127 127),Z5854,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3524,Z6986,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R (R Z7249 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z884,Z4769,Z884,Z884⟩,⟨(R u106 Z1746 106),(R (R Z5423 u93 93) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2713,Z6316,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4065 u78 78) u93 93),Z7460,(R u71 Z331 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4886,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5552 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6620,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z543,Z4321,(R Z7663 u108 108),Z543⟩,⟨(R u84 Z1219 84),(R Z4993 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,(R Z5685 u109 109),Z2230,Z2230⟩,⟨Z3352,(R (R Z6841 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4500 u117 117),(R (R Z7849 u52 52) u108 108),(R u7 Z723 7)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5254 u117 117),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u57 Z2515 57),Z5996,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,Z7010,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,(R Z7287 u108 108),(R Z164 u20 20)⟩,⟨Z909,(R Z4799 u93 93),Z909,Z909⟩,⟨Z1782,Z5445,Z1782,Z1782⟩,⟨Z2828,Z6392,Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4103 u78 78),(R (R Z7524 u28 28) u92 92),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1114,(R Z4930 u78 78),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5575 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R Z6712 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4371 u93 93),Z7720,(R Z571 u28 28)⟩,⟨(R u121 Z1265 121),(R (R (R Z5032 u78 78) u109 109) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2259,(R (R Z5792 u109 109) u117 117),Z2259,Z2259⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩,⟨⟨Z762,(R Z4623 u109 109),Z762,Z762⟩,⟨(R (R Z1603 u93 93) u127 127),Z5305,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2605,Z6076,Z2605,Z2605⟩,⟨Z3616,Z7065,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7078 u108 108),(R u1 Z7 1)⟩,⟨Z772,(R Z4632 u109 109),Z772,Z772⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5319 u109 109),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2613,Z6104,Z2613,Z2613⟩⟩,⟨⟨(R u84 Z183 84),Z3864,Z7301,(R u84 Z183 84)⟩,⟨Z932,Z4806,Z932,Z932⟩,⟨Z1794,(R Z5450 u117 117),Z1794,Z1794⟩,⟨(R u63 Z2834 63),Z6416,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4111 u78 78),Z7533,(R u1 Z389 1)⟩,⟨Z1124,(R Z4935 u78 78),Z1124,Z1124⟩,⟨(R u104 Z2061 104),(R Z5584 u93 93),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6725,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R (R Z4389 u93 93) u109 109),(R (R (R Z7737 u28 28) u92 92) u108 108),Z583⟩,⟨(R Z1282 u93 93),(R (R Z5038 u78 78) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2266 u42 42),(R Z5798 u117 117),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7155,(R u65 Z28 65)⟩,⟨(R Z806 u78 78),Z4666,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1657 u92 92),Z5346,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2652,Z6200,Z2652,Z2652⟩⟩,⟨⟨Z268,Z3990,(R (R Z7359 u28 28) u92 92),Z268⟩,⟨(R u84 Z1000 84),Z4833,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5488,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6488 u52 52),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z441,Z4236,(R (R (R Z7595 u28 28) u52 52) u92 92),Z441⟩,⟨(R u71 Z1158 71),(R Z4957 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6762 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4435,(R (R Z7758 u28 28) u92 92),Z621⟩,⟨Z1358,(R Z5200 u109 109),Z1358,Z1358⟩,⟨(R u63 Z2407 63),(R (R Z5828 u109 109) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R Z7213 u52 52),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z4737 u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5391 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2698,Z6268,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z319 71),(R Z4035 u117 117),(R Z7442 u52 52),(R u71 Z319 71)⟩,⟨Z1032,Z4873,Z1032,Z1032⟩,⟨(R Z1894 u38 38),(R (R Z5517 u93 93) u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6568 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z514,Z4290,(R (R Z7643 u28 28) u92 92),Z514⟩,⟨Z1202,(R (R Z4976 u78 78) u93 93),Z1202,Z1202⟩,⟨Z2194,Z5673,Z2194,Z2194⟩,⟨Z3325,Z6805,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z670 46),Z4478,Z7795,(R u46 Z670 46)⟩,⟨(R Z1392 u92 92),(R Z5229 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2455 46),(R Z5869 u117 117),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3534,(R (R Z6995 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R (R (R Z7255 u28 28) u52 52) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R Z4780 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5428 u93 93),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6340,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4086 u78 78),(R Z7475 u108 108),(R u7 Z336 7)⟩,⟨Z1088,(R Z4894 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R Z5560 u93 93) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6648 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z4340 u109 109),(R (R Z7690 u28 28) u92 92),Z548⟩,⟨(R u84 Z1226 84),(R Z4999 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2237 u108 108),Z5693,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3372,(R (R Z6847 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),(R Z4590 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,(R Z5287 u109 109),Z1559,Z1559⟩,⟨(R u121 Z2542 121),(R Z6024 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7026,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R (R Z7108 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z778,(R (R Z4636 u109 109) u117 117),Z778,Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6120,Z2631,Z2631⟩⟩,⟨⟨Z189,Z3880,Z7325,Z189⟩,⟨(R Z941 u20 20),Z4810,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1813,Z5474,Z1813,Z1813⟩,⟨(R u63 Z2839 63),(R Z6436 u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4116 u78 78),(R (R Z7568 u28 28) u92 92),(R u1 Z405 1)⟩,⟨Z1128,(R Z4940 u78 78),Z1128,Z1128⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5592,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z6738 u28 28) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4396 u93 93),(R (R Z7741 u28 28) u92 92),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5043 u78 78) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2300 46),Z5804,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3433,Z6905,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R (R Z7178 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R Z810 u78 78),Z4686,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5355 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,(R Z6220 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u102 Z289 102),Z4003,(R Z7366 u108 108),(R u102 Z289 102)⟩,⟨(R u84 Z1008 84),(R Z4841 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1850 104),Z5494,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 Z2914 104),Z6504,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z462 u42 42),Z4244,(R Z7608 u108 108),(R Z462 u42 42)⟩,⟨(R u71 Z1167 71),(R Z4961 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5633,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),(R (R Z6769 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),Z4444,(R (R (R Z7766 u28 28) u52 52) u92 92),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R Z1364 u28 28),Z5209,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2417 63),(R (R Z5833 u109 109) u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,(R Z6955 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,Z7227,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R (R Z4743 u78 78) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,(R Z5395 u109 109),Z1715,Z1715⟩,⟨(R u84 Z2702 84),(R Z6288 u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z324 71),Z4044,(R (R (R Z7449 u28 28) u92 92) u108 108),(R u71 Z324 71)⟩,⟨Z1047,(R Z4878 u109 109),Z1047,Z1047⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5524 u93 93) u109 109),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2957 121),(R Z6588 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4303,(R (R (R Z7648 u28 28) u92 92) u108 108),Z519⟩,⟨Z1206,(R (R Z4983 u78 78) u109 109),Z1206,Z1206⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨Z3331,(R (R Z6819 u28 28) u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z710 7),Z4486,(R Z7821 u52 52),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5235,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u104 Z2488 104),Z5968,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3550,(R (R Z7000 u28 28) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R Z7261 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),Z4787,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R Z5435 u109 109),Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z6356,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4090 u78 78) u109 109),(R (R Z7491 u28 28) u92 92),(R u7 Z342 7)⟩,⟨Z1103,Z4901,Z1103,Z1103⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5564 u93 93) u109 109),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3032 57),(R Z6668 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z4347,(R (R Z7696 u28 28) u92 92),Z555⟩,⟨(R u57 Z1239 57),(R Z5023 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z5698 u117 117),Z2241,Z2241⟩,⟨Z3378,(R Z6854 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),Z4601,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1566 63),Z5292,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,Z6044,Z2560,Z2560⟩,⟨Z3596,Z7046,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7131 u28 28) u92 92),(R u65 Z19 65)⟩,⟨Z783,(R Z4644 u109 109),Z783,Z783⟩,⟨Z1641,(R Z5333 u93 93),Z1641,Z1641⟩,⟨(R Z2635 u52 52),Z6168,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,Z7334,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4818 u93 93) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1817,Z5478,Z1817,Z1817⟩,⟨(R (R Z2872 u117 117) u127 127),Z6452,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4196,Z7581,(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z4946 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5618,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u126 Z3197 126),Z6745,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z602,(R (R Z4406 u93 93) u117 117),(R (R Z7748 u28 28) u92 92),Z602⟩,⟨Z1331,(R Z5048 u78 78),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5817 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3445,Z6911,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R (R Z7192 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4711 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1678 1),Z5360,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2663,Z6236,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z303 7),(R Z4018 u109 109),Z7387,(R u7 Z303 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4845 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u104 Z1857 104),Z5500,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2923 104),(R Z6528 u52 52),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4259 u93 93),(R Z7619 u108 108),(R u106 Z481 106)⟩,⟨(R u71 Z1174 71),(R (R Z4966 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2171 106),(R Z5639 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3306 126),Z6787,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z654,(R Z4453 u117 117),(R Z7778 u108 108),Z654⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨Z2434,Z5844,Z2434,Z2434⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,Z7242,(R u65 Z68 65)⟩,⟨Z873,(R (R Z4747 u78 78) u117 117),Z873,Z873⟩,⟨(R u106 Z1740 106),(R Z5418 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2710 84),Z6304,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4060 u78 78),(R Z7457 u108 108),(R u71 Z328 71)⟩,⟨(R Z1072 u117 117),Z4883,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5528 u93 93) u117 117),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z2961 121),Z6604,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4318,(R Z7656 u108 108),Z538⟩,⟨Z1212,(R (R Z4987 u78 78) u117 117),Z1212,Z1212⟩,⟨Z2215,(R Z5682 u109 109),Z2215,Z2215⟩,⟨Z3339,(R Z6835 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),Z4494,Z7831,(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z5251,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,Z5984,Z2507,Z2507⟩,⟨Z3568,Z7006,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z159,Z3841,(R Z7274 u108 108),Z159⟩,⟨(R u84 Z905 84),Z4793,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,(R Z5439 u117 117),Z1773,Z1773⟩,⟨Z2825,Z6372,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4096 u78 78),(R Z7508 u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1108,(R Z4925 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5572 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R Z6700 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z564,Z4359,(R Z7708 u108 108),Z564⟩,⟨(R u57 Z1248 57),(R (R Z5029 u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z5789 u109 109),Z2250,Z2250⟩,⟨Z3386,(R Z6865 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z758,Z4610,Z758,Z758⟩,⟨(R Z1600 u93 93),(R Z5299 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6060,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3613,Z7061,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R Z7141 u108 108),(R u65 Z23 65)⟩,⟨Z794,(R Z4660 u117 117),Z794,Z794⟩,⟨(R Z1653 u92 92),Z5340,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2645,Z6184,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3974 u78 78),(R (R Z7353 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z4829,Z958,Z958⟩,⟨Z1827,(R Z5483 u109 109),Z1827,Z1827⟩,⟨(R (R Z2877 u117 117) u127 127),Z6468,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4205,(R (R Z7590 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z4950 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2076 104),Z5622,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3208 126),Z6757,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,(R Z4412 u93 93),(R (R Z7753 u28 28) u92 92),Z609⟩,⟨(R Z1339 u122 122),(R Z5054 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2401,(R Z5821 u109 109),Z2401,Z2401⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7204,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5384,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,Z6252,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),Z4026,(R (R Z7413 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4869,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1871,(R (R Z5513 u93 93) u109 109),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R (R Z6548 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4278,(R Z7629 u108 108),Z493⟩,⟨Z1191,(R (R Z4972 u78 78) u93 93),Z1191,Z1191⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5644,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩,⟨⟨(R u46 Z661 46),Z4459,(R Z7785 u52 52),(R u46 Z661 46)⟩,⟨(R Z1388 u92 92),(R Z5222 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5857 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3527,(R Z6988 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z87,Z3821,(R (R Z7250 u28 28) u92 92),Z87⟩,⟨(R Z885 u20 20),Z4772,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5424 u93 93),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2735,Z6320,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4067 u78 78) u93 93),Z7462,(R u71 Z332 71)⟩,⟨Z1076,Z4887,Z1076,Z1076⟩,⟨Z1977,(R Z5553 u93 93),Z1977,Z1977⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨Z544,Z4322,Z7672,Z544⟩,⟨(R u84 Z1221 84),(R (R Z4994 u78 78) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2232,Z5687,Z2232,Z2232⟩,⟨Z3353,(R (R Z6842 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z4502,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5279,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6004,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7012 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R (R Z7288 u52 52) u108 108),(R Z165 u20 20)⟩,⟨Z910,Z4800,Z910,Z910⟩,⟨Z1787,(R Z5446 u109 109),Z1787,Z1787⟩,⟨(R u63 Z2830 63),Z6400,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4104 u78 78),(R (R Z7525 u28 28) u92 92),(R u71 Z368 71)⟩,⟨Z1116,(R Z4931 u78 78),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z6717,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4372 u93 93),(R (R Z7728 u52 52) u108 108),(R Z572 u28 28)⟩,⟨(R u121 Z1270 121),(R (R Z5033 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2260,(R Z5793 u109 109),Z2260,Z2260⟩,⟨Z3415,Z6873,Z3415,Z3415⟩⟩,⟨⟨Z764,(R Z4624 u109 109),Z764,Z764⟩,⟨(R Z1604 u127 127),(R Z5307 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2607 u122 122),Z6080,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3617,Z7070,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R Z7080 u52 52),(R u1 Z10 1)⟩,⟨Z774,(R (R Z4633 u109 109) u117 117),Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5320,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6108,Z2625,Z2625⟩⟩,⟨⟨(R u84 Z184 84),Z3866,(R Z7303 u108 108),(R u84 Z184 84)⟩,⟨Z935,Z4807,Z935,Z935⟩,⟨Z1799,Z5451,Z1799,Z1799⟩,⟨(R u63 Z2836 63),Z6420,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4112 u78 78),Z7538,(R u1 Z392 1)⟩,⟨Z1125,(R Z4937 u78 78),Z1125,Z1125⟩,⟨(R u104 Z2062 104),Z5589,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6731,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4390 u93 93) u109 109),(R (R Z7738 u28 28) u92 92),(R Z593 u92 92)⟩,⟨Z1288,(R Z5039 u78 78),Z1288,Z1288⟩,⟨(R u46 Z2296 46),Z5799,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7156 u52 52),(R u65 Z29 65)⟩,⟨(R Z807 u78 78),Z4668,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1658 u92 92),Z5347,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2655,Z6204,Z2655,Z2655⟩⟩,⟨⟨(R Z269 u38 38),(R Z3996 u93 93),(R (R (R Z7360 u28 28) u52 52) u92 92),(R Z269 u38 38)⟩,⟨(R u84 Z1002 84),(R Z4834 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1845 104),Z5489,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2910 104),Z6492,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z443,(R Z4239 u117 117),(R (R Z7596 u28 28) u92 92),Z443⟩,⟨(R u71 Z1161 71),(R (R Z4958 u78 78) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z5629 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6765,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R Z4439 u109 109),(R (R (R Z7763 u28 28) u92 92) u108 108),Z623⟩,⟨Z1359,Z5203,Z1359,Z1359⟩,⟨(R u63 Z2409 63),(R Z5829 u109 109),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3491,Z6939,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R (R Z7217 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R Z4738 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5392 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2699 84),Z6272,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4036 u117 117),(R (R Z7444 u28 28) u92 92),(R u71 Z320 71)⟩,⟨Z1041,Z4874,Z1041,Z1041⟩,⟨(R Z1895 u38 38),(R Z5518 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2954 121),Z6572,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,Z4291,(R (R Z7644 u28 28) u92 92),Z515⟩,⟨(R Z1203 u20 20),(R (R Z4977 u78 78) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2196,Z5674,Z2196,Z2196⟩,⟨Z3326,(R (R Z6808 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z673 u30 30),Z4479,(R Z7796 u52 52),(R Z673 u30 30)⟩,⟨Z1393,(R Z5230 u93 93),Z1393,Z1393⟩,⟨(R u46 Z2458 46),Z5956,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3545,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R (R Z7256 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z4781,Z895,Z895⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5429 u93 93),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2745 u61 61),(R Z6344 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4087 u78 78),Z7476,(R u7 Z337 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4895,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6652,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z550,Z4342,(R (R Z7691 u28 28) u92 92),Z550⟩,⟨(R u84 Z1227 84),(R Z5000 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2238 u108 108),(R Z5694 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4592 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1560 63),(R (R Z5288 u109 109) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2547 121),Z6028,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z7031 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7112,(R u1 Z16 1)⟩,⟨Z779,(R Z4640 u109 109),Z779,Z779⟩,⟨Z1634,(R Z5328 u93 93),Z1634,Z1634⟩,⟨Z2632,Z6124,Z2632,Z2632⟩⟩,⟨⟨Z194,Z3881,Z7326,Z194⟩,⟨(R Z942 u20 20),(R Z4813 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,Z5475,Z1814,Z1814⟩,⟨(R u63 Z2840 63),Z6440,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4191,Z7571,(R u65 Z415 65)⟩,⟨Z1129,(R Z4943 u78 78),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5593,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z6741,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4399 u93 93),(R (R (R Z7744 u28 28) u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5044 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R Z5807 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3437,Z6906,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,Z7179,(R u65 Z33 65)⟩,⟨Z811,(R Z4693 u117 117),Z811,Z811⟩,⟨(R u1 Z1668 1),Z5356,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,Z6224,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z292 102),Z4004,Z7367,(R u102 Z292 102)⟩,⟨(R u84 Z1009 84),Z4842,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u104 Z1851 104),(R Z5495 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2916 104),Z6508,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u106 Z470 106),Z4248,Z7612,(R u106 Z470 106)⟩,⟨(R u71 Z1169 71),(R (R Z4962 u78 78) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5634 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),Z6772,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4446,(R (R Z7767 u28 28) u92 92),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R Z1365 u28 28),Z5210,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2418 63),(R Z5835 u109 109),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3503,(R (R Z6961 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,Z7232,(R u65 Z65 65)⟩,⟨Z859,(R Z4744 u78 78),Z859,Z859⟩,⟨Z1728,Z5397,Z1728,Z1728⟩,⟨(R u84 Z2705 84),Z6292,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4055 u78 78),(R (R Z7450 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1049,(R (R Z4879 u109 109) u117 117),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5525 u93 93),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u121 Z2958 121),Z6592,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z522,Z4306,(R (R (R Z7650 u28 28) u52 52) u92 92),Z522⟩,⟨(R Z1207 u20 20),(R Z4984 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2210,Z5678,Z2210,Z2210⟩,⟨Z3333,Z6823,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),Z4488,(R Z7827 u108 108),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5243 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u104 Z2489 104),Z5972,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3563,Z7002,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,Z7262,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z4790,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1767,Z5436,Z1767,Z1767⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6360,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4091 u78 78) u109 109),Z7494,(R u71 Z361 71)⟩,⟨Z1104,(R Z4922 u78 78),Z1104,Z1104⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5566 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3033 57),Z6672,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4350,Z7699,Z557⟩,⟨(R u57 Z1242 57),(R Z5024 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,Z5699,Z2247,Z2247⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4602,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6048,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3608,(R Z7049 u108 108),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R (R (R Z7133 u28 28) u92 92) u108 108),(R u65 Z20 65)⟩,⟨Z784,Z4650,Z784,Z784⟩,⟨Z1642,(R Z5334 u93 93),Z1642,Z1642⟩,⟨(R Z2637 u52 52),Z6172,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,Z7337,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),(R Z4820 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6456 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4199 u93 93),Z7582,(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z4947 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2073 104),Z5619,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z3199 126),Z6749,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z603,(R (R Z4407 u93 93) u117 117),(R (R (R Z7750 u28 28) u92 92) u108 108),Z603⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5049 u78 78),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5818 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3446,(R Z6913 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,Z7196,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R Z4712 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5361,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z6240,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z304 7),(R Z4020 u109 109),(R Z7392 u108 108),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4846,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1860,(R Z5503 u117 117),Z1860,Z1860⟩,⟨(R u104 Z2924 104),Z6532,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u106 Z482 106),Z4263,Z7620,(R u106 Z482 106)⟩,⟨(R u71 Z1175 71),(R (R Z4967 u78 78) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5640,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3317,(R Z6789 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z656 46),(R Z4454 u117 117),Z7779,(R u46 Z656 46)⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5847 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3521,(R Z6978 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R Z7244 u108 108),(R u65 Z69 65)⟩,⟨Z882,(R Z4748 u78 78),Z882,Z882⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5419 u93 93),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u84 Z2711 84),Z6308,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4062 u78 78),Z7458,(R u71 Z329 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4884,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5529 u93 93),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2962 121),Z6608,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,Z4319,(R Z7658 u52 52),Z540⟩,⟨(R u84 Z1213 84),(R Z4988 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2226,(R (R Z5683 u109 109) u117 117),Z2226,Z2226⟩,⟨Z3341,(R (R Z6839 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4496,(R Z7832 u52 52),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),Z5252,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7007 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,Z7280,(R Z162 u20 20)⟩,⟨(R u84 Z906 84),Z4794,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1777,Z5440,Z1777,Z1777⟩,⟨Z2826,Z6376,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),(R Z4099 u78 78),Z7515,(R u71 Z365 71)⟩,⟨Z1110,(R Z4928 u78 78),Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6704 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4360,Z7712,(R Z569 u28 28)⟩,⟨(R u57 Z1250 57),(R (R Z5030 u78 78) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2251,(R Z5790 u109 109),Z2251,Z2251⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨Z759,Z4614,Z759,Z759⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5303 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2599,(R (R Z6064 u28 28) u92 92),Z2599,Z2599⟩,⟨Z3614,Z7062,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7145,(R u65 Z25 65)⟩,⟨Z803,Z4662,Z803,Z803⟩,⟨(R Z1654 u92 92),Z5343,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2646,Z6188,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3976 u78 78),(R (R Z7355 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z4830 u109 109),Z969,Z969⟩,⟨Z1833,(R (R Z5484 u109 109) u117 117),Z1833,Z1833⟩,⟨Z2878,Z6472,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4206,(R (R Z7591 u28 28) u92 92),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R (R Z4952 u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2081 104),(R Z5625 u109 109),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6758,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z615,(R Z4416 u93 93),(R (R (R Z7755 u28 28) u92 92) u108 108),Z615⟩,⟨(R (R Z1340 u92 92) u122 122),Z5193,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2402,(R (R Z5824 u109 109) u117 117),Z2402,Z2402⟩,⟨Z3470,Z6925,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R (R Z7205 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z4734 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5385,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2695,(R (R Z6256 u28 28) u92 92),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z316 7),Z4028,Z7417,(R u7 Z316 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4870,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1885,(R Z5514 u93 93),Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z497,(R Z4282 u109 109),(R (R Z7633 u28 28) u92 92),Z497⟩,⟨Z1196,(R (R Z4973 u78 78) u93 93),Z1196,Z1196⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5647 u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3321,(R (R Z6796 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z663,Z4460,(R Z7791 u108 108),Z663⟩,⟨(R Z1389 u92 92),(R Z5223 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2452 u127 127),(R Z5863 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3528,(R Z6990 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7251 u28 28) u92 92),Z88⟩,⟨(R Z887 u20 20),Z4775,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1750 102),(R Z5425 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6324,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4068 u78 78) u93 93),(R Z7464 u108 108),(R u71 Z333 71)⟩,⟨Z1077,Z4889,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5554 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6632,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z545,Z4323,(R Z7674 u108 108),Z545⟩,⟨Z1223,(R Z4995 u78 78),Z1223,Z1223⟩,⟨Z2233,Z5688,Z2233,Z2233⟩,⟨Z3355,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),Z4504,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z5280,Z1554,Z1554⟩,⟨(R u57 Z2524 57),Z6008,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,Z7016,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,Z7295,(R Z166 u20 20)⟩,⟨Z915,Z4801,Z915,Z915⟩,⟨Z1788,Z5447,Z1788,Z1788⟩,⟨Z2831,Z6404,Z2831,Z2831⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4105 u78 78) u117 117),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1118,(R Z4932 u78 78),Z1118,Z1118⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5578 u93 93),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨Z573,(R Z4374 u93 93),(R (R Z7733 u28 28) u92 92),Z573⟩,⟨(R u121 Z1271 121),(R (R Z5034 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,(R Z5794 u109 109),Z2261,Z2261⟩,⟨Z3417,(R Z6878 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z769,(R Z4628 u109 109),Z769,Z769⟩,⟨(R (R Z1605 u93 93) u127 127),Z5314,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2608 u122 122),Z6092,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3619,(R (R Z7072 u28 28) u92 92),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38728 ok38728)
